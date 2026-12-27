import Lean
import Lz4Proof.Lib.Link
import Lz4Proof.Lib.Match
import Lz4Proof.Lib.Bytes
import Lz4Proof.Lib.SOmega

/-!
# Tactics for facts about the memory

- `mem_fact` proves a fact about a memory from a fact of the context: a fact about the same
  memory (equal up to arithmetic), or a fact about an earlier memory and a link between the two
  memories (a hypothesis `Link`, or the local state `Loc` of the function body).
- `mem_advance hlink hwf m` moves the facts of the context along the link `hlink` to the next
  memory, removes the old memory and its facts from the context, and gives the name `m` to the
  next memory.
- `mem_blocks hwf` adds `b < m.nextblock` for the blocks of the facts about the memory `m`.
-/

/-- With this option, `mem_advance` shows the facts about the old memory that it removes
(for the work on a proof). -/
register_option step.showDropped : Bool := {
  defValue := false
  descr := "mem_advance shows the facts that it removes"
}

namespace Lz4Proof

open Lean Meta Elab Tactic
open CompCert SafeCompCert SafeCompCert.CsemDirect WP

syntax "sep_split" : tactic

set_option hygiene false in
/-- The goal is `False`, and `hfp` tells that a location of a fact is in the set of the
locations that a step changed (a disjunction of ranges). The tactic examines each range: the
blocks are different, or the offsets are not in the range. -/
macro_rules | `(tactic| sep_split) => `(tactic| first
  | (have hor : _ ∨ _ := hfp
     clear hor
     rcases hfp with hfp | hfp <;> sep_split)
  | block_ne hfp
  | nomega
  | sep_new hfp
  | somega1 hfp)

/-- A condition of a frame lemma, after the definitions of the sets of locations are unfolded:
the location `(b, i)` of a fact is in the set `P` of a link. -/
syntax "sep_goal" : tactic

set_option hygiene false in
elab_rules : tactic | `(tactic| sep_goal) => withMainContext do
  let target ← whnfR (← instantiateMVars (← getMainTarget))
  if target.isAppOfArity ``Not 1 then
    -- The complement of a set of changed locations: no other attempt after a failure.
    evalTactic (← `(tactic| (intro hfp; sep_split)))
  else if target.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| (constructor <;> sep_goal)))
  else if target.isArrow then
    -- The condition of a block of `malloc` (`1 ≤ hb → ..`): the block is not the null pointer.
    evalTactic (← `(tactic| first | (intro hpos; sep_goal) | done | step_triv | somega))
  else
    evalTactic (← `(tactic| first | done | step_triv | somega))

/-- A condition of a frame lemma: the locations of a fact are in the set of a link. -/
macro "mem_side" : tactic => `(tactic| first
  | (intros; step_triv)
  | (intro i h1 h2
     try simp only [step_fp_simp, MemoryChunk.size, false_or, or_false, not_false_eq_true,
       and_true, true_and, not_true_eq_false, and_false, false_and, ne_eq, eq_self,
       List.length_take, List.length_drop, List.length_replicate, length_data_toList]
       at h1 h2 ⊢
     first | done | sep_goal)
  | fail "mem_side: the locations of the fact are not in the set of the link")

/-- The free variables of the type `Mem` of a term. -/
def memFVarsOf (e : Lean.Expr) : MetaM (Array FVarId) := do
  let mut out := #[]
  for fv in (collectFVars {} e).fvarIds do
    let ty ← whnfR (← fv.getType)
    if ty.isConstOf ``CompCert.Mem then out := out.push fv
  return out

/-- The memories of a term. A memory that the term uses only for the number of its next block
(`m₀.nextblock + 2`, the block of a local) is not a memory of the term, if the term has
another memory. -/
def memFVars (e : Lean.Expr) : MetaM (Array FVarId) := do
  let e' := e.replace fun t =>
    if t.isAppOfArity ``CompCert.Mem.nextblock 1 && t.appArg!.isFVar then some (mkNatLit 0)
    else none
  let out ← memFVarsOf e'
  if out.isEmpty then memFVarsOf e else return out

/-- The proofs of the conditions of the frame lemmas that `mem_side` made in this file (the key
is the condition). Each step of a function body moves the facts of the context to the next
memory, and many steps have the same conditions (for example each `return` of a function):
`proveSide` proves a condition one time. -/
initialize sideProofs : IO.Ref (Std.HashMap Lean.Expr Lean.Expr) ← IO.mkRef {}

/-- Proves the condition `g` of a frame lemma: with the proof that an earlier step made for
the same condition, if all the hypotheses of that proof are in the context, or with
`mem_side`. The result is `false` if `mem_side` does not prove the condition. -/
def proveSide (g : MVarId) : TacticM Bool := do
  let ty ← instantiateMVars (← g.getType)
  let cache := !ty.hasMVar
  if cache then
    if let some proof := (← sideProofs.get)[ty]? then
      let lctx := (← g.getDecl).lctx
      unless proof.hasAnyFVar (fun fv => !lctx.contains fv) do
        g.assign proof
        return true
  let rest ← Tactic.run g (evalTactic (← `(tactic| mem_side)))
  unless rest.isEmpty do return false
  if cache then
    let proof ← instantiateMVars (mkMVar g)
    unless proof.hasMVar do sideProofs.modify (·.insert ty proof)
  return true

/-- Applies the frame lemmas to the fact `h` about the first memory of the link `link`
(`wf`: this memory is well formed). The result is a proof of the fact for the second memory. -/
def frameFact (link wf h : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let dbg := step.showDropped.get (← getOptions)
  for name in ← labelled `mem_frame do
    let saved ← saveState
    let some e ← (try some <$> mkAppM name #[link, wf, h] catch _ => pure none)
      | do saved.restore; continue
    try
      let (args, _, _) ← forallMetaTelescope (← inferType e)
      let mut ok := true
      for a in args do
        let g := a.mvarId!
        if ← g.isAssigned then continue
        unless ← proveSide g do
          ok := false
          break
      if ok then return some (← instantiateMVars (mkAppN e args))
      saved.restore
    catch ex =>
      saved.restore
      if dbg then logInfo m!"frame lemma {name}: {ex.toMessageData}"
  return none

/-- The proof that the memory `a` is well formed, from the context. -/
def findWf (a : FVarId) : TacticM (Option Lean.Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``CompCert.Mem.Wf 1 && ty.appArg! == mkFVar a then return some d.toExpr
  return none

/-- A link from the memory `a` to the memory `g`: a hypothesis `Link _ _ a g`, or the link of
the local state (`Loc` with the entry memory `a` and the current memory `g`). -/
def findLink (a g : FVarId) : TacticM (Option Lean.Expr) := do
  let lctx ← getLCtx
  let mut loc? : Option Lean.Expr := none
  let mut pk? : Option Lean.Expr := none
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Lz4Proof.Link 4 && ty.getArg! 2 == mkFVar a &&
        ty.getArg! 3 == mkFVar g then
      return some d.toExpr
    if ty.isAppOfArity ``SafeCompCert.CsemDirect.WP.Loc 7 && ty.getArg! 3 == mkFVar a &&
        ty.getArg! 5 == mkFVar g then
      loc? := some d.toExpr
    if ty.isAppOfArity ``SafeCompCert.CsemDirect.WP.PermsGe 3 && ty.getArg! 1 == mkFVar a &&
        ty.getArg! 2 == mkFVar g then
      pk? := some d.toExpr
  match loc?, pk? with
  | some l, some k => return some (← mkAppM ``Lz4Proof.loc_entry_link #[l, k])
  | _, _ => return none

/-- `mem_fact`: proves a fact about a memory from a fact of the context (see the text at the
start of this file). -/
elab "mem_fact0" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let gm ← memFVars target
  unless gm.size == 1 do
    throwError "mem_fact: the goal is not a fact about one memory{indentExpr target}"
  let g := gm[0]!
  let key := factKey target
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless factKey ty == key do continue
    let ms ← memFVars ty
    unless ms.size == 1 do continue
    let a := ms[0]!
    if a == g then
      if ← closeWith d.fvarId then return
    else
      let saved ← saveState
      let dbg := step.showDropped.get (← getOptions)
      let ty' := ty.replaceFVar (mkFVar a) (mkFVar g)
      let note (text : String) : TacticM Unit := do
        saved.restore
        if dbg then logInfo m!"mem_fact: {d.userName}: {text}"
      let some eq ← matchUpToArith target ty' | do note "no match"; continue
      let some link ← findLink a g | do note "no link"; continue
      let some wf ← findWf a | do note "no Wf"; continue
      let some proof ← frameFact link wf d.toExpr | do note "no frame"; continue
      goal.assign (← mkEqMPR eq proof)
      replaceMainGoal []
      return
  throwError "mem_fact: no fact of the context gives the goal{indentExpr target}"

/-- The facts that `mem_advance` does not move: they are relations between memories or facts
that the step tactics replace. -/
def isStateFact (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``SafeCompCert.CsemDirect.WP.Loc || ty.isAppOf ``SafeCompCert.CsemDirect.WP.PermsGe ||
    ty.isAppOf ``CompCert.Mem.Wf || ty.isAppOf ``Lz4Proof.Link ||
    ty.isAppOf ``Lz4Proof.Pure || ty.isAppOf ``Lz4Proof.Modif ||
    ty.isAppOf ``CompCert.Mem.UnchangedOn

/-- `e` with each `Mem.nextblock a` replaced by `n`. The result is `none` if the memory `a`
occurs in another position. -/
def abstractNext (e : Lean.Expr) (a : FVarId) (n : Lean.Expr) : Option Lean.Expr :=
  let e' := e.replace fun t =>
    if t.isAppOfArity ``CompCert.Mem.nextblock 1 && t.appArg! == mkFVar a then some n else none
  if e'.containsFVar a then none else some e'

/-- `mem_advance hlink hwf name`: `hlink : Link P Q m m'` and `hwf : Mem.Wf m`. Moves each
fact about `m` to `m'` if a frame lemma applies, then removes `m` and all the hypotheses about
`m` from the context, and gives the name `name` to `m'`.

A fact that uses `m` only for its next block (`m.nextblock ≤ b` for a new block `b`) stays:
the number `m.nextblock` becomes a variable `nb`, with `nb ≤ m'.nextblock`. -/
elab "mem_advance " hl:ident hwf:ident newName:ident : tactic => withMainContext do
  let link ← getFVarId hl
  let linkTy ← whnfR (← instantiateMVars (← link.getType))
  unless linkTy.isAppOfArity ``Lz4Proof.Link 4 do
    throwError "mem_advance: the first hypothesis is not a link"
  let mOld := linkTy.getArg! 2
  let mNew := linkTy.getArg! 3
  unless mOld.isFVar && mNew.isFVar do
    throwError "mem_advance: the memories of the link are not variables"
  let wf := mkFVar (← getFVarId hwf)
  let mut moved : Array (Name × Lean.Expr) := #[]
  let mut movedIds : Array FVarId := #[]
  -- The facts that use the old memory only for its next block, and are not moved.
  let mut nextFacts : Array FVarId := #[]
  let mut needN := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.containsFVar mOld.fvarId! do continue
    if isStateFact ty then continue
    unless ← isProp ty do continue
    let onlyNext := (abstractNext ty mOld.fvarId! (mkNatLit 0)).isSome
    if onlyNext then nextFacts := nextFacts.push d.fvarId
    if ty.containsFVar mNew.fvarId! then
      if onlyNext then needN := true
      continue
    let t0 ← IO.monoMsNow
    let proof? ← frameFact (mkFVar link) wf d.toExpr
    if step.showDropped.get (← getOptions) then
      logInfo m!"mem_advance: {d.userName}: {(← IO.monoMsNow) - t0} ms"
    if let some proof := proof? then
      moved := moved.push (d.userName, proof)
      movedIds := movedIds.push d.fvarId
    else if onlyNext then needN := true
    else if step.showDropped.get (← getOptions) then
      logInfo m!"mem_advance: removed {d.userName} : {ty}"
  let mut goal ← getMainGoal
  for (name, proof) in moved do
    let (_, g) ← (← goal.assert name (← inferType proof) proof).intro1P
    goal := g
  if needN then
    let hle ← mkAppM ``Lz4Proof.Link.next_le #[mkFVar link]
    let (fv, g) ← (← goal.assert `hnextN (← inferType hle) hle).intro1P
    goal := g
    let (subst, _, g) ← goal.withContext do
      goal.generalizeHyp
        #[{ expr := mkApp (mkConst ``CompCert.Mem.nextblock) mOld, xName? := `nb }]
        (nextFacts.push fv)
    goal := g
    -- A fact that has a copy for the new memory gets the name `<name>.old`.
    for h in movedIds do
      if let .fvar h' := subst.get h then
        if h' != h then
          let name ← goal.withContext do h'.getUserName
          goal ← goal.rename h' (name ++ `old)
  -- Remove the old memory and all that depends on it.
  let goal' := goal
  let toClear ← goal'.withContext do
    let mut deps : Array FVarId := #[mOld.fvarId!]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let val? ← d.value?.mapM instantiateMVars
      if deps.any (fun fv => ty.containsFVar fv || (val?.map (·.containsFVar fv)).getD false) then
        deps := deps.push d.fvarId
    return deps
  goal ← goal.tryClearMany toClear
  goal ← goal.rename mNew.fvarId! newName.getId
  replaceMainGoal [goal]

/-- `mem_import hl hwf`: `hl : Link P Q m m'`. For each fact about the memory `m` that stays
true in the memory `m'`, the tactic adds the fact about `m'` with the same name. The facts
about `m` stay in the context. -/
elab "mem_import " hl:ident hwf:ident : tactic => withMainContext do
  let link ← getFVarId hl
  let linkTy ← whnfR (← instantiateMVars (← link.getType))
  unless linkTy.isAppOfArity ``Lz4Proof.Link 4 do
    throwError "mem_import: the first hypothesis is not a link"
  let mOld := linkTy.getArg! 2
  let mNew := linkTy.getArg! 3
  unless mOld.isFVar && mNew.isFVar do
    throwError "mem_import: the memories of the link are not variables"
  let wf := mkFVar (← getFVarId hwf)
  let mut moved : Array (Name × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.containsFVar mOld.fvarId! do continue
    if isStateFact ty then continue
    unless ← isProp ty do continue
    if ty.containsFVar mNew.fvarId! then continue
    if (abstractNext ty mOld.fvarId! (mkNatLit 0)).isSome then continue
    if let some proof ← frameFact (mkFVar link) wf d.toExpr then
      moved := moved.push (d.userName, proof)
  let mut goal ← getMainGoal
  for (name, proof) in moved do
    let (_, g) ← (← goal.assert name (← inferType proof) proof).intro1P
    goal := g
  replaceMainGoal [goal]

/-- `mem_clear m`: removes the memory `m` and all the hypotheses about `m` from the context. -/
elab "mem_clear " m:ident : tactic => withMainContext do
  let mVar ← getFVarId m
  let mut deps : Array FVarId := #[mVar]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let val? ← d.value?.mapM instantiateMVars
    if deps.any (fun fv => ty.containsFVar fv || (val?.map (·.containsFVar fv)).getD false) then
      deps := deps.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany deps]

/-- `mem_rename a b`: gives the name `b` to the hypothesis `a`. -/
elab "mem_rename " a:ident b:ident : tactic => withMainContext do
  let goal ← (← getMainGoal).rename (← getFVarId a) b.getId
  replaceMainGoal [goal]

/-- The length of the list of a `ByteArray` becomes its size (the two are equal by
definition): the facts of the context use one term for this number. -/
def sizeOfList (e : Lean.Expr) : Lean.Expr :=
  e.replace fun t =>
    match_expr t with
    | List.length _ l =>
      match_expr l with
      | Array.toList _ a =>
        match_expr a with
        | ByteArray.data x => some (mkApp (mkConst ``ByteArray.size) x)
        | _ => none
      | _ => none
    | _ => none

/-- `mem_blocks hwf`: `hwf : Mem.Wf m`. For each block `b` of a fact about `m` in the context,
adds `1 ≤ b ∧ b < m.nextblock` to the context (the lemmas with the attribute `mem_valid`). -/
elab "mem_blocks " hwf:ident : tactic => withMainContext do
  let wfVar ← getFVarId hwf
  let wfTy ← instantiateMVars (← wfVar.getType)
  unless wfTy.isAppOfArity ``CompCert.Mem.Wf 1 do
    throwError "mem_blocks: the hypothesis is not `Mem.Wf m`"
  let m := wfTy.appArg!
  let mut found : Array (Lean.Expr × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.containsFVar m.fvarId! do continue
    for name in ← labelled `mem_valid do
      try
        let proof ← mkAppM name #[mkFVar wfVar, d.toExpr]
        let pty := sizeOfList (← instantiateMVars (← inferType proof))
        unless found.any (fun (t, _) => t == pty) do
          found := found.push (pty, proof)
      catch _ => continue
  -- Facts that the context has already are not added again.
  let mut goal ← getMainGoal
  for (pty, proof) in found do
    let known ← goal.withContext do
      (← getLCtx).anyM fun d => do
        return !d.isImplementationDetail && (← instantiateMVars d.type) == pty
    if known then continue
    let (_, g) ← (← goal.assert `hblock pty proof).intro1
    goal := g
  replaceMainGoal [goal]

end Lz4Proof
