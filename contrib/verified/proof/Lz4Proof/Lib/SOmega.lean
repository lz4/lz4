import Lean
import SafeCompCert.CsemDirect.WP

/-!
# `somega`: `bomega` with a selection of the hypotheses that have cases

`omega` examines the cases of each hypothesis that is a disjunction, an inequation `a ≠ b` or an
implication. When the context has many such hypotheses (the conditions that the ranges of two
pointers have no location in common), the number of the combinations of cases is very large,
and one call of `omega` can use many seconds.

A goal about the locations of a memory needs frequently no such hypothesis, or one, or two.
`somega` calls `bomega` (`omega` for the type `Block`) with none of these hypotheses, then with
one of them (8 attempts), then with a pair of them (28 attempts), and then with all the
hypotheses and a limit of time. The hypotheses that have variables in common with the goal are
first. If the limit is not sufficient, the tactic fails: a goal that needs three of these
hypotheses or more gets its facts from the proof (`have`).

`nomega` is the first step only. `somega1 h` is for a goal `False` after an assumption `h`: it
calls `bomega` with one or two of the hypotheses that have a variable in common with `h`.
-/

namespace Lz4Proof

open Lean Meta Elab Tactic

/-- `timed "label" tac`: runs the tactic and shows the time that it used (for the work on a
proof). -/
elab "timed " lbl:str tac:tacticSeq : tactic => do
  let t0 ← IO.monoMsNow
  try
    evalTactic tac
    logInfo m!"TIME {lbl.getString}: {(← IO.monoMsNow) - t0} ms"
  catch e =>
    logInfo m!"TIME {lbl.getString} (failed): {(← IO.monoMsNow) - t0} ms"
    throw e

/-- A number that is written with digits. -/
def isNumeral (e : Lean.Expr) : Bool :=
  e.isRawNatLit || (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).isRawNatLit)

/-- `a ≠ b` where `a` or `b` is a numeral: one of the two cases of `omega` is closed
immediately. -/
def isNeNumeral (a b : Lean.Expr) : Bool := isNumeral a || isNumeral b

/-- A proposition for which `omega` examines more than one case. -/
partial def isSplitProp (t : Lean.Expr) : Bool :=
  if t.isArrow then true else
  match t.getAppFn with
  | .const n _ =>
    if n == ``Or || n == ``Iff then true
    else if n == ``Ne then
      !(t.getAppNumArgs == 3 && isNeNumeral (t.getArg! 1) (t.getArg! 2))
    else if n == ``Not then
      let a := t.appArg!
      if a.isAppOfArity ``Eq 3 then !isNeNumeral (a.getArg! 1) (a.getArg! 2)
      else
        !(a.isAppOf ``LE.le || a.isAppOf ``LT.lt || a.isAppOf ``GE.ge || a.isAppOf ``GT.gt ||
          a.isAppOf ``Dvd.dvd)
    else if n == ``And then t.getAppArgs.any isSplitProp
    else false
  | _ => false

/-- Replaces each hypothesis `h : A ∧ B` that has a part with cases by its two parts. -/
partial def splitAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``And 2 && isSplitProp ty then
      let a := ty.appFn!.appArg!
      let b := ty.appArg!
      let (_, g') ← g.assertHypotheses #[
        { userName := d.userName, type := a, value := mkApp3 (mkConst ``And.left) a b d.toExpr },
        { userName := d.userName, type := b, value := mkApp3 (mkConst ``And.right) a b d.toExpr }]
      let g'' ← g'.tryClear d.fvarId
      return ← splitAnds g''
  return g

/-- Runs `x` with a limit of `n` thousand heartbeats. The result is `none` if `x` uses more. -/
def withBudget {α : Type} (n : Nat) (x : TacticM α) : TacticM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (do
      let r ← withCurrHeartbeats
        (withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x)
      return some r)
    (fun e => do
      if e.isMaxHeartbeat then
        saved.restore
        return none
      else throw e)

/-- The hypotheses of the goal `g` that have cases, with the number of the variables that each
one has in common with the goal and with the hypotheses `rel`. The hypotheses that have more
variables in common are first; for an equal number, the newer hypotheses are first. -/
def splitHyps (g : MVarId) (rel : Array FVarId := #[]) : MetaM (Array (FVarId × Nat)) :=
  g.withContext do
    let mut st := collectFVars {} (← instantiateMVars (← g.getType))
    for h in rel do
      st := collectFVars st (← instantiateMVars (← h.getType))
    let vars := st.fvarSet
    let mut split : Array (FVarId × Nat × Nat) := #[]
    let mut index := 0
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      index := index + 1
      if rel.contains d.fvarId then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if isSplitProp ty then
        let shared := (collectFVars {} ty).fvarIds.filter vars.contains
        split := split.push (d.fvarId, shared.size, index)
    return (split.qsort fun a b => a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.2.2 > b.2.2)).map
      fun x => (x.1, x.2.1)

/-- Proves the goal `g` with the tactic `tac` (`omega`), with only the
hypotheses `keep` of the hypotheses `hyps` that have cases. -/
def attemptWith (g : MVarId) (hyps keep : Array FVarId) (tac : Syntax) : TacticM Bool := do
  let saved ← saveState
  try
    let g' ← g.tryClearMany (hyps.filter fun h => !keep.contains h)
    let rest ← Tactic.run g' (evalTactic tac)
    if rest.isEmpty then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- The types of the numbers that `omega` reads, and the abbreviations of `Nat` that it does not
unfold. -/
def isArithType (α : Lean.Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``CompCert.Block ||
    α.isConstOf ``CompCert.Positive || α.isAppOfArity ``Fin 1

/-- A proposition that `omega` reads. -/
def isOmegaShaped (t : Lean.Expr) : Bool :=
  if t.isArrow then true else
  match t.getAppFn with
  | .const n _ =>
    if n == ``Eq || n == ``Ne || n == ``LE.le || n == ``LT.lt || n == ``GT.gt || n == ``GE.ge ||
        n == ``Dvd.dvd then
      isArithType (t.getArg! 0)
    else
      n == ``Not || n == ``And || n == ``Or || n == ``Iff || n == ``Exists || n == ``Subtype ||
        n == ``Prod.Lex || n == ``False
  | _ => false

/-- Unfolds the abbreviations `Block` and `Positive` in the goal and in the hypotheses that
`omega` reads: `omega` does not unfold them. A tactic does this one time, before its attempts
with `omega`. The other hypotheses do not change (a pass through all the hypotheses is slow
when they have the statements of the program). The result is `none` if the step closes the
goal. -/
def unfoldBlocks (g : MVarId) : TacticM (Option MVarId) := do
  -- `mkSimpContext` reads the main goal: `g` is the main goal during this step.
  let goals ← getGoals
  setGoals [g]
  try
    let { ctx, simprocs, .. } ← mkSimpContext
      (← `(tactic| dsimp -failIfUnchanged only [CompCert.Block, CompCert.Positive]))
      (eraseLocal := false) (kind := .dsimp)
    g.withContext do
      let mut fvs : Array FVarId := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if isOmegaShaped (← whnfR t).consumeMData then
          if ← isProp t then fvs := fvs.push d.fvarId
      return (← dsimpGoal g ctx simprocs (fvarIdsToSimp := fvs)).1
  finally
    setGoals goals

/-- `nomega`: `bomega` without the hypotheses that have cases (disjunctions, `a ≠ b`,
implications). It is fast, and it is sufficient for the goals about the ranges of numbers. -/
elab "nomega" : tactic => do
  let g ← splitAnds (← getMainGoal)
  let some g ← unfoldBlocks g | do
    replaceMainGoal []
    return
  let hyps := (← splitHyps g).map (·.1)
  if ← attemptWith g hyps #[] (← `(tactic| omega)) then
    replaceMainGoal []
  else
    throwError "nomega: `omega` does not prove the goal without the hypotheses that have cases"

/-- The proofs of the parts `a ≠ b` of a hypothesis (the hypothesis, or the parts of a
conjunction), with `a` and `b`. -/
partial def neParts (e ty : Lean.Expr) : Array (Lean.Expr × Lean.Expr × Lean.Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let a := ty.appFn!.appArg!
    let b := ty.appArg!
    neParts (mkApp3 (mkConst ``And.left) a b e) a ++ neParts (mkApp3 (mkConst ``And.right) a b e) b
  else if ty.isAppOfArity ``Ne 3 then #[(e, ty.getArg! 1, ty.getArg! 2)]
  else if ty.isAppOfArity ``Not 1 && ty.appArg!.consumeMData.isAppOfArity ``Eq 3 then
    let eq := ty.appArg!.consumeMData
    #[(e, eq.getArg! 1, eq.getArg! 2)]
  else #[]

/-- `block_ne h`: the goal is `False`, and `h` is `a = b` or `a = b ∧ ..` (a location is in a
block). The tactic closes the goal if a hypothesis of the context (or a part of a conjunction)
is `a ≠ b` or `b ≠ a`. It makes no call of `omega`. -/
elab "block_ne " h:ident : tactic => withMainContext do
  let goal ← getMainGoal
  unless (← instantiateMVars (← goal.getType)).consumeMData.isConstOf ``False do
    throwError "block_ne: the goal is not `False`"
  let some d := (← getLCtx).findFromUserName? h.getId | throwError "block_ne: no hypothesis {h}"
  let ty := (← instantiateMVars d.type).consumeMData
  let (eq, proof) :=
    if ty.isAppOfArity ``And 2 then
      (ty.appFn!.appArg!.consumeMData,
        mkApp3 (mkConst ``And.left) ty.appFn!.appArg! ty.appArg! d.toExpr)
    else (ty, d.toExpr)
  unless eq.isAppOfArity ``Eq 3 do throwError "block_ne: the hypothesis is not an equation"
  let a := eq.getArg! 1
  let b := eq.getArg! 2
  for d' in ← getLCtx do
    if d'.isImplementationDetail then continue
    for (p, x, y) in neParts d'.toExpr (← instantiateMVars d'.type) do
      if x == a && y == b then
        goal.assign (mkApp p proof)
        replaceMainGoal []
        return
      if x == b && y == a then
        goal.assign (mkApp p (← mkEqSymm proof))
        replaceMainGoal []
        return
  throwError "block_ne: no hypothesis tells that the two blocks are different"

/-- `somega1 h`: `omega` with one of the hypotheses that have cases, then with two of them. The
tactic tries only the hypotheses that have a variable in common with the goal or with the
hypothesis `h` (8 hypotheses at most, then their pairs). It is for a goal `False`
after the assumption `h`. -/
elab "somega1 " h:ident : tactic => do
  let g ← splitAnds (← getMainGoal)
  let some g ← unfoldBlocks g | do
    replaceMainGoal []
    return
  let rel ← g.withContext do
    let some d := (← getLCtx).findFromUserName? h.getId | throwError "somega1: no hypothesis {h}"
    -- The hypothesis must have an equation of blocks: `b = b'` or `b = b' ∧ ..`. If it has only
    -- conditions on the offsets, `nomega` is the complete test.
    let ty ← whnfR (← instantiateMVars d.type)
    let first := if ty.isAppOfArity ``And 2 then ty.appFn!.appArg! else ty
    unless first.isAppOfArity ``Eq 3 do
      throwError "somega1: the hypothesis has no equation of blocks"
    pure d.fvarId
  let ranked ← splitHyps g #[rel]
  let hyps := (ranked.map (·.1)).push rel
  let top := ((ranked.filter fun x => x.2 > 0).map (·.1)).extract 0 8
  let omega ← `(tactic| omega)
  for hyp in top do
    if ← attemptWith g hyps #[hyp, rel] omega then
      replaceMainGoal []
      return
  for i in [0:top.size] do
    for j in [i + 1:top.size] do
      if ← attemptWith g hyps #[top[i]!, top[j]!, rel] omega then
        replaceMainGoal []
        return
  throwError "somega1: `omega` does not prove the goal with one or two hypotheses that have cases"

/-- The fact of the context that tells that the block `x` is a block `y` or a new block:
`x = y ∨ n ≤ x` (the block of a buffer after a call that can replace the block). -/
def findNewFact (x : Lean.Expr) : TacticM (Option Lean.Expr) := withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Or 2 then
      let l := t.appFn!.appArg!.consumeMData
      let r := t.appArg!.consumeMData
      if l.isAppOfArity ``Eq 3 && l.getArg! 1 == x && r.isAppOfArity ``LE.le 4 &&
          r.getArg! 3 == x then
        return some d.toExpr
  return none

/-- The block `x` of the hypothesis `h : a = x` or `h : a = x ∧ ..`. -/
def eqBlock (h : Syntax) : TacticM Lean.Expr := withMainContext do
  let some d := (← getLCtx).findFromUserName? h.getId | throwError "no hypothesis {h}"
  let ty := (← instantiateMVars d.type).consumeMData
  let eq := if ty.isAppOfArity ``And 2 then ty.appFn!.appArg!.consumeMData else ty
  unless eq.isAppOfArity ``Eq 3 do throwError "the hypothesis has no equation of blocks"
  return eq.getArg! 2

/-- `sep_new h`: the goal is `False`, and `h : a = x ∧ ..` tells that a location of a fact is in
the block `x`. The context tells that `x` is a block `y` or a new block (`x = y ∨ n ≤ x`). The
tactic examines the two cases: the block `a` is not the block `y`, and it is not a new block.
-/
syntax "sep_new " ident : tactic

elab_rules : tactic | `(tactic| sep_new $h:ident) => do
  let x ← eqBlock h
  let some hn ← findNewFact x | throwError "sep_new: no fact about a new block"
  let hn ← Term.exprToSyntax hn
  evalTactic (← `(tactic| (
    rcases (show _ ∨ _ from $hn) with hnew_eq | hnew_le
    · first
      | (have hfp1 := ($h).1
         rw [hnew_eq] at hfp1
         first | block_ne hfp1 | nomega | sep_new hfp1 | somega1 hfp1)
      | (rw [hnew_eq] at $h:ident
         first | block_ne $h | nomega | sep_new $h | somega1 $h)
    · nomega)))

/-- `somega`: see the text at the start of this file. -/
elab "somega" : tactic => do
  let g ← splitAnds (← getMainGoal)
  let some g ← unfoldBlocks g | do
    replaceMainGoal []
    return
  let ranked ← splitHyps g
  let hyps := ranked.map (·.1)
  let omega ← `(tactic| omega)
  if ← attemptWith g hyps #[] omega then
    replaceMainGoal []
    return
  let top := hyps.extract 0 8
  for h in top do
    if ← attemptWith g hyps #[h] omega then
      replaceMainGoal []
      return
  for i in [0:top.size] do
    for j in [i + 1:top.size] do
      if ← attemptWith g hyps #[top[i]!, top[j]!] omega then
        replaceMainGoal []
        return
  -- All the hypotheses, with a limit. If `omega` finds a counterexample, no part of the
  -- hypotheses proves the goal: the error stops the tactic.
  replaceMainGoal [g]
  if (← withBudget 4000 (evalTactic omega)).isSome then return
  throwError "somega: `omega` does not prove the goal with one or two of the hypotheses that \
    have cases, and all the hypotheses are too many. Give the necessary facts with `have`."

end Lz4Proof
