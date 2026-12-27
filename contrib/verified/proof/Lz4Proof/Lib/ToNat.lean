import Lean
import SafeCompCert.CsemDirect.WP
import Lz4Proof.Lib.SOmega

/-!
# Integers of the C values as natural numbers

The value of a C integer is `Wrd.repr w x` with `x : Int`. The symbolic execution gives terms
of integers (`↑i - 1`, `↑v / 2`). The Lean decoder uses natural numbers. The tactic
`to_nat` writes such a term as the cast of a term of natural numbers (`↑(i - 1)`,
`↑(v / 2)`), if `omega` can prove that the two are equal.
-/

namespace Lz4Proof

open Lean Meta Elab Tactic

/-- The term of natural numbers for a term of integers that is made of casts of natural
numbers, literals, and `+`, `-`, `*`, `/`, `%`. -/
partial def natOfInt (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let bin (f : Name) (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let some a' ← natOfInt a | return none
    let some b' ← natOfInt b | return none
    return some (← mkAppM f #[a', b'])
  match_expr e with
  | Nat.cast _ _ n => return some n
  | Int.ofNat n => return some n
  | OfNat.ofNat _ lit _ =>
      match lit.rawNatLit? with
      | some k => return some (mkNatLit k)
      | none => return none
  | HAdd.hAdd _ _ _ _ a b => bin ``HAdd.hAdd a b
  | HSub.hSub _ _ _ _ a b => bin ``HSub.hSub a b
  | HMul.hMul _ _ _ _ a b => bin ``HMul.hMul a b
  | HDiv.hDiv _ _ _ _ a b => bin ``HDiv.hDiv a b
  | HMod.hMod _ _ _ _ a b => bin ``HMod.hMod a b
  | HPow.hPow _ β _ _ a b =>
      -- A power with an exponent that is a natural number.
      if β.isConstOf ``Nat then
        let some a' ← natOfInt a | return none
        return some (← mkAppM ``HPow.hPow #[a', b])
      else return none
  | _ => return none

/-- The term is a cast of a natural number or a literal: there is nothing to do. -/
def isNatAtom (e : Lean.Expr) : Bool :=
  e.isAppOf ``Nat.cast || e.isAppOf ``Int.ofNat || e.isAppOf ``OfNat.ofNat

/-- The integer terms of `e` that are the argument of `Wrd.repr` or of `Int.toNat`, with their
terms of natural numbers. -/
def natCandidates (e : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let mut found : Array (Lean.Expr × Lean.Expr) := #[]
  let mut seen : Std.HashSet Lean.Expr := {}
  let rec visit (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    match t with
    | .app f a =>
        let acc := visit f (visit a acc)
        if (t.isAppOfArity ``CompCert.Wrd.repr 2 || t.isAppOfArity ``Int.toNat 1 ||
            t.isAppOfArity ``CompCert.Ptrofs.repr 1) &&
            !t.appArg!.hasLooseBVars then acc.push t.appArg! else acc
    | .lam _ d b _ | .forallE _ d b _ => visit d (visit b acc)
    | .letE _ ty v b _ => visit ty (visit v (visit b acc))
    | .mdata _ b | .proj _ _ b => visit b acc
    | _ => acc
  for arg in visit e #[] do
    if isNatAtom arg || seen.contains arg then continue
    seen := seen.insert arg
    if let some n ← natOfInt arg then
      found := found.push (arg, n)
  return found

/-- Proves `e = ↑n` with `omega`, or gives nothing. -/
def proveNatEq (e n : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let cast ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some n]
  let statement ← mkEq e cast
  let goal ← mkFreshExprMVar statement
  let saved ← saveState
  try
    let rest ← Tactic.run goal.mvarId! do
      evalTactic (← `(tactic| first | rfl | nomega | (push_cast; rfl) | (push_cast; nomega)))
    -- The type hint keeps the statement `e = ↑n` when the proof is `rfl`.
    if rest.isEmpty then return some (← mkExpectedTypeHint (← instantiateMVars goal) statement)
    else
      saved.restore
      return none
  catch _ =>
    saved.restore
    return none

/-- Does one rewrite of `to_nat` in the type that `getType` gives, with `rewrite`. The result
tells if there was a rewrite. -/
def toNatStep (getType : TacticM Lean.Expr) (rewrite : Lean.Expr → Lean.Expr → TacticM Unit) :
    TacticM Bool := do
  let ty ← instantiateMVars (← getType)
  for (e, n) in ← natCandidates ty do
    if let some proof ← proveNatEq e n then
      rewrite ty proof
      return true
  return false

/-- `to_nat at h`: in `h`, each argument of `Wrd.repr` and of `Int.toNat` that is a term of
integers becomes the cast of a term of natural numbers, if `omega` proves that they are
equal. -/
elab "to_nat" " at " h:ident : tactic => do
  for _ in [0:64] do
    let progress ← withMainContext do
      toNatStep (do return ← (← getFVarId h).getType) fun ty proof => do
        let goal ← getMainGoal
        let result ← goal.rewrite ty proof
        let replaced ← goal.replaceLocalDecl (← getFVarId h) result.eNew result.eqProof
        replaceMainGoal (replaced.mvarId :: result.mvarIds)
    -- `Int.toNat ↑n = n`
    withMainContext do
      evalTactic (← `(tactic| try simp only [Int.toNat_natCast] at $h:ident))
    if !progress || (← getUnsolvedGoals).isEmpty then break

/-- `to_nat`: the same for the goal. -/
elab "to_nat" : tactic => do
  for _ in [0:64] do
    let progress ← withMainContext do
      toNatStep getMainTarget fun ty proof => do
        let goal ← getMainGoal
        let result ← goal.rewrite ty proof
        let replaced ← goal.replaceTargetEq result.eNew result.eqProof
        replaceMainGoal (replaced :: result.mvarIds)
    withMainContext do
      evalTactic (← `(tactic| try simp only [Int.toNat_natCast]))
    if !progress || (← getUnsolvedGoals).isEmpty then break

/-- `byte_bounds`: for each term `x.toNat` of the goal where `x` is a byte, adds the fact
`x.toNat < 256` to the context. -/
elab "byte_bounds" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let rec visit (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    match t with
    | .app f a =>
        let acc := visit f (visit a acc)
        if t.isAppOfArity ``UInt8.toNat 1 && !t.hasLooseBVars && !acc.contains t.appArg! then
          acc.push t.appArg! else acc
    | .lam _ d b _ | .forallE _ d b _ => visit d (visit b acc)
    | .letE _ ty v b _ => visit ty (visit v (visit b acc))
    | .mdata _ b | .proj _ _ b => visit b acc
    | _ => acc
  for x in visit target #[] do
    let proof ← mkAppM ``UInt8.toNat_lt #[x]
    let goal ← getMainGoal
    let (_, goal) ← (← goal.assert `hbyte (← inferType proof) proof).intro1
    replaceMainGoal [goal]

/-- `div_bounds`: for each term `a / b` of natural numbers in the goal where `b` is not a
literal, adds the fact `a / b ≤ a` to the context. -/
elab "div_bounds" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let rec visit (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    match t with
    | .app f a =>
        let acc := visit f (visit a acc)
        if t.isAppOfArity ``HDiv.hDiv 6 && (t.getArg! 0).isConstOf ``Nat && !t.hasLooseBVars &&
            (t.getArg! 5).nat?.isNone && !acc.contains t then
          acc.push t else acc
    | .lam _ d b _ | .forallE _ d b _ => visit d (visit b acc)
    | .letE _ ty v b _ => visit ty (visit v (visit b acc))
    | .mdata _ b | .proj _ _ b => visit b acc
    | _ => acc
  for t in visit target #[] do
    let proof ← mkAppM ``Nat.div_le_self #[t.getArg! 4, t.getArg! 5]
    let goal ← getMainGoal
    let (_, goal) ← (← goal.assert `hdiv (← inferType proof) proof).intro1
    replaceMainGoal [goal]

end Lz4Proof
