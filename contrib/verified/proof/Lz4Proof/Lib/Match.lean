import Lean
import SafeCompCert.CsemDirect.WP
import Lz4Proof.Lib.SOmega

/-!
# Closing a goal with a hypothesis, up to arithmetic

`mem_exact` closes the goal with a hypothesis that has the same shape as the goal, where
arguments that are integers or natural numbers can be different terms if `omega` proves that
they are equal. The facts about the memory have offsets (`ofs.unsigned + 8`,
`ofs.unsigned + 8 * 1`), and a fact and a goal have frequently different terms for one offset.
-/

namespace Lz4Proof

open Lean Meta Elab Tactic

/-- Proves `a = b` with `omega` (after the abbreviations of block numbers are unfolded). -/
def proveArithEq (a b : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let goal ← mkFreshExprMVar (← mkEq a b)
  let saved ← saveState
  try
    let rest ← Tactic.run goal.mvarId! do
      evalTactic (← `(tactic| first | rfl | nomega))
    if rest.isEmpty then return some (← instantiateMVars goal)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- A proof of `a = b`: `a` and `b` are equal by definition (reducible), or they are
applications of one function to arguments that are equal in this way, or they are integers or
natural numbers that `omega` proves equal. -/
partial def matchUpToArith (a b : Lean.Expr) : TacticM (Option Lean.Expr) := do
  if ← withReducible (isDefEq a b) then return some (← mkEqRefl a)
  let ty ← whnfR (← inferType a)
  if ty.isConstOf ``Int || ty.isConstOf ``Nat then
    if let some proof ← proveArithEq a b then return some proof
  let fa := a.getAppFn
  let fb := b.getAppFn
  let argsA := a.getAppArgs
  let argsB := b.getAppArgs
  if argsA.size != argsB.size || argsA.isEmpty then return none
  unless ← withReducible (isDefEq fa fb) do return none
  let mut proof ← mkEqRefl fa
  for i in [0:argsA.size] do
    let x := argsA[i]!
    let y := argsB[i]!
    if ← withReducible (isDefEq x y) then
      proof ← mkCongrFun proof x
    else
      let some h ← matchUpToArith x y | return none
      proof ← mkCongr proof h
  return some proof

/-- Closes the main goal with the hypothesis `fvar` up to arithmetic, or does nothing. -/
def closeWith (fvar : FVarId) : TacticM Bool := do
  let goal ← getMainGoal
  let saved ← saveState
  try
    let target := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let hyp ← instantiateMVars (← fvar.getType)
    let some proof ← matchUpToArith target hyp | do saved.restore; return false
    goal.assign (← mkEqMPR proof (mkFVar fvar))
    replaceMainGoal []
    return true
  catch _ =>
    saved.restore
    return false

/-- The head symbol of a proposition, and the head symbol of the left side if it is an
equation. -/
def factKey (e : Lean.Expr) : Option (Name × Option Name) :=
  match e.getAppFn with
  | .const n _ =>
      if n == ``Eq && e.getAppNumArgs == 3 then
        match (e.getArg! 1).getAppFn with
        | .const l _ => some (n, some l)
        | _ => some (n, none)
      else some (n, none)
  | _ => none

/-- `mem_exact`: closes the goal with a hypothesis up to arithmetic. -/
elab "mem_exact" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let key := factKey target
  for decl in (← getLCtx).decls.toArray.reverse do
    let some decl := decl | continue
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if factKey ty != key then continue
    if ← closeWith decl.fvarId then return
  throwError "mem_exact: no hypothesis matches the goal up to arithmetic{indentExpr target}"

/-- `arith_rfl`: proves an equation whose two sides are equal up to arithmetic. -/
elab "arith_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.consumeMData.eq?
    | throwError "arith_rfl: the goal is not an equation{indentExpr target}"
  let some proof ← matchUpToArith lhs rhs
    | throwError "arith_rfl: the two sides are not equal up to arithmetic{indentExpr target}"
  goal.assign proof
  replaceMainGoal []

/-- `mem_exact h`: closes the goal with the hypothesis `h` up to arithmetic. -/
elab "mem_exact " h:ident : tactic => withMainContext do
  unless ← closeWith (← getFVarId h) do
    throwError "mem_exact: the hypothesis does not match the goal up to arithmetic"

end Lz4Proof
