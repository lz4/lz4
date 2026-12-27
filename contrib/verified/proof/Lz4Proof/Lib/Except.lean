import Lz4Proof.Lib.Run

/-!
# Computations with an error and no state

The lemmas of this file give the result of a computation in the monad `Except` after a step
that is `pure` or `throw`.
-/

namespace Lz4Proof

variable {ε α β : Type}

theorem except_pure (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem except_throw (e : ε) : (throw e : Except ε α) = .error e := rfl

theorem except_pure_bind (a : α) (f : α → Except ε β) : (pure a >>= f) = f a := rfl

theorem except_throw_bind (e : ε) (f : α → Except ε β) :
    ((throw e : Except ε α) >>= f) = .error e := rfl

/-- The result of a computation with a state, without the state, when the computation gives an
error. -/
theorem run'_throw {σ : Type} (e : ε) (s : σ) :
    (throw e : StateT σ (Except ε) α).run' s = .error e := rfl

/-- `step_except`: rewrites a Lean computation in the monad `Except` in the goal for the steps
that are `pure` or `throw`, and for the conditions that are `True` or `False`. -/
macro "step_except" : tactic => `(tactic| simp only [except_pure_bind, except_throw_bind,
  except_pure, except_throw, except_ok_bind, except_error_bind, ↓reduceIte])

end Lz4Proof
