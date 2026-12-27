import Lz4Proof.Lib.Tactics

/-!
# Values of the type `bool`
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP

/-- The conversion of a value of the type `bool` to the type `bool`. -/
theorem semCast_bool_bool (b : Bool) (m : Mem) :
    semCast (Val.ofBool b) (.Tint .IBool .Unsigned noattr) (.Tint .IBool .Unsigned noattr) m =
      some (Val.ofBool b) := by
  cases b <;> rfl

/-- An assignment of a `bool` value to a `bool` variable. -/
macro_rules | `(tactic| csp_fact) => `(tactic| exact semCast_bool_bool _ _)

/-- The value of the type `bool` as the test of an `if`. -/
theorem boolVal_bool (b : Bool) (m : Mem) :
    boolVal (Val.ofBool b) (.Tint .IBool .Unsigned noattr) m = some b := by
  cases b <;> rfl

/-- The test of an `if` is a value of the type `bool` that is `Val.ofBool true` or
`Val.ofBool false`: the tactic goes to the branch of the value. -/
macro "step_if_bool" : tactic => `(tactic| (
  csp_simple
  refine wp_val_if (boolVal_bool _ _) ?_ ?_ <;> (intro hbool; cases hbool)))

end Lz4Proof
