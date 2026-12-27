import SafeCompCert.CsemDirect.WP

/-!
# 64-bit unsigned integers of the C program

The ProofCert library has the lemmas for the type `int`. The reference decoder uses `uint64_t`
and `size_t` for all its numbers. This file has the semantics of the C operators for these
values, for the tactic `csp_eval`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP

/-- A shift to the left of a 64-bit value by a 64-bit amount that is less than 64. -/
theorem semShl_ll (ce : CompositeEnv) (m : Mem) (n1 n2 : Wrd 64) (sg1 sg2 : Signedness)
    (a1 a2 : Attr) (h : Wrd.ltu n2 (Wrd.iwordsize 64) = true) :
    semBinaryOperation ce .Oshl (.Vlong n1) (.Tlong sg1 a1) (.Vlong n2) (.Tlong sg2 a2) m =
      some (.Vlong (Wrd.shl n1 n2)) := by
  show (if Wrd.ltu n2 (Wrd.iwordsize 64) then some (Val.Vlong (Wrd.shl n1 n2)) else none) = _
  rw [h]; rfl

/-- `n < 64` as the condition of a shift. -/
theorem ltu_iwordsize {x : Int} (h0 : 0 ≤ x) (h1 : x < 64) :
    Wrd.ltu (Wrd.repr 64 x) (Wrd.iwordsize 64) = true := by
  have := ltu_repr (w := 64) (x := x) (y := 64) ⟨h0, by omega⟩ ⟨by decide, by decide⟩
  rw [show Wrd.iwordsize 64 = Wrd.repr 64 64 from rfl, this]
  simpa using h1

/-- A shift to the right of an unsigned 64-bit value by a 64-bit amount that is less than 64. -/
theorem semShr_ll_u (ce : CompositeEnv) (m : Mem) (n1 n2 : Wrd 64) (sg2 : Signedness)
    (a1 a2 : Attr) (h : Wrd.ltu n2 (Wrd.iwordsize 64) = true) :
    semBinaryOperation ce .Oshr (.Vlong n1) (.Tlong .Unsigned a1) (.Vlong n2) (.Tlong sg2 a2) m =
      some (.Vlong (Wrd.shru n1 n2)) := by
  show (if Wrd.ltu n2 (Wrd.iwordsize 64) then some (Val.Vlong (Wrd.shru n1 n2)) else none) = _
  rw [h]; rfl

/-- A shift to the right of an unsigned 64-bit value by an amount of the type `int` that is
less than 64 (`value >> 33`). -/
theorem semShr_li_u (ce : CompositeEnv) (m : Mem) (n1 : Wrd 64) (n2 : Wrd 32)
    (a1 a2 : Attr) (h : Wrd.ltu n2 (Wrd.repr 32 64) = true) :
    semBinaryOperation ce .Oshr (.Vlong n1) (.Tlong .Unsigned a1) (.Vint n2)
        (.Tint .I32 .Signed a2) m =
      some (.Vlong (Wrd.shru n1 (Wrd.repr 64 (Wrd.unsigned n2)))) := by
  show (if Wrd.ltu n2 (Wrd.repr 32 64) then
    some (Val.Vlong (Wrd.shru n1 (Wrd.repr 64 (Wrd.unsigned n2)))) else none) = _
  rw [h]; rfl

/-- The condition of a shift, from the integer of the shift amount. -/
theorem ltu_iwordsize_of {n : Wrd 64} (h : Wrd.unsigned n < 64) :
    Wrd.ltu n (Wrd.iwordsize 64) = true := by
  simp only [Wrd.ltu, decide_eq_true_eq]
  exact h

/-- The operator `!` on the result of a comparison. -/
theorem semNotbool_ofBool (b : Bool) (sg : Signedness) (a : Attr) (m : Mem) :
    semUnaryOperation .Onotbool (Val.ofBool b) (.Tint .I32 sg a) m = some (Val.ofBool (!b)) := by
  cases b <;> rfl

/-- The operator `!` on a value of the type `bool`. -/
theorem semNotbool_bool (b : Bool) (a : Attr) (m : Mem) :
    semUnaryOperation .Onotbool (Val.ofBool b) (.Tint .IBool .Unsigned a) m =
      some (Val.ofBool (!b)) := by
  cases b <;> rfl

/-- The conversion of the result of a comparison (an `int`) to the type `bool`. -/
theorem semCast_ofBool_ret (b : Bool) (t1 t2 : CType) (m : Mem)
    (h1 : t1 = .Tint .I32 .Signed noattr) (h2 : t2 = .Tint .IBool .Unsigned noattr) :
    semCast (Val.ofBool b) t1 t2 m = some (Val.ofBool b) := by
  subst h1 h2
  cases b <;> rfl

/-- The range of an unsigned C integer, for a natural number. -/
theorem ur_natCast {w n : Nat} (h : n < 2 ^ w) : UR w (n : Int) :=
  ⟨Int.natCast_nonneg n, by exact_mod_cast h⟩

end Lz4Proof
