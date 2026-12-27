import Lz4Proof.Program.View
import Lz4Proof.Lib.Ptr
import Lz4Proof.Lib.Tactics

/-!
# Comparisons and pointer arithmetic on `BYTE*` (`T3`)

Shared lemmas for `==`, `>`, `>=`, `<=`, `-` on two `BYTE*` pointers into the same CompCert
memory block, and `weakValidPointer` derivations from `BytesIn` / `Mem.rangePerm`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-- `p == q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semEq_T3 (ce : CompositeEnv) {m : Mem} {b : Block} {x y : Int} (hx : UR 64 x)
    (hy : UR 64 y) (h1 : Mem.weakValidPointer m b x = true)
    (h2 : Mem.weakValidPointer m b y = true) :
    semBinaryOperation ce .Oeq (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (Val.ofBool (decide (x = y))) := by
  rw [← ptrofs_unsigned_repr hx] at h1
  rw [← ptrofs_unsigned_repr hy] at h2
  simp only [Mem.weakValidPointer] at h1 h2
  have e : Ptrofs.cmpu .Ceq (Ptrofs.repr x) (Ptrofs.repr y) = decide (x = y) := by
    show Wrd.eq (Wrd.repr 64 x) (Wrd.repr 64 y) = decide (x = y)
    exact eq_repr_u hx hy
  simp only [semBinaryOperation, semCmp, classifyCmp, T3, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, h1, h2,
    Bool.and_true, e]
  rfl

/-- `p < q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semLt_T3 (ce : CompositeEnv) {m : Mem} {b : Block} {x y : Int} (hx : UR 64 x)
    (hy : UR 64 y) (h1 : Mem.weakValidPointer m b x = true)
    (h2 : Mem.weakValidPointer m b y = true) :
    semBinaryOperation ce .Olt (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (Val.ofBool (decide (x < y))) := by
  rw [← ptrofs_unsigned_repr hx] at h1
  rw [← ptrofs_unsigned_repr hy] at h2
  simp only [Mem.weakValidPointer] at h1 h2
  have e : Ptrofs.cmpu .Clt (Ptrofs.repr x) (Ptrofs.repr y) = decide (x < y) := ltu_repr hx hy
  simp only [semBinaryOperation, semCmp, classifyCmp, T3, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, h1, h2,
    Bool.and_true, e]
  rfl

/-- `p > q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semGt_T3 (ce : CompositeEnv) {m : Mem} {b : Block} {x y : Int} (hx : UR 64 x)
    (hy : UR 64 y) (h1 : Mem.weakValidPointer m b x = true)
    (h2 : Mem.weakValidPointer m b y = true) :
    semBinaryOperation ce .Ogt (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (Val.ofBool (decide (y < x))) := by
  rw [← ptrofs_unsigned_repr hx] at h1
  rw [← ptrofs_unsigned_repr hy] at h2
  simp only [Mem.weakValidPointer] at h1 h2
  have e : Ptrofs.cmpu .Cgt (Ptrofs.repr x) (Ptrofs.repr y) = decide (y < x) := ltu_repr hy hx
  simp only [semBinaryOperation, semCmp, classifyCmp, T3, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, h1, h2,
    Bool.and_true, e]
  rfl

/-- `p >= q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semGe_T3 (ce : CompositeEnv) {m : Mem} {b : Block} {x y : Int} (hx : UR 64 x)
    (hy : UR 64 y) (h1 : Mem.weakValidPointer m b x = true)
    (h2 : Mem.weakValidPointer m b y = true) :
    semBinaryOperation ce .Oge (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (Val.ofBool (decide (y ≤ x))) := by
  rw [← ptrofs_unsigned_repr hx] at h1
  rw [← ptrofs_unsigned_repr hy] at h2
  simp only [Mem.weakValidPointer] at h1 h2
  have e : Ptrofs.cmpu .Cge (Ptrofs.repr x) (Ptrofs.repr y) = decide (y ≤ x) := by
    show (!Wrd.ltu (Wrd.repr 64 x) (Wrd.repr 64 y)) = _
    rw [ltu_repr hx hy]
    simp only [Int.not_lt, ← decide_not]
  simp only [semBinaryOperation, semCmp, classifyCmp, T3, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, h1, h2,
    Bool.and_true, e]
  rfl

/-- `p <= q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semLe_T3 (ce : CompositeEnv) {m : Mem} {b : Block} {x y : Int} (hx : UR 64 x)
    (hy : UR 64 y) (h1 : Mem.weakValidPointer m b x = true)
    (h2 : Mem.weakValidPointer m b y = true) :
    semBinaryOperation ce .Ole (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (Val.ofBool (decide (x ≤ y))) := by
  rw [← ptrofs_unsigned_repr hx] at h1
  rw [← ptrofs_unsigned_repr hy] at h2
  simp only [Mem.weakValidPointer] at h1 h2
  have e : Ptrofs.cmpu .Cle (Ptrofs.repr x) (Ptrofs.repr y) = decide (x ≤ y) := by
    show (!Wrd.ltu (Wrd.repr 64 y) (Wrd.repr 64 x)) = _
    rw [ltu_repr hy hx]
    simp only [Int.not_lt, ← decide_not]
  simp only [semBinaryOperation, semCmp, classifyCmp, T3, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, h1, h2,
    Bool.and_true, e]
  rfl

/-- `unlikely(c)` / `likely(c)` lowers to `(c != 0)` on a `Val.ofBool b`. -/
theorem semNe_ofBool_zero (ce : CompositeEnv) (b : Bool) (m : Mem) :
    semBinaryOperation ce .One (Val.ofBool b) T17 (.Vint (Wrd.repr 32 0)) T17 m =
      some (Val.ofBool b) := by
  cases b <;> rfl

macro_rules | `(tactic| csp_fact) => `(tactic| exact semNe_ofBool_zero _ _ _)

theorem divs_one_64 (a : Wrd 64) : Wrd.divs a (Wrd.repr 64 1) = a := by
  have h1 : Wrd.signed (Wrd.repr 64 1) = 1 := signed_repr (by decide) (by decide)
  unfold Wrd.divs
  rw [h1]
  simp only [zquot, Int.tdiv_one, Wrd.repr, Wrd.signed, BitVec.ofInt_toInt]

/-- `p - q` on two `BYTE*` (`T3`) pointers in the same block. -/
theorem semSub_T3 (ce : CompositeEnv) (m : Mem) (b : Block) (x y : Int) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr x)) T3 (.Vptr b (Ptrofs.repr y)) T3 m =
      some (.Vlong (Wrd.repr 64 (x - y))) := by
  have e : Wrd.divs (Ptrofs.sub (Ptrofs.repr x) (Ptrofs.repr y)) (Ptrofs.repr 1) =
      Wrd.repr 64 (x - y) := by
    show Wrd.divs (Wrd.sub (Wrd.repr 64 x) (Wrd.repr 64 y)) (Wrd.repr 64 1) = _
    rw [sub_repr, divs_one_64]
  unfold semBinaryOperation semSub
  rw [show classifySub T3 T3 = SubCase.pp T2 from rfl]
  simp only [beq_self_eq_true, ite_true]
  rw [show sizeof ce T2 = 1 from rfl]
  rw [show (decide ((0 : Int) < 1) && decide ((1 : Int) ≤ Ptrofs.maxSigned)) = true from by decide]
  simp only [ite_true]
  rw [e]
  exact congrArg some (Exec.vptrofs_eq _)

theorem weakValid_of_rangePerm_le {m : Mem} {b : Block} {lo hi : Int} {p : Permission}
    (h : Mem.rangePerm m b lo hi .Cur p = true) {o : Int} (h0 : lo ≤ o) (h1 : o ≤ hi)
    (hne : lo < hi) : Mem.weakValidPointer m b o = true := by
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true]
  by_cases hx : o < hi
  · exact Or.inl (perm_nonempty' ((rangePerm_iff m b .Cur p lo hi).1 h o h0 hx))
  · exact Or.inr (perm_nonempty' ((rangePerm_iff m b .Cur p lo hi).1 h (o - 1) (by omega)
      (by omega)))

theorem weakValid_of_bytesIn {m : Mem} {b : Block} {o : Int} {bs : List UInt8}
    (hB : BytesIn m b o bs) {x : Int} (h0 : o ≤ x) (h1 : x ≤ o + bs.length)
    (hne : 0 < bs.length) : Mem.weakValidPointer m b x = true := by
  have hR : Mem.rangePerm m b o (o + bs.length) .Cur .Readable = true := by
    unfold BytesIn Mem.loadbytes at hB
    split at hB
    · rename_i hp; exact hp
    · cases hB
  exact weakValid_of_rangePerm_le hR h0 h1 (by omega)

theorem weakValid_of_permsGe {m₀ m : Mem} (hK : PermsGe (fun _ _ => True) m₀ m)
    {b : Block} {o : Int} (hv : Mem.weakValidPointer m₀ b o = true) :
    Mem.weakValidPointer m b o = true := by
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true] at hv ⊢
  rcases hv with h1 | h2
  · exact Or.inl (hK b o .Cur .Nonempty trivial h1)
  · exact Or.inr (hK b (o - 1) .Cur .Nonempty trivial h2)

end Lz4Proof
