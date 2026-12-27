import Lz4Proof.Decompress64k.SafeMatch

/-!
# Reusable ProofCert step helpers shared by `SafeLoop` and `FastLoop`

Provides clean, fast-compiling building blocks used identically in both loops of
`LZ4_decompress_generic`:
- `loc_of_rvl`: updates `Loc` via `loc_cell` after `read_variable_length(&ip, ilimit)`.
- `step_token_postincr`: executes `token = *ip++` for both `token` (`1463371293`) and
  `token__1` (`290200592401949`).
- `sem_shr4_u32` / `sem_and15_u32`: exact bit-level specs for `token >> 4` and `token & 15`.
- `sem_u64_eq`, `sem_u64_ne`, `sem_u64_le`, `sem_u64_ge`, `sem_u64_add`, `sem_u64_sub_neg1`:
  64-bit unsigned (`size_t`) comparisons and arithmetic.
- `sem_i64_ge_i32`, `sem_i64_lt_i32`: signed `ptrdiff_t` vs `int` comparisons.
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Arithmetic & bitwise evaluation lemmas -/

theorem sem_shr4_u32 (ce : CompositeEnv) (tok : UInt8) (m : Mem) :
    semBinaryOperation ce .Oshr (.Vint (Wrd.repr 32 tok.toNat)) T0
      (.Vint (Wrd.repr 32 4)) T17 m =
      some (.Vint (Wrd.repr 32 (tok.toNat / 16))) := by
  have hlt : tok.toNat < 256 := tok.toNat_lt
  dsimp only [semBinaryOperation]
  unfold semShr semShift
  rw [show classifyShift T0 T17 = ShiftCase.ii .Unsigned from rfl]
  dsimp only
  have h4 : Wrd.ltu (Wrd.repr 32 4) (Wrd.iwordsize 32) = true := by decide
  simp only [h4, ite_true]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.shru, Wrd.repr, BitVec.toNat_ofInt]
  have h4eq : ((4 : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 4 := by decide
  rw [h4eq]
  simp only [show ¬ ((4 : Nat) ≥ 32) by decide, ite_false, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem sem_and15_u32 (ce : CompositeEnv) (tok : UInt8) (m : Mem) :
    semBinaryOperation ce .Oand (.Vint (Wrd.repr 32 tok.toNat)) T0
      (.Vint (Wrd.repr 32 15)) T0 m =
      some (.Vint (Wrd.repr 32 (tok.toNat % 16))) := by
  have hlt : tok.toNat < 256 := tok.toNat_lt
  dsimp only [semBinaryOperation]
  unfold semAnd semBinarith
  rw [show classifyBinarith T0 T0 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vint (Wrd.repr 32 tok.toNat)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 tok.toNat)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 15)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 15)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 2
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofInt 32 tok.toNat &&& BitVec.ofInt 32 15).toNat = (BitVec.ofInt 32 (tok.toNat % 16)).toNat
  rw [BitVec.toNat_and]
  simp only [BitVec.toNat_ofInt]
  have h15 : ((15 : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 15 := by decide
  have ht : ((tok.toNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = tok.toNat := by omega
  have hm : ((tok.toNat : Int) % 16 % ((2 ^ 32 : Nat) : Int)).toNat = tok.toNat % 16 := by omega
  rw [h15, ht, hm]
  exact Nat.and_two_pow_sub_one_eq_mod tok.toNat 4

theorem semCast_u32_to_u64 (u : Nat) (hu : u < 2 ^ 32) (m : Mem) :
    semCast (.Vint (Wrd.repr 32 u)) T0 T8 m = some (.Vlong (Wrd.repr 64 u)) := by
  unfold semCast
  rw [show classifyCast T0 T8 = CastCase.i2l .Unsigned from rfl]
  dsimp only [castIntLong]
  congr 2
  rw [LibMem.unsigned_repr (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 32)]

theorem semCast_u16_to_u64 (u : Nat) (hu : u < 2 ^ 16) (m : Mem) :
    semCast (.Vint (Wrd.repr 32 u)) T20 T8 m = some (.Vlong (Wrd.repr 64 u)) := by
  unfold semCast
  rw [show classifyCast T20 T8 = CastCase.i2l .Unsigned from rfl]
  dsimp only [castIntLong]
  congr 2
  rw [LibMem.unsigned_repr (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 32)]

theorem sem_u64_add (ce : CompositeEnv) {a b : Nat} (m : Mem) :
    semBinaryOperation ce .Oadd (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (.Vlong (Wrd.repr 64 ((a + b : Nat) : Int))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T8 T8 = AddCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 2
  show Wrd.add (Wrd.repr 64 a) (Wrd.repr 64 b) = Wrd.repr 64 ((a + b : Nat) : Int)
  rw [add_repr]; simp only [Int.natCast_add]

theorem sem_u64_eq (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Oeq (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (a = b))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Ceq (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (a = b))
  congr 1
  simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofInt] at ht
    omega

theorem sem_u64_ne (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .One (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (a ≠ b))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cne (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (a ≠ b))
  congr 1
  simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofInt] at ht
    omega

theorem sem_u64_le (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Ole (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (a ≤ b))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vlong (Wrd.repr 64 b)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cle (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (a ≤ b))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ b) (by omega : (b : Int) < 2 ^ 64)]
  by_cases h : a ≤ b
  · simp [h, show ¬ ((b : Int) < (a : Int)) by omega]
  · simp [h, show (b : Int) < (a : Int) by omega]

theorem sem_u64_eq_u32 (ce : CompositeEnv) {a u : Nat}
    (ha : a < 2 ^ 64) (hu : u < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Oeq (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 u)) T0 m =
      some (Val.ofBool (decide (a = u))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T0 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T0 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 u)) T0 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 u)) := semCast_u32_to_u64 u hu m
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Ceq (Wrd.repr 64 a) (Wrd.repr 64 u)) = Val.ofBool (decide (a = u))
  congr 1
  simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
  by_cases h : a = u
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofInt] at ht
    omega

theorem sem_u64_ne_u32 (ce : CompositeEnv) {a u : Nat}
    (ha : a < 2 ^ 64) (hu : u < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .One (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 u)) T0 m =
      some (Val.ofBool (decide (a ≠ u))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T0 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T0 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 u)) T0 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 u)) := semCast_u32_to_u64 u hu m
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cne (Wrd.repr 64 a) (Wrd.repr 64 u)) = Val.ofBool (decide (a ≠ u))
  congr 1
  simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
  by_cases h : a = u
  · subst h; simp
  · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofInt] at ht
    omega

theorem sem_u64_ge_i32 (ce : CompositeEnv) {a k : Nat}
    (ha : a < 2 ^ 64) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Oge (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (k ≤ a))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Unsigned noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := (k : Int)) (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 64 a) (Wrd.repr 64 k)) = Val.ofBool (decide (k ≤ a))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ k) (by omega : (k : Int) < 2 ^ 64)]
  by_cases h : k ≤ a
  · simp [h, show ¬ ((a : Int) < (k : Int)) by omega]
  · simp [h, show (a : Int) < (k : Int) by omega]

theorem sem_u64_lt_i32 (ce : CompositeEnv) {a k : Nat}
    (ha : a < 2 ^ 64) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Olt (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (a < k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Unsigned noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := (k : Int)) (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Clt (Wrd.repr 64 a) (Wrd.repr 64 k)) = Val.ofBool (decide (a < k))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ k) (by omega : (k : Int) < 2 ^ 64)]
  by_cases h : a < k
  · simp [h, show (a : Int) < (k : Int) by omega]
  · simp [h, show ¬ ((a : Int) < (k : Int)) by omega]

theorem sem_i64_ge_i32 (ce : CompositeEnv) {d k : Int}
    (hd : -2 ^ 63 ≤ d ∧ d < 2 ^ 63) (hk : -2 ^ 31 ≤ k ∧ k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Oge (.Vlong (Wrd.repr 64 d)) T15 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (k ≤ d))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T15 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T15 T17 = BinarithCase.l .Signed from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 d)) T15 (.Tlong .Signed noattr) m =
      some (.Vlong (Wrd.repr 64 d)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Signed noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Signed noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := k) (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmp .Cge (Wrd.repr 64 d) (Wrd.repr 64 k)) = Val.ofBool (decide (k ≤ d))
  congr 1
  simp only [Wrd.cmp, Wrd.lt,
    LibMem.signed_repr64 (z := d) (by omega) (by omega),
    LibMem.signed_repr64 (z := k) (by omega) (by omega)]
  by_cases h : k ≤ d
  · simp [h, show ¬ (d < k) by omega]
  · simp [h, show d < k by omega]

theorem sem_i64_lt_i32 (ce : CompositeEnv) {d k : Int}
    (hd : -2 ^ 63 ≤ d ∧ d < 2 ^ 63) (hk : -2 ^ 31 ≤ k ∧ k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Olt (.Vlong (Wrd.repr 64 d)) T15 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (d < k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T15 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T15 T17 = BinarithCase.l .Signed from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 d)) T15 (.Tlong .Signed noattr) m =
      some (.Vlong (Wrd.repr 64 d)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Signed noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Signed noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := k) (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmp .Clt (Wrd.repr 64 d) (Wrd.repr 64 k)) = Val.ofBool (decide (d < k))
  congr 1
  simp only [Wrd.cmp, Wrd.lt,
    LibMem.signed_repr64 (z := d) (by omega) (by omega),
    LibMem.signed_repr64 (z := k) (by omega) (by omega)]

theorem sem_u64_ge_u32 (ce : CompositeEnv) {a u : Nat}
    (ha : a < 2 ^ 64) (hu : u < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Oge (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 u)) T0 m =
      some (Val.ofBool (decide (u ≤ a))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T0 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T0 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 u)) T0 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 u)) := semCast_u32_to_u64 u hu m
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 64 a) (Wrd.repr 64 u)) = Val.ofBool (decide (u ≤ a))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 64)]
  by_cases h : u ≤ a
  · simp [h, show ¬ ((a : Int) < (u : Int)) by omega]
  · simp [h, show (a : Int) < (u : Int) by omega]

theorem sem_u64_sub_neg1 (ce : CompositeEnv) {k : Nat} (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Osub (.Vlong (Wrd.repr 64 (-1))) T8
      (.Vint (Wrd.repr 32 k)) T17 m =
      some (.Vlong (Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T8 T17 = SubCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 (-1))) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 (-1))) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T17 (.Tlong .Unsigned noattr) = CastCase.i2l .Signed from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.signed_repr32 (z := (k : Int)) (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  apply congrArg (fun w => some (Val.Vlong w))
  show Wrd.sub (Wrd.repr 64 (-1)) (Wrd.repr 64 k) = Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int)
  rw [sub_repr]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  unfold rvlErrorVal
  omega

theorem semAdd_T3_int (ce : CompositeEnv) {b : Block} {s d : Int}
    (hd : -2 ^ 31 ≤ d ∧ d < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 d)) T17 m =
      some (.Vptr b (Ptrofs.repr (s + d))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T3 T17 = AddCase.pi T2 .Signed from rfl]
  simp only [semAddPtrInt]
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Signed (Wrd.repr 32 d) = Ptrofs.repr d := by
    simp only [ptrofsOfInt, Ptrofs.ofInts, Ptrofs.repr]
    rw [LibMem.signed_repr32 (z := d) (by omega) (by omega)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.add, Ptrofs.repr, add_repr]

/-! ## `loc_cell` wrapper for `read_variable_length(&ip, ilimit)` -/

/-- After `read_variable_length(&ip, ilimit)` modifies only the local `ip` cell
    `(m₀.nextblock + 11, 0..8)` and stores `newIp`, `Loc` updates slot 11 cleanly. -/
theorem loc_of_rvl_ip {e : CEnv} {m₀ m m' : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {newIp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m vs)
    (hmod : Modif (rng (m₀.nextblock + 11) 0 8) m m')
    (hload : Mem.load .Mptr m' (m₀.nextblock + 11) 0 = some (.Vptr bSrc (Ptrofs.repr newIp))) :
    Loc ge fn_LZ4_decompress_generic e m₀ W m'
      (vs.set 11 (some (.Vptr bSrc (Ptrofs.repr newIp)))) :=
  loc_cell hL (j := 11) (by decide) (by rfl) hmod.unch
    (fun b _ hb ⟨hEq, _, _⟩ => hb hEq)
    (fun o k p hp => hmod.perm (m₀.nextblock + 11) o k p trivial hp)
    hload

/-- Extract validAccess + current value of local `ip` (slot 11) from `Loc` for `&ip` calls. -/
theorem ip_cell_of_loc {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {ipOff : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m vs)
    (hip : vs[11]? = some (some (.Vptr bSrc (Ptrofs.repr ipOff)))) :
    Mem.load .Mptr m (m₀.nextblock + 11) 0 = some (.Vptr bSrc (Ptrofs.repr ipOff)) ∧
    Mem.validAccess m .Mptr (m₀.nextblock + 11) 0 .Writable = true := by
  obtain ⟨hbk, hslot⟩ := hL.frame.blk 11 (by decide)
  obtain ⟨ch, hcm, hld⟩ := hslot _ hip
  have hch : ch = .Mptr := by
    dsimp only [declChunk, decls, fn_LZ4_decompress_generic, T3, accessMode] at hcm
    cases hcm; rfl
  subst hch
  refine ⟨hld, ?_⟩
  unfold Mem.validAccess
  refine Bool.and_eq_true_iff.2 ⟨?_, by decide⟩
  refine (rangePerm_iff m (m₀.nextblock + 11) .Cur .Writable 0 8).2 fun o h1 h2 => ?_
  have hfr := hbk.perm o h1 (by change o < sizeof ge.genvCenv T3; exact h2)
  exact perm_of_freeable hfr

/-! ## Stepping `token = *ip++` (post-increment of `ip` + byte load) -/

/-- Execute `Sdo (Eassign (Evar tokVar T0) (Evalof (Ederef (Epostincr Incr (Evar 5714 T3) T3) T2) T2) T0)`
    where `ip` (slot 11) points to `srcOff + ipRel` (`ipRel < srcBytes.length`). -/
theorem step_read_token {c : Ctx} {Q : Trace → Val → Mem → Prop} {e : CEnv} {k : Cont} {n : Nat}
    {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {srcOff ipRel : Nat} {srcBytes : List UInt8}
    {tokVar : Ident}
    (hcge : c.ge = ge)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m vs)
    (hwf : Mem.Wf m)
    (hbSrc_lt : bSrc < m₀.nextblock)
    (hSrc : BytesIn m bSrc srcOff srcBytes)
    (hip_lt : ipRel < srcBytes.length)
    (hsrc_bound : srcOff + srcBytes.length < 2 ^ 64)
    (hip_slot : vs[11]? = some (some (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel)))))
    (htok_j : idx fn_LZ4_decompress_generic tokVar < (decls fn_LZ4_decompress_generic).length)
    (htok_x : (decls fn_LZ4_decompress_generic)[idx fn_LZ4_decompress_generic tokVar].1 = tokVar)
    (htok_ty : (decls fn_LZ4_decompress_generic)[idx fn_LZ4_decompress_generic tokVar].2 = T0)
    (hcont : ∀ m1 m2,
      Mem.store .Mptr m (m₀.nextblock + 11) 0 (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))) = some m1 →
      Mem.store .Mint32 m1 (m₀.nextblock + idx fn_LZ4_decompress_generic tokVar) 0
        (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)) = some m2 →
      Loc ge fn_LZ4_decompress_generic e m₀ W m2
        ((vs.set 11 (some (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))))).set
          (idx fn_LZ4_decompress_generic tokVar)
          (some (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)))) →
      Wp c Q n E0 (.State fn_LZ4_decompress_generic .Sskip k e m2)) :
    Wp c Q n E0
      (.State fn_LZ4_decompress_generic
        (.Sdo (.Eassign (.Evar tokVar T0)
          (.Evalof (.Ederef (.Epostincr .Incr (.Evar 5714 T3) T3) T2) T2) T0))
        k e m) := by
  refine wp_det det_do ?_
  have hadd1 : semBinaryOperation ge.genvCenv .Oadd
      (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel))) T3 (.Vint (Wrd.repr 32 1)) T17 m =
      some (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))) := by
    have h := semAdd_T3_int ge.genvCenv (b := bSrc) (s := ((srcOff + ipRel : Nat) : Int)) (d := 1)
      ⟨by omega, by omega⟩ m
    have heq : ((srcOff + ipRel : Nat) : Int) + 1 = ((srcOff + (ipRel + 1) : Nat) : Int) := by
      omega
    rwa [heq] at h
  have hip_idx : vs[idx fn_LZ4_decompress_generic 5714]? =
      some (some (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel)))) := hip_slot
  refine wp_incr_loc_at'
    (C := fun r => .Eassign (.Evar tokVar T0) (.Evalof (.Ederef r T2) T2) T0)
    rfl (hcge ▸ hL) (x := 5714) (by decide) rfl rfl (by rw [hcge]; rfl) rfl
    hip_idx (by rw [hcge]; exact hadd1) rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hSrc1 : BytesIn m1 bSrc srcOff srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  let tok := srcBytes[ipRel]'hip_lt
  have hload_tok : Mem.load .Mint8unsigned m1 bSrc ((srcOff + ipRel : Nat) : Int) =
      some (.Vint (Wrd.repr 32 tok.toNat)) := by
    have h := LibMem.load_byte_of_loadbytes hSrc1 hip_lt
    have heq : (srcOff : Int) + (ipRel : Int) = ((srcOff + ipRel : Nat) : Int) := by omega
    rwa [heq] at h
  have hev_tok : Cstrategy.EvalSimpleRvalue c.ge e m1
      (.Evalof (.Ederef (.Eval (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel))) T3) T2) T2)
      (.Vint (Wrd.repr 32 tok.toNat)) :=
    ev_load (ty := T2) (lv_deref (ty := T2) (.esr_val _ _)) rfl rfl rfl (by
      simp only [Mem.loadv,
        ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((srcOff : Int) + (ipRel : Int)))]
      rw [show (srcOff : Int) + (ipRel : Int) = ((srcOff + ipRel : Nat) : Int) by omega]
      exact hload_tok)
  have hcast_tok : semCast (.Vint (Wrd.repr 32 tok.toNat)) T2 T0 m1 =
      some (.Vint (Wrd.repr 32 tok.toNat)) := rfl
  refine wp_set_loc_at' (C := id) rfl hL1 (x := tokVar) htok_j htok_x htok_ty
    (by rw [hcge]; rfl) (by rfl) hev_tok hcast_tok rfl fun m2 hL2 hst2 => ?_
  refine wp_det det_val_do ?_
  exact hcont m1 m2 hst1 hst2 (by rw [hcge] at hL2; exact hL2)

theorem sem_and_ofBool (ce : CompositeEnv) (a b : Bool) (m : Mem) :
    semBinaryOperation ce .Oand (Val.ofBool a) T17 (Val.ofBool b) T17 m =
      some (Val.ofBool (a && b)) := by
  cases a <;> cases b <;> rfl

theorem sem_or_ofBool (ce : CompositeEnv) (a b : Bool) (m : Mem) :
    semBinaryOperation ce .Oor (Val.ofBool a) T17 (Val.ofBool b) T17 m =
      some (Val.ofBool (a || b)) := by
  cases a <;> cases b <;> rfl

theorem sem_ne0_ofBool (ce : CompositeEnv) (a : Bool) (m : Mem) :
    semBinaryOperation ce .One (Val.ofBool a) T17 (.Vint (Wrd.repr 32 0)) T17 m =
      some (Val.ofBool a) := by
  cases a <;> rfl

theorem wildCopyLen_bounds (K : Nat) (hK : 0 < K) (op ll : Nat) :
    ll ≤ wildCopyLen K op (op + ll) ∧ wildCopyLen K op (op + ll) ≤ ll + K := by
  unfold wildCopyLen
  by_cases h : ll = 0
  · subst h; simp
  · have hlt : op < op + ll := by omega
    simp only [hlt, ite_true]
    have hsub : op + ll - op = ll := by omega
    rw [hsub]
    have h1 : ll ≤ K * ((ll + K - 1) / K) := by
      have hdiv := Nat.div_add_mod (ll + K - 1) K
      have hmod := Nat.mod_lt (ll + K - 1) hK
      omega
    have h2 : K * ((ll + K - 1) / K) ≤ ll + K - 1 := by
      have hdiv := Nat.div_add_mod (ll + K - 1) K
      omega
    exact ⟨h1, by omega⟩

theorem wildCopyLen8_bounds (op ll : Nat) :
    ll ≤ wildCopyLen 8 op (op + ll) ∧ wildCopyLen 8 op (op + ll) ≤ ll + 8 :=
  wildCopyLen_bounds 8 (by decide) op ll

theorem baseWrittenLen_bounds (op ll : Nat) :
    ll ≤ baseWrittenLen op (op + ll) ∧ baseWrittenLen op (op + ll) ≤ ll + 16 := by
  unfold baseWrittenLen
  by_cases h : op + 16 < op + ll
  · simp only [h, ite_true]
    have hwc := wildCopyLen_bounds 8 (by decide) (op + 16) (ll - 16)
    have heq : op + 16 + (ll - 16) = op + ll := by omega
    rw [heq] at hwc
    omega
  · simp only [h, ite_false]; omega

theorem periodicList_take_eq_copyMatchOut (pref : List UInt8) (hp : 0 < pref.length)
    {n m : Nat} (hle : n ≤ m) :
    (periodicList pref m).take n = copyMatchOut pref n := by
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic pref hp n]
  apply List.ext_getElem
  · simp [periodicList_length, hle]
  · intro i hi1 hi2
    have hi_n : i < n := by simp [periodicList_length, hle] at hi1; exact hi1
    simp only [periodicList, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range]
    congr 1
    rw [Nat.add_comm, Nat.add_mod_right]

end Decompress64k
end Lz4Proof
