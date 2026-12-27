import Lz4Proof.Compress.Program.Extern
import Lz4Proof.Lib.PtrCmp

/-!
# Verification of Scalar & Pure Compressor Helpers (`lib/lz4.c`)

Proves absence of undefined behavior, memory purity (`Pure m m'`), and exact functional
correctness for the pure/scalar compressor building blocks directly on `lib/lz4.c`:

- `LZ4_isLittleEndian`
- `LZ4_compressBound` (total spec over all signed 32-bit inputs + literal-block sufficiency)
- `LZ4_sizeofState`
- `LZ4_clampAcceleration` (total spec over all signed 32-bit inputs)
- `LZ4_largeInputTableType` (64-bit: always `byU32`, without casting `src`)
- `LZ4_outputMayWrap` (64-bit: always `0`, without casting `dst`)
- `LZ4_dictInputMayWrap` (64-bit: always `0`, without casting `src`)
- `LZ4_hash4` (exact formula + strict table index bound `< 4096` / `< 8192`)
- `LZ4_hash5` (exact formula + strict table index bound `< 4096` / `< 8192`)
- `LZ4_NbCommonBytes` (exact formula + bit-exact theorem that for any nonzero 64-bit word `val`,
  the returned index `r < 8` is the position of the least-significant nonzero byte of `val`).
-/

namespace Lz4Proof.Compress

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Compress.Program.CompSrc WP
open SafeCompCert.Compress.MemSpec (byteMv)

set_option maxRecDepth 200000

/-! ## Shared helpers -/

/-- `Wrd.signed (Wrd.repr 32 a) = a` for any signed 32-bit integer. -/
private theorem signed_i32 {a : Int} (hlo : -2 ^ 31 ≤ a) (hhi : a < 2 ^ 31) :
    Wrd.signed (Wrd.repr 32 a) = a :=
  LibMem.signed_repr32 (by omega) (by omega)

/-- Helper: `semCmp` of two signed 32-bit `T15` integers (`Olt`, `Ogt`, `Oeq`). -/
private theorem sem_i32_cmp (ce : CompositeEnv) (op : BinaryOperation) (c : Comparison)
    (hop : (op = .Olt ∧ c = .Clt) ∨ (op = .Ogt ∧ c = .Cgt) ∨ (op = .Oeq ∧ c = .Ceq))
    {a b : Int} (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce op (.Vint (Wrd.repr 32 a)) T15 (.Vint (Wrd.repr 32 b)) T15 m =
      some (Val.ofBool (match c with
        | .Clt => decide (a < b)
        | .Cgt => decide (a > b)
        | .Ceq => decide (a = b)
        | _ => false)) := by
  have hsa := signed_i32 ha.1 ha.2
  have hsb := signed_i32 hb.1 hb.2
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T15 T15 = .default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
    dsimp only [binarithType]
    rw [show semCast (.Vint (Wrd.repr 32 a)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 a)) from rfl,
        show semCast (.Vint (Wrd.repr 32 b)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 b)) from rfl]
    simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T15 T15 = .default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
    dsimp only [binarithType]
    rw [show semCast (.Vint (Wrd.repr 32 a)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 a)) from rfl,
        show semCast (.Vint (Wrd.repr 32 b)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 b)) from rfl]
    simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T15 T15 = .default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
    dsimp only [binarithType]
    rw [show semCast (.Vint (Wrd.repr 32 a)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 a)) from rfl,
        show semCast (.Vint (Wrd.repr 32 b)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 b)) from rfl]
    simp only [Wrd.cmp, Wrd.eq]
    congr 1; congr 1
    by_cases h : a = b
    · subst h; simp
    · simp only [decide_eq_false h, beq_eq_false_iff_ne]
      intro heq; have := congrArg Wrd.signed heq; rw [hsa, hsb] at this; exact h this

/-- Helper: unsigned `Ogt` comparison of two `T0` (`unsigned int`) values. -/
private theorem sem_u32_gt (ce : CompositeEnv) {a b : Int}
    (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : 0 ≤ b ∧ b < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Ogt (.Vint (Wrd.repr 32 a)) T0 (.Vint (Wrd.repr 32 b)) T0 m =
      some (Val.ofBool (decide (a < 0 ∨ b < a))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T0 T0 = .default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T0 = .i .Unsigned from rfl]
  dsimp only [binarithType]
  rw [show semCast (.Vint (Wrd.repr 32 a)) T0 (.Tint .I32 .Unsigned noattr) m = some (.Vint (Wrd.repr 32 a)) from rfl,
      show semCast (.Vint (Wrd.repr 32 b)) T0 (.Tint .I32 .Unsigned noattr) m = some (.Vint (Wrd.repr 32 b)) from rfl]
  simp only [Wrd.cmpu, Wrd.ltu]
  have hub : Wrd.unsigned (Wrd.repr 32 b) = b := LibMem.unsigned_repr (by omega) (by omega)
  rw [hub]
  congr 1; congr 1
  by_cases hneg : a < 0
  · have hua : Wrd.unsigned (Wrd.repr 32 a) = a + 2 ^ 32 := by
      have h1 : Wrd.repr 32 a = Wrd.repr 32 (a + 2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [Wrd.repr, BitVec.toNat_ofInt]
        have hmod : (a + (2 ^ 32 : Int)) % (2 ^ 32 : Int) = a % (2 ^ 32 : Int) :=
          Int.add_emod_right a (2 ^ 32)
        have hpow : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
        rw [hpow, hmod]
      rw [h1]
      exact LibMem.unsigned_repr (by omega) (by omega)
    rw [hua]
    have hlt : decide (b < a + 2 ^ 32) = true := decide_eq_true (by omega)
    have hor : decide (a < 0 ∨ b < a) = true := decide_eq_true (Or.inl hneg)
    rw [hlt, hor]
  · have hua : Wrd.unsigned (Wrd.repr 32 a) = a := LibMem.unsigned_repr (by omega) (by omega)
    rw [hua]; simp only [hneg, false_or]

/-- Helper: 64-bit unsigned binary op (`Omul`, `Oand`, `Oxor`) on arbitrary `Wrd 64` values
    (parametric in `a b`, so the Lean kernel never unfolds 64-bit constants). -/
private theorem sem_u64_mul (ce : CompositeEnv) (a b : Wrd 64) (m : Mem) :
    semBinaryOperation ce .Omul (.Vlong a) T11 (.Vlong b) T11 m = some (.Vlong (Wrd.mul a b)) := rfl

private theorem sem_u64_and (ce : CompositeEnv) (a b : Wrd 64) (m : Mem) :
    semBinaryOperation ce .Oand (.Vlong a) T11 (.Vlong b) T11 m = some (.Vlong (Wrd.and a b)) := rfl

private theorem sem_u64_xor (ce : CompositeEnv) (a b : Wrd 64) (m : Mem) :
    semBinaryOperation ce .Oxor (.Vlong a) T11 (.Vlong b) T11 m = some (.Vlong (Wrd.xor a b)) := rfl

private theorem sem_u64_sub1 (ce : CompositeEnv) (a : Wrd 64) (m : Mem) :
    semBinaryOperation ce .Osub (.Vlong a) T11 (.Vint (Wrd.repr 32 1)) T15 m =
      some (.Vlong (Wrd.sub a (Wrd.repr 64 1))) := rfl

private theorem sem_u64_shl24 (ce : CompositeEnv) (a : Wrd 64) (m : Mem) :
    semBinaryOperation ce .Oshl (.Vlong a) T11 (.Vint (Wrd.repr 32 24)) T15 m =
      some (.Vlong (Wrd.shl a (Wrd.repr 64 24))) := rfl

private theorem sem_u64_shr_const (ce : CompositeEnv) (a : Wrd 64) (k : Int) (ty : CType)
    (hk : Wrd.ltu (Wrd.repr 32 k) (Wrd.repr 32 64) = true)
    (huk : Wrd.unsigned (Wrd.repr 32 k) = k)
    (hty : ty = T0 ∨ ty = T15) (m : Mem) :
    semBinaryOperation ce .Oshr (.Vlong a) T11 (.Vint (Wrd.repr 32 k)) ty m =
      some (.Vlong (Wrd.shru a (Wrd.repr 64 k))) := by
  rcases hty with rfl | rfl <;>
  · dsimp only [semBinaryOperation]; unfold semShr semShift
    rw [show classifyShift T11 _ = .li .Unsigned from rfl]
    simp only [hk, ↓reduceIte, huk]

private theorem sem_u64_cast_u32 (a : Wrd 64) (m : Mem) :
    semCast (.Vlong a) T11 T0 m = some (.Vint (Wrd.repr 32 (a.toNat : Int))) := rfl

private theorem semCast_T11_T11 (a : Wrd 64) (m : Mem) :
    semCast (.Vlong a) T11 T11 m = some (.Vlong a) := rfl

private theorem semCast_T0_T0 (a : Wrd 32) (m : Mem) :
    semCast (.Vint a) T0 T0 m = some (.Vint a) := rfl

/-! ## 1. `LZ4_isLittleEndian` -/

def isLittleEndianSpec : WP.Spec where
  X := Unit
  Pre := fun _ args _ => args = []
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 1) ∧ Pure m m'

private theorem load_byte0_of_store_u32_one {m m' : Mem} {b : Block} (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b 0 (.Vint (Wrd.repr 32 1)) = some m') :
    Mem.load .Mint8unsigned m' b 0 = some (.Vint (Wrd.repr 32 1)) := by
  have hlb := LibMem.loadbytes_store hpos hs
  have henc : encodeVal .Mint32 (.Vint (Wrd.repr 32 1)) =
      [byteMv 1, byteMv 0, byteMv 0, byteMv 0] := rfl
  rw [henc] at hlb
  have hB : BytesIn m' b 0 [1, 0, 0, 0] := hlb
  have hb0 := LibMem.load_byte_of_loadbytes hB (i := 0) (by decide)
  simpa using hb0

private def ty_union_le : CType :=
  match fn_LZ4_isLittleEndian.fnVars with
  | (_, ty) :: _ => ty
  | [] => .Tvoid

private def id_union_le : Ident :=
  match ty_union_le with
  | .Tunion id _ => id
  | _ => 0

private def co_union_le : Composite := (ge.genvCenv.get id_union_le).getD default

private theorem get_co_union_le : ge.genvCenv.get id_union_le = some co_union_le := by
  with_unfolding_all rfl

private theorem uoff_u : unionFieldOffset ge.genvCenv 94 co_union_le.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem uoff_c : unionFieldOffset ge.genvCenv 76 co_union_le.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem ty_union_le_eq : ty_union_le = .Tunion id_union_le noattr := by
  with_unfolding_all rfl

theorem LZ4_isLittleEndian_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_isLittleEndian isLittleEndianSpec := by
  rintro m₀ args ⟨⟩ rfl hflat n
  cstep_entry LZ4_isLittleEndian
  csp_steps
  have hva_u : Mem.validAccess m .Mint32 (m₀.nextblock + 0) 0 .Writable = true := by mem_valid
  have hst_ex : ∃ m', Mem.store .Mint32 m (m₀.nextblock + 0) 0 (.Vint (Wrd.repr 32 1)) = some m' := by
    unfold Mem.store; simp only [hva_u, ite_true]; exact ⟨_, rfl⟩
  obtain ⟨m', hst⟩ := hst_ex
  have hlv_one : Cstrategy.EvalSimpleLvalue ge e m (.Evar 320984 ty_union_le)
      (m₀.nextblock + 0) Ptrofs.zero .Full :=
    lv_loc hL (by decide) (by rfl) (by rfl)
  have hrv_one := ev_copy hlv_one rfl rfl rfl
  have hlv_u : Cstrategy.EvalSimpleLvalue ge e m (.Efield (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 94 T0)
      (m₀.nextblock + 0) Ptrofs.zero .Full := by
    have h := Cstrategy.EvalSimpleLvalue.esl_field_union (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 94 T0
      (m₀.nextblock + 0) Ptrofs.zero id_union_le co_union_le noattr 0 .Full
      hrv_one ty_union_le_eq uoff_u get_co_union_le
    simpa only [show Ptrofs.add Ptrofs.zero (Ptrofs.repr 0) = Ptrofs.zero from by decide] using h
  have hassign : AssignLoc ge T0 m (m₀.nextblock + 0) Ptrofs.zero .Full
      (.Vint (Wrd.repr 32 1)) E0 m' (.Vint (Wrd.repr 32 1)) :=
    .assign_loc_value (.Vint (Wrd.repr 32 1)) .Mint32 m' rfl rfl
      (by simp only [Mem.storev, show Ptrofs.zero.unsigned = 0 from rfl]; exact hst)
  refine wp_assign_at (c := ctx S hS) rfl hlv_u (.esr_val _ _) (by rfl) hassign rfl rfl ?_
  have hlink' := link_store_block hst
  have hbyte0 : Mem.load .Mint8unsigned m' (m₀.nextblock + 0) 0 = some (.Vint (Wrd.repr 32 1)) :=
    load_byte0_of_store_u32_one (by omega) hst
  step_link hlink'
  csp_steps
  have hlv_one' : Cstrategy.EvalSimpleLvalue ge e m (.Evar 320984 ty_union_le)
      (m₀.nextblock + 0) Ptrofs.zero .Full :=
    lv_loc hL (by decide) (by rfl) (by rfl)
  have hrv_one' := ev_copy hlv_one' rfl rfl rfl
  have hlv_c : Cstrategy.EvalSimpleLvalue ge e m (.Efield (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T8)
      (m₀.nextblock + 0) Ptrofs.zero .Full := by
    have h := Cstrategy.EvalSimpleLvalue.esl_field_union (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T8
      (m₀.nextblock + 0) Ptrofs.zero id_union_le co_union_le noattr 0 .Full
      hrv_one' ty_union_le_eq uoff_c get_co_union_le
    simpa only [show Ptrofs.add Ptrofs.zero (Ptrofs.repr 0) = Ptrofs.zero from by decide] using h
  have hrv_c := ev_ref hlv_c rfl rfl rfl
  have hadd0 : semBinaryOperation ge.genvCenv .Oadd (.Vptr (m₀.nextblock + 0) Ptrofs.zero) T8
      (.Vint (Wrd.repr 32 0)) T15 m = some (.Vptr (m₀.nextblock + 0) Ptrofs.zero) := by
    unfold semBinaryOperation semAdd
    rw [show classifyAdd T8 T15 = AddCase.pi T2 .Signed from rfl]
    simp only [semAddPtrInt, sizeof_T2]
    have h0 : Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 1) (ptrofsOfInt .Signed (Wrd.repr 32 0))) =
        Ptrofs.zero := by decide
    rw [h0]
  have hrv_c0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oadd (.Evalof (.Efield (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T8) T8)
        (.Eval (.Vint (Wrd.repr 32 0)) T15) T3)
      (.Vptr (m₀.nextblock + 0) Ptrofs.zero) :=
    ev_binop hrv_c (.esr_val _ _) hadd0
  have hrv_ret : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Efield (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T8) T8)
        (.Eval (.Vint (Wrd.repr 32 0)) T15) T3) T2) T2)
      (.Vint (Wrd.repr 32 1)) :=
    ev_load (.esl_deref _ T2 _ _ hrv_c0) rfl rfl rfl
      (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hbyte0)
  refine wp_simple (c := ctx S hS) rfl (by intro _ _ h; cases h) hrv_ret ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_isLittleEndian_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_isLittleEndian
      (isLittleEndianSpec.full ge fdC_LZ4_isLittleEndian) :=
  (LZ4_isLittleEndian_body S hS).ok

/-! ## 2. `LZ4_compressBound` -/

/-- Mathematical specification of `LZ4_compressBound(isize)`. -/
def compressBoundSpecVal (isize : Int) : Int :=
  if isize < 0 ∨ 2113929216 < isize then 0
  else isize + isize / 255 + 16

/-- `LZ4_compressBound(isize)` is always large enough to encode an all-literals block of size `n`. -/
theorem compressBoundSpecVal_ge_literal_block {n : Int} (hlo : 0 ≤ n) (hhi : n ≤ 2113929216) :
    n + 1 + (if n < 15 then 0 else (n - 15) / 255 + 1) ≤ compressBoundSpecVal n := by
  have hnot : ¬ (n < 0 ∨ 2113929216 < n) := by omega
  unfold compressBoundSpecVal
  rw [ite_eq_right hnot]
  by_cases h15 : n < 15
  · rw [ite_eq_left h15]; omega
  · rw [ite_eq_right h15]; omega

def compressBoundSpec : WP.Spec where
  X := Int
  Pre := fun _ args isize =>
    args = [.Vint (Wrd.repr 32 isize)] ∧ -2 ^ 31 ≤ isize ∧ isize < 2 ^ 31
  Post := fun isize _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 (compressBoundSpecVal isize)) ∧ Pure m m'

theorem LZ4_compressBound_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_compressBound compressBoundSpec := by
  rintro m₀ args (isize : Int) ⟨rfl, hlo, hhi⟩ hflat n
  cstep_entry LZ4_compressBound
  refine wp_det det_return_some ?_
  have hev_isize : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 1317873426 T15) T15)
      (.Vint (Wrd.repr 32 isize)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hev_gt : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Ogt (.Ecast (.Evalof (.Evar 1317873426 T15) T15) T0)
        (.Ecast (.Eval (.Vint (Wrd.repr 32 2113929216)) T15) T0) T15)
      (Val.ofBool (decide (isize < 0 ∨ 2113929216 < isize))) :=
    ev_binop (ev_cast hev_isize rfl) (ev_cast (.esr_val _ _) rfl)
      (sem_u32_gt ge.genvCenv (b := 2113929216) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m)
  by_cases hoob : isize < 0 ∨ 2113929216 < isize
  · rw [decide_eq_true hoob] at hev_gt
    refine wp_condition_at (C := id) (b := true) rfl hev_gt rfl ?_
    refine wp_paren_at (C := id) rfl (.esr_val _ _) rfl ?_
    step_ret
    unfold compressBoundSpecVal; rw [ite_eq_left hoob]
    exact ⟨rfl, rfl, by step_frame⟩
  · rw [decide_eq_false hoob] at hev_gt
    refine wp_condition_at (C := id) (b := false) rfl hev_gt rfl ?_
    have hge0 : 0 ≤ isize := by omega
    have hs_i := signed_i32 hlo hhi
    have hs_255 : Wrd.signed (Wrd.repr 32 255) = 255 := by decide
    have hdiv : semBinaryOperation ge.genvCenv .Odiv
        (.Vint (Wrd.repr 32 isize)) T15 (.Vint (Wrd.repr 32 255)) T15 m =
        some (.Vint (Wrd.repr 32 (isize / 255))) := by
      dsimp only [semBinaryOperation]
      unfold semDiv semBinarith
      rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
      dsimp only [binarithType]
      rw [show semCast (.Vint (Wrd.repr 32 isize)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 isize)) from rfl,
          show semCast (.Vint (Wrd.repr 32 255)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 255)) from rfl]
      have hne0 : (Wrd.repr 32 255 == (0 : Wrd 32)) = false := by decide
      have hne_min : (Wrd.repr 32 255 == (Wrd.mone : Wrd 32)) = false := by decide
      simp only [hne0, hne_min, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Wrd.divs, hs_i, hs_255]
      congr 1; congr 1; congr 1
      unfold zquot
      exact Int.tdiv_eq_ediv_of_nonneg hge0
    have hadd1 : semBinaryOperation ge.genvCenv .Oadd
        (.Vint (Wrd.repr 32 isize)) T15 (.Vint (Wrd.repr 32 (isize / 255))) T15 m =
        some (.Vint (Wrd.repr 32 (isize + isize / 255))) := by
      unfold semBinaryOperation semAdd
      rw [show classifyAdd T15 T15 = .default from rfl]
      unfold semBinarith
      rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
      dsimp only [binarithType]
      rw [show semCast (.Vint (Wrd.repr 32 isize)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 isize)) from rfl,
          show semCast (.Vint (Wrd.repr 32 (isize / 255))) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 (isize / 255))) from rfl]
      simp only [add_repr]
    have hadd2 : semBinaryOperation ge.genvCenv .Oadd
        (.Vint (Wrd.repr 32 (isize + isize / 255))) T15 (.Vint (Wrd.repr 32 16)) T15 m =
        some (.Vint (Wrd.repr 32 (isize + isize / 255 + 16))) := by
      unfold semBinaryOperation semAdd
      rw [show classifyAdd T15 T15 = .default from rfl]
      unfold semBinarith
      rw [show classifyBinarith T15 T15 = .i .Signed from rfl]
      dsimp only [binarithType]
      rw [show semCast (.Vint (Wrd.repr 32 (isize + isize / 255))) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 (isize + isize / 255))) from rfl,
          show semCast (.Vint (Wrd.repr 32 16)) T15 (.Tint .I32 .Signed noattr) m = some (.Vint (Wrd.repr 32 16)) from rfl]
      simp only [add_repr]
    have hev_res : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oadd (.Ebinop .Oadd (.Evalof (.Evar 1317873426 T15) T15)
          (.Ebinop .Odiv (.Evalof (.Evar 1317873426 T15) T15) (.Eval (.Vint (Wrd.repr 32 255)) T15) T15) T15)
          (.Eval (.Vint (Wrd.repr 32 16)) T15) T15)
        (.Vint (Wrd.repr 32 (isize + isize / 255 + 16))) :=
      ev_binop (ev_binop hev_isize (ev_binop hev_isize (.esr_val _ _) hdiv) hadd1) (.esr_val _ _) hadd2
    refine wp_paren_at (C := id) rfl hev_res rfl ?_
    step_ret
    unfold compressBoundSpecVal; rw [ite_eq_right hoob]
    exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_compressBound_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_compressBound
      (compressBoundSpec.full ge fdC_LZ4_compressBound) :=
  (LZ4_compressBound_body S hS).ok

/-! ## 3. `LZ4_sizeofState` -/

def sizeofStateSpec : WP.Spec where
  X := Unit
  Pre := fun _ args _ => args = []
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 16416) ∧ Pure m m'

theorem LZ4_sizeofState_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_sizeofState sizeofStateSpec := by
  rintro m₀ args ⟨⟩ rfl hflat n
  cstep_entry LZ4_sizeofState
  refine wp_det det_return_some ?_
  have hsz : sizeof ge.genvCenv T28 = 16416 := by with_unfolding_all rfl
  have hev : Cstrategy.EvalSimpleRvalue ge e m (.Esizeof T28 T11) (.Vlong (Wrd.repr 64 16416)) := by
    have h := Cstrategy.EvalSimpleRvalue.esr_sizeof (ge := ge) (e := e) (m := m) T28 T11
    rw [hsz] at h; exact h
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev) ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_sizeofState_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_sizeofState
      (sizeofStateSpec.full ge fdC_LZ4_sizeofState) :=
  (LZ4_sizeofState_body S hS).ok

/-! ## 4. `LZ4_clampAcceleration` -/

def clampAccelerationVal (a : Int) : Int :=
  if a < 1 then 1 else if 65537 < a then 65537 else a

def clampAccelerationSpec : WP.Spec where
  X := Int
  Pre := fun _ args a => args = [.Vint (Wrd.repr 32 a)] ∧ -2 ^ 31 ≤ a ∧ a < 2 ^ 31
  Post := fun a _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 (clampAccelerationVal a)) ∧ Pure m m'

theorem LZ4_clampAcceleration_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_clampAcceleration clampAccelerationSpec := by
  rintro m₀ args (a : Int) ⟨rfl, hlo, hhi⟩ hflat n
  cstep_entry LZ4_clampAcceleration
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_a : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 6447469521560262984458 T15) T15)
      (.Vint (Wrd.repr 32 a)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hev_lt : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Olt (.Evalof (.Evar 6447469521560262984458 T15) T15) (.Eval (.Vint (Wrd.repr 32 1)) T15) T15)
      (Val.ofBool (decide (a < 1))) :=
    ev_binop hev_a (.esr_val _ _) (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩)
      (b := 1) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt) ?_
  by_cases h1 : a < 1
  · rw [decide_eq_true h1]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    step_ret
    unfold clampAccelerationVal; rw [ite_eq_left h1]
    exact ⟨rfl, rfl, by step_frame⟩
  · rw [decide_eq_false h1]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_seq (wp_det det_if ?_)))
    have hev_gt : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Ogt (.Evalof (.Evar 6447469521560262984458 T15) T15) (.Eval (.Vint (Wrd.repr 32 65537)) T15) T15)
        (Val.ofBool (decide (a > 65537))) :=
      ev_binop hev_a (.esr_val _ _) (sem_i32_cmp ge.genvCenv .Ogt .Cgt (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (b := 65537) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt) ?_
    by_cases h2 : 65537 < a
    · have h2' : a > 65537 := h2
      rw [decide_eq_true h2']
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
      step_ret
      unfold clampAccelerationVal; rw [ite_eq_right h1, ite_eq_left h2]
      exact ⟨rfl, rfl, by step_frame⟩
    · have h2' : ¬ (a > 65537) := h2
      rw [decide_eq_false h2']
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_a) ?_
      step_ret
      unfold clampAccelerationVal; rw [ite_eq_right h1, ite_eq_right h2]
      exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_clampAcceleration_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_clampAcceleration
      (clampAccelerationSpec.full ge fdC_LZ4_clampAcceleration) :=
  (LZ4_clampAcceleration_body S hS).ok

/-! ## 5. `LZ4_largeInputTableType`, `LZ4_outputMayWrap`, `LZ4_dictInputMayWrap` (64-bit) -/

private theorem ev_sizeof_ptr_eq4 {e : CEnv} {m : Mem} :
    Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Esizeof T10 T11) (.Eval (.Vint (Wrd.repr 32 4)) T15) T15)
      (Val.ofBool false) := by
  have hsz : sizeof ge.genvCenv T10 = 8 := rfl
  have hev_sz : Cstrategy.EvalSimpleRvalue ge e m (.Esizeof T10 T11) (.Vlong (Wrd.repr 64 8)) := by
    have h := Cstrategy.EvalSimpleRvalue.esr_sizeof (ge := ge) (e := e) (m := m) T10 T11
    rw [hsz] at h; exact h
  exact ev_binop hev_sz (.esr_val _ _) rfl

/-- `LZ4_largeInputTableType(src)` on 64-bit always returns `byU32` (`2`) without dereferencing
    or casting `src`. -/
def largeInputTableTypeSpec : WP.Spec where
  X := Val
  Pre := fun _ args srcVal =>
    args = [srcVal] ∧ ((∃ b o, srcVal = .Vptr b o) ∨ srcVal = .Vlong (Wrd.repr 64 0))
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 2) ∧ Pure m m'

theorem LZ4_largeInputTableType_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_largeInputTableType largeInputTableTypeSpec := by
  rintro m₀ args srcVal ⟨rfl, hsrc⟩ hflat n
  cstep_entry LZ4_largeInputTableType
  have hld_src : Val.loadResult .Mptr srcVal = srcVal := by
    rcases hsrc with ⟨b, o, rfl⟩ | rfl <;> rfl
  have hcast_void : semCast srcVal T17 T9 m = some srcVal := by
    rcases hsrc with ⟨b, o, rfl⟩ | rfl <;> rfl
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_src : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 313052 T17) T17) srcVal :=
    ev_loc hL (by decide) rfl rfl rfl rfl (by change some (some (Val.loadResult .Mptr srcVal)) = _; rw [hld_src])
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_src hcast_void) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
  refine wp_seqand_at (C := fun x => .Econdition x (.Eval (.Vint (Wrd.repr 32 1)) T15)
    (.Eval (.Vint (Wrd.repr 32 2)) T15) T15) (b := false) rfl ev_sizeof_ptr_eq4 rfl ?_
  refine wp_condition_at (C := id) (b := false) rfl (.esr_val _ _) rfl ?_
  refine wp_paren_at (C := id) rfl (.esr_val _ _) rfl ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_largeInputTableType_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_largeInputTableType
      (largeInputTableTypeSpec.full ge fdC_LZ4_largeInputTableType) :=
  (LZ4_largeInputTableType_body S hS).ok

/-- `LZ4_outputMayWrap(dst, srcSize)` on 64-bit always returns `0` without casting `dst`. -/
def outputMayWrapSpec : WP.Spec where
  X := Val × Int
  Pre := fun _ args x =>
    args = [x.1, .Vint (Wrd.repr 32 x.2)] ∧
    ((∃ b o, x.1 = .Vptr b o) ∨ x.1 = .Vlong (Wrd.repr 64 0)) ∧
    -2 ^ 31 ≤ x.2 ∧ x.2 < 2 ^ 31
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 0) ∧ Pure m m'

theorem LZ4_outputMayWrap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_outputMayWrap outputMayWrapSpec := by
  rintro m₀ args ⟨dstVal, srcSize⟩ ⟨rfl, hdst, _, _⟩ hflat n
  cstep_entry LZ4_outputMayWrap
  have hld_dst : Val.loadResult .Mptr dstVal = dstVal := by
    rcases hdst with ⟨b, o, rfl⟩ | rfl <;> rfl
  have hcast_dst : semCast dstVal T17 T9 m = some dstVal := by
    rcases hdst with ⟨b, o, rfl⟩ | rfl <;> rfl
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_dst : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 382733 T17) T17) dstVal :=
    ev_loc hL (by decide) rfl rfl rfl rfl (by change some (some (Val.loadResult .Mptr dstVal)) = _; rw [hld_dst])
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_dst hcast_dst) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
  have hev_sz : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 5398016345820 T15) T15)
      (.Vint (Wrd.repr 32 srcSize)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_cast hev_sz (show semCast (.Vint (Wrd.repr 32 srcSize)) T15 T9 m =
      some (.Vint (Wrd.repr 32 srcSize)) from rfl)) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
  refine wp_seqand_at (C := id) (b := false) rfl ev_sizeof_ptr_eq4 rfl ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_outputMayWrap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_outputMayWrap
      (outputMayWrapSpec.full ge fdC_LZ4_outputMayWrap) :=
  (LZ4_outputMayWrap_body S hS).ok

/-- `LZ4_dictInputMayWrap(src, srcSize)` on 64-bit always returns `0` without casting `src`. -/
def dictInputMayWrapSpec : WP.Spec where
  X := Val × Int
  Pre := fun _ args x =>
    args = [x.1, .Vint (Wrd.repr 32 x.2)] ∧
    ((∃ b o, x.1 = .Vptr b o) ∨ x.1 = .Vlong (Wrd.repr 64 0)) ∧
    -2 ^ 31 ≤ x.2 ∧ x.2 < 2 ^ 31
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 0) ∧ Pure m m'

theorem LZ4_dictInputMayWrap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_dictInputMayWrap dictInputMayWrapSpec := by
  rintro m₀ args ⟨srcVal, srcSize⟩ ⟨rfl, hsrc, _, _⟩ hflat n
  cstep_entry LZ4_dictInputMayWrap
  have hld_src : Val.loadResult .Mptr srcVal = srcVal := by
    rcases hsrc with ⟨b, o, rfl⟩ | rfl <;> rfl
  have hcast_src : semCast srcVal T17 T9 m = some srcVal := by
    rcases hsrc with ⟨b, o, rfl⟩ | rfl <;> rfl
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_src : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 313052 T17) T17) srcVal :=
    ev_loc hL (by decide) rfl rfl rfl rfl (by change some (some (Val.loadResult .Mptr srcVal)) = _; rw [hld_src])
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_src hcast_src) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
  have hev_sz : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 5398016345820 T15) T15)
      (.Vint (Wrd.repr 32 srcSize)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_cast hev_sz (show semCast (.Vint (Wrd.repr 32 srcSize)) T15 T9 m =
      some (.Vint (Wrd.repr 32 srcSize)) from rfl)) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
  refine wp_seqand_at (C := id) (b := false) rfl ev_sizeof_ptr_eq4 rfl ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_dictInputMayWrap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_dictInputMayWrap
      (dictInputMayWrapSpec.full ge fdC_LZ4_dictInputMayWrap) :=
  (LZ4_dictInputMayWrap_body S hS).ok

/-! ## 6. `LZ4_hash4` and `LZ4_hash5` (exact formulas + strict hash-table index bounds) -/

/-- Hash table bit-width for `tableType`: `13` (`8192` slots) for `byU16` (`3`),
    `12` (`4096` slots) otherwise (`byU32`, etc.). -/
def hashLogOf (tableType : Int) : Nat :=
  if tableType = 3 then 13 else 12

/-- Exact specification of `LZ4_hash4(sequence, tableType)`. -/
def hash4Val (seq : Wrd 32) (tableType : Int) : Wrd 32 :=
  Wrd.shru (Wrd.mul seq (Wrd.repr 32 2654435761)) (Wrd.repr 32 (32 - hashLogOf tableType))

/-- `LZ4_hash4` always produces a strictly in-bounds hash-table index:
    `< 8192` for `byU16` (`3`), `< 4096` otherwise. -/
theorem hash4Val_lt (seq : Wrd 32) (tableType : Int) :
    Wrd.unsigned (hash4Val seq tableType) < (2 : Int) ^ (hashLogOf tableType) := by
  unfold hash4Val hashLogOf
  let prod := Wrd.mul seq (Wrd.repr 32 2654435761)
  have hlt : prod.toNat < 2 ^ 32 := prod.isLt
  by_cases h3 : tableType = 3
  · rw [ite_eq_left h3]
    show (((Wrd.shru prod (Wrd.repr 32 19)).toNat : Nat) : Int) < 2 ^ 13
    have hsh : (Wrd.shru prod (Wrd.repr 32 19)).toNat = prod.toNat / 2 ^ 19 := by
      simp [Wrd.shru, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (Wrd.repr 32 19).toNat = 19 by decide]
    rw [hsh]; omega
  · rw [ite_eq_right h3]
    show (((Wrd.shru prod (Wrd.repr 32 20)).toNat : Nat) : Int) < 2 ^ 12
    have hsh : (Wrd.shru prod (Wrd.repr 32 20)).toNat = prod.toNat / 2 ^ 20 := by
      simp [Wrd.shru, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (Wrd.repr 32 20).toNat = 20 by decide]
    rw [hsh]; omega

def hash4Spec : WP.Spec where
  X := Wrd 32 × Int
  Pre := fun _ args x =>
    args = [.Vint x.1, .Vint (Wrd.repr 32 x.2)] ∧ -2 ^ 31 ≤ x.2 ∧ x.2 < 2 ^ 31
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vint (hash4Val x.1 x.2) ∧
    Wrd.unsigned (hash4Val x.1 x.2) < (2 : Int) ^ (hashLogOf x.2) ∧
    Pure m m'

theorem LZ4_hash4_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_hash4 hash4Spec := by
  rintro m₀ args ⟨seq, tt⟩ ⟨rfl, hlo, hhi⟩ hflat n
  cstep_entry LZ4_hash4
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_tt : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
      (.Vint (Wrd.repr 32 tt)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hev_eq3 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 22067395104649885 T15) T15) (.Eval (.Vint (Wrd.repr 32 3)) T15) T15)
      (Val.ofBool (decide (tt = 3))) :=
    ev_binop hev_tt (.esr_val _ _) (sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (b := 3) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m)
  by_cases h3 : tt = 3
  · rw [decide_eq_true h3] at hev_eq3
    refine wp_condition_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) (b := true) rfl hev_eq3 rfl ?_
    refine wp_paren_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) rfl
      (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_seq : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 343897200501660 T0) T0) (.Vint seq) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_hl : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 5524121043601 T0) T0)
        (.Vint (Wrd.repr 32 13)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oshr
          (.Ebinop .Omul (.Evalof (.Evar 343897200501660 T0) T0)
            (.Eval (.Vint (Wrd.repr 32 2654435761)) T0) T0)
          (.Ebinop .Osub
            (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 4)) T15) (.Eval (.Vint (Wrd.repr 32 8)) T15) T15)
            (.Evalof (.Evar 5524121043601 T0) T0) T0) T0)
        (.Vint (Wrd.shru (Wrd.mul seq (Wrd.repr 32 2654435761)) (Wrd.repr 32 19))) :=
      ev_binop (ev_binop hev_seq (.esr_val _ _) rfl)
        (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) hev_hl rfl) rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL1 rfl rfl fun m' hu' hu'' => ?_
    have hret_eq : Wrd.shru (Wrd.mul seq (Wrd.repr 32 2654435761)) (Wrd.repr 32 19) = hash4Val seq tt := by
      unfold hash4Val hashLogOf; rw [ite_eq_left h3]; rfl
    rw [hret_eq]
    exact ⟨rfl, rfl, hash4Val_lt seq tt,
      (ret_modif hL1 hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩
  · rw [decide_eq_false h3] at hev_eq3
    refine wp_condition_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) (b := false) rfl hev_eq3 rfl ?_
    refine wp_paren_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) rfl
      (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_seq : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 343897200501660 T0) T0) (.Vint seq) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_hl : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 5524121043601 T0) T0)
        (.Vint (Wrd.repr 32 12)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oshr
          (.Ebinop .Omul (.Evalof (.Evar 343897200501660 T0) T0)
            (.Eval (.Vint (Wrd.repr 32 2654435761)) T0) T0)
          (.Ebinop .Osub
            (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 4)) T15) (.Eval (.Vint (Wrd.repr 32 8)) T15) T15)
            (.Evalof (.Evar 5524121043601 T0) T0) T0) T0)
        (.Vint (Wrd.shru (Wrd.mul seq (Wrd.repr 32 2654435761)) (Wrd.repr 32 20))) :=
      ev_binop (ev_binop hev_seq (.esr_val _ _) rfl)
        (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) hev_hl rfl) rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL1 rfl rfl fun m' hu' hu'' => ?_
    have hret_eq : Wrd.shru (Wrd.mul seq (Wrd.repr 32 2654435761)) (Wrd.repr 32 20) = hash4Val seq tt := by
      unfold hash4Val hashLogOf; rw [ite_eq_right h3]; rfl
    rw [hret_eq]
    exact ⟨rfl, rfl, hash4Val_lt seq tt,
      (ret_modif hL1 hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩

theorem LZ4_hash4_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_hash4
      (hash4Spec.full ge fdC_LZ4_hash4) :=
  (LZ4_hash4_body S hS).ok

/-- Exact specification of `LZ4_hash5(sequence, tableType)` on little-endian 64-bit. -/
def hash5Val (seq : Wrd 64) (tableType : Int) : Wrd 32 :=
  let prod := Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379)
  let shifted := Wrd.shru prod (Wrd.repr 64 (64 - hashLogOf tableType))
  Wrd.repr 32 (shifted.toNat : Int)

/-- `LZ4_hash5` always produces a strictly in-bounds hash-table index:
    `< 8192` for `byU16` (`3`), `< 4096` otherwise. -/
theorem hash5Val_lt (seq : Wrd 64) (tableType : Int) :
    Wrd.unsigned (hash5Val seq tableType) < (2 : Int) ^ (hashLogOf tableType) := by
  unfold hash5Val hashLogOf
  let prod := Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379)
  have hlt : prod.toNat < 2 ^ 64 := prod.isLt
  by_cases h3 : tableType = 3
  · rw [ite_eq_left h3]
    have hsh : (Wrd.shru prod (Wrd.repr 64 51)).toNat = prod.toNat / 2 ^ 51 := by
      simp [Wrd.shru, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (Wrd.repr 64 51).toNat = 51 by decide]
    show Wrd.unsigned (Wrd.repr 32 (((Wrd.shru prod (Wrd.repr 64 51)).toNat : Nat) : Int)) < 2 ^ 13
    rw [hsh, LibMem.unsigned_repr (by omega) (by omega)]; omega
  · rw [ite_eq_right h3]
    have hsh : (Wrd.shru prod (Wrd.repr 64 52)).toNat = prod.toNat / 2 ^ 52 := by
      simp [Wrd.shru, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (Wrd.repr 64 52).toNat = 52 by decide]
    show Wrd.unsigned (Wrd.repr 32 (((Wrd.shru prod (Wrd.repr 64 52)).toNat : Nat) : Int)) < 2 ^ 12
    rw [hsh, LibMem.unsigned_repr (by omega) (by omega)]; omega

def hash5Spec : WP.Spec where
  X := Wrd 64 × Int
  Pre := fun _ args x =>
    args = [.Vlong x.1, .Vint (Wrd.repr 32 x.2)] ∧ -2 ^ 31 ≤ x.2 ∧ x.2 < 2 ^ 31
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vint (hash5Val x.1 x.2) ∧
    Wrd.unsigned (hash5Val x.1 x.2) < (2 : Int) ^ (hashLogOf x.2) ∧
    Pure m m'

theorem LZ4_hash5_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_hash5 hash5Spec := by
  rintro m₀ args ⟨seq, tt⟩ ⟨rfl, hlo, hhi⟩ hflat n
  cstep_entry LZ4_hash5
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_tt : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
      (.Vint (Wrd.repr 32 tt)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hev_eq3 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 22067395104649885 T15) T15) (.Eval (.Vint (Wrd.repr 32 3)) T15) T15)
      (Val.ofBool (decide (tt = 3))) :=
    ev_binop hev_tt (.esr_val _ _) (sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (b := 3) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m)
  by_cases h3 : tt = 3
  · rw [decide_eq_true h3] at hev_eq3
    refine wp_condition_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) (b := true) rfl hev_eq3 rfl ?_
    refine wp_paren_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) rfl
      (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    clear hL hK hst1
    have hL := hL1; have hK := hK1; clear hL1 hK1
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_if ?_))
    csp_call (LZ4_isLittleEndian_ok S hS)
    refine ⟨(), rfl, ?_⟩
    step_after ⟨rfl, rfl, hpure⟩
    step_link hpure
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m2 hL2 hst2 => ?_
    have hK2 := pk_link hK (link_store_block hst2)
    loc_norm at hL2
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_seq : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 343897200501660 T11) T11) (.Vlong seq) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hev_hl : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 5524121043601 T0) T0)
        (.Vint (Wrd.repr 32 13)) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hev_p5 : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 106329293072392333017 T11) T11)
        (.Vlong (Wrd.repr 64 889523592379)) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hshr51 := sem_u64_shr_const ge.genvCenv
      (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379)) 51 T0
      (by decide) (by decide) (Or.inl rfl) m2
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ecast (.Ebinop .Oshr
          (.Ebinop .Omul
            (.Ebinop .Oshl (.Evalof (.Evar 343897200501660 T11) T11) (.Eval (.Vint (Wrd.repr 32 24)) T15) T11)
            (.Evalof (.Evar 106329293072392333017 T11) T11) T11)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 64)) T15) (.Evalof (.Evar 5524121043601 T0) T0) T0) T11) T0)
        (.Vint (Wrd.repr 32 ((Wrd.shru (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379))
          (Wrd.repr 64 51)).toNat : Int))) :=
      ev_cast
        (ev_binop
          (ev_binop (ev_binop hev_seq (.esr_val _ _) (sem_u64_shl24 _ _ _)) hev_p5 (sem_u64_mul _ _ _ _))
          (ev_binop (.esr_val _ _) hev_hl rfl) hshr51)
        (sem_u64_cast_u32 _ _)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL2 rfl rfl fun m' hu' hu'' => ?_
    have hret_eq : Wrd.repr 32 ((Wrd.shru (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379))
        (Wrd.repr 64 51)).toNat : Int) = hash5Val seq tt := by
      unfold hash5Val hashLogOf; rw [ite_eq_left h3]; rfl
    rw [hret_eq]
    exact ⟨rfl, rfl, hash5Val_lt seq tt,
      (ret_modif hL2 hK2 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩
  · rw [decide_eq_false h3] at hev_eq3
    refine wp_condition_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) (b := false) rfl hev_eq3 rfl ?_
    refine wp_paren_at (C := fun x => .Eassign (.Evar 5524121043601 T0) x T0) rfl
      (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    clear hL hK hst1
    have hL := hL1; have hK := hK1; clear hL1 hK1
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_if ?_))
    csp_call (LZ4_isLittleEndian_ok S hS)
    refine ⟨(), rfl, ?_⟩
    step_after ⟨rfl, rfl, hpure⟩
    step_link hpure
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl
      fun m2 hL2 hst2 => ?_
    have hK2 := pk_link hK (link_store_block hst2)
    loc_norm at hL2
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_seq : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 343897200501660 T11) T11) (.Vlong seq) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hev_hl : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 5524121043601 T0) T0)
        (.Vint (Wrd.repr 32 12)) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hev_p5 : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 106329293072392333017 T11) T11)
        (.Vlong (Wrd.repr 64 889523592379)) :=
      ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
    have hshr52 := sem_u64_shr_const ge.genvCenv
      (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379)) 52 T0
      (by decide) (by decide) (Or.inl rfl) m2
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ecast (.Ebinop .Oshr
          (.Ebinop .Omul
            (.Ebinop .Oshl (.Evalof (.Evar 343897200501660 T11) T11) (.Eval (.Vint (Wrd.repr 32 24)) T15) T11)
            (.Evalof (.Evar 106329293072392333017 T11) T11) T11)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 64)) T15) (.Evalof (.Evar 5524121043601 T0) T0) T0) T11) T0)
        (.Vint (Wrd.repr 32 ((Wrd.shru (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379))
          (Wrd.repr 64 52)).toNat : Int))) :=
      ev_cast
        (ev_binop
          (ev_binop (ev_binop hev_seq (.esr_val _ _) (sem_u64_shl24 _ _ _)) hev_p5 (sem_u64_mul _ _ _ _))
          (ev_binop (.esr_val _ _) hev_hl rfl) hshr52)
        (sem_u64_cast_u32 _ _)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL2 rfl rfl fun m' hu' hu'' => ?_
    have hret_eq : Wrd.repr 32 ((Wrd.shru (Wrd.mul (Wrd.shl seq (Wrd.repr 64 24)) (Wrd.repr 64 889523592379))
        (Wrd.repr 64 52)).toNat : Int) = hash5Val seq tt := by
      unfold hash5Val hashLogOf; rw [ite_eq_right h3]; rfl
    rw [hret_eq]
    exact ⟨rfl, rfl, hash5Val_lt seq tt,
      (ret_modif hL2 hK2 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩

theorem LZ4_hash5_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_hash5
      (hash5Spec.full ge fdC_LZ4_hash5) :=
  (LZ4_hash5_body S hS).ok

/-! ## 7. `LZ4_NbCommonBytes` (bit-exact proof of the C90 multiply-shift formula) -/

/-- The `k`-th little-endian byte (`0 ≤ k < 8`) of a 64-bit word `val`. -/
def byteAt64 (val : Wrd 64) (k : Nat) : Nat :=
  (val.toNat / 2 ^ (8 * k)) % 256

/-- Index (`0..7`) of the least-significant nonzero byte of a 64-bit word (`8` if `val == 0`). -/
def firstNonzeroByte64 (val : Wrd 64) : Nat :=
  if byteAt64 val 0 = 0 then
    if byteAt64 val 1 = 0 then
      if byteAt64 val 2 = 0 then
        if byteAt64 val 3 = 0 then
          if byteAt64 val 4 = 0 then
            if byteAt64 val 5 = 0 then
              if byteAt64 val 6 = 0 then
                if byteAt64 val 7 = 0 then 8 else 7
              else 6
            else 5
          else 4
        else 3
      else 2
    else 1
  else 0

/-- C90 formula used by `LZ4_NbCommonBytes` on 64-bit little-endian:
    `(((val ^ (val - 1)) & (m - 1)) * m) >> 56`, where `m = 0x0101010101010101`. -/
def nbCommonBytesExpr (val : Wrd 64) : Wrd 32 :=
  Wrd.repr 32 ((Wrd.shru
    (Wrd.mul
      (Wrd.and (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))
        (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1)))
      (Wrd.repr 64 72340172838076673))
    (Wrd.repr 64 56)).toNat : Int)

private theorem testBit_mul256_add {n b i : Nat} (hb : b < 256) :
    (256 * n + b).testBit i = if i < 8 then b.testBit i else n.testBit (i - 8) := by
  by_cases hi : i < 8
  · rw [ite_eq_left hi]
    have hdvd : 2 ^ i ∣ 256 := by
      have : 256 = 2 ^ 8 := rfl
      rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
    have hmul : 256 * n = 2 ^ i * ((256 / 2 ^ i) * n) := by
      have h1 := Nat.mul_div_cancel' hdvd
      rw [← Nat.mul_assoc, h1]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have heven : 2 ∣ 256 / 2 ^ i := by
      have : 256 = 2 ^ 8 := rfl
      rw [this, Nat.pow_div (by omega) (by omega)]
      exact ⟨2 ^ (7 - i), by rw [← Nat.pow_succ']; congr 1; omega⟩
    have h1and : ∀ x : Nat, 1 &&& x = x % 2 := fun x => by rw [Nat.and_comm, Nat.and_one_is_mod]
    rw [hmul, Nat.mul_add_div hpos, h1and, h1and]
    obtain ⟨q, hq⟩ := heven
    rw [hq, Nat.mul_assoc, Nat.mul_add_mod]
  · rw [ite_eq_right hi]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show 256 = 2 ^ 8 by rfl, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (256 * n + b) / 256 = n := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; omega
    rw [hdiv]

private theorem nbConst_bit_nat (i : Nat) :
    (72340172838076672 : Nat).testBit i =
      decide (i = 8 ∨ i = 16 ∨ i = 24 ∨ i = 32 ∨ i = 40 ∨ i = 48 ∨ i = 56) := by
  have hbyte1 : ∀ k, k < 8 → (1 : Nat).testBit k = decide (k = 0) := by
    intro k hk; match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => omega
  have hstep : ∀ (x c i : Nat), c < 256 → (256 * x + c).testBit i =
      if i < 8 then c.testBit i else x.testBit (i - 8) := fun _ _ _ h => testBit_mul256_add h
  rw [show (72340172838076672 : Nat) = 256 * 282578800148737 + 0 by rfl, hstep _ _ _ (by omega)]
  by_cases h0 : i < 8
  · rw [ite_eq_left h0, Nat.zero_testBit]; symm; exact decide_eq_false (by omega)
  · rw [ite_eq_right h0]
    rw [show (282578800148737 : Nat) = 256 * 1103823438081 + 1 by rfl, hstep _ _ _ (by omega)]
    by_cases h1 : i - 8 < 8
    · rw [ite_eq_left h1, hbyte1 _ h1]; simp only [decide_eq_decide]; omega
    · rw [ite_eq_right h1]
      rw [show (1103823438081 : Nat) = 256 * 4311810305 + 1 by rfl, hstep _ _ _ (by omega)]
      by_cases h2 : i - 8 - 8 < 8
      · rw [ite_eq_left h2, hbyte1 _ h2]; simp only [decide_eq_decide]; omega
      · rw [ite_eq_right h2]
        rw [show (4311810305 : Nat) = 256 * 16843009 + 1 by rfl, hstep _ _ _ (by omega)]
        by_cases h3 : i - 8 - 8 - 8 < 8
        · rw [ite_eq_left h3, hbyte1 _ h3]; simp only [decide_eq_decide]; omega
        · rw [ite_eq_right h3]
          rw [show (16843009 : Nat) = 256 * 65793 + 1 by rfl, hstep _ _ _ (by omega)]
          by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · rw [ite_eq_left h4, hbyte1 _ h4]; simp only [decide_eq_decide]; omega
          · rw [ite_eq_right h4]
            rw [show (65793 : Nat) = 256 * 257 + 1 by rfl, hstep _ _ _ (by omega)]
            by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · rw [ite_eq_left h5, hbyte1 _ h5]; simp only [decide_eq_decide]; omega
            · rw [ite_eq_right h5]
              rw [show (257 : Nat) = 256 * 1 + 1 by rfl, hstep _ _ _ (by omega)]
              by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · rw [ite_eq_left h6, hbyte1 _ h6]; simp only [decide_eq_decide]; omega
              · rw [ite_eq_right h6]
                by_cases h7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · rw [hbyte1 _ h7]; simp only [decide_eq_decide]; omega
                · have hge1 : (1 : Nat).testBit (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                      (Nat.pow_le_pow_right (by omega) (by omega)))
                  rw [hge1]; symm; exact decide_eq_false (by omega)

private theorem nbFin_eval (r : Nat) (hr : r < 8) :
    ((72340172838076672 % 2 ^ (8 * (r + 1))) * 72340172838076673 % 2 ^ 64) / 2 ^ 56 = r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => omega

/-- Helper: for any nonzero `n < 2^64` whose lowest `r` bytes are `0` and byte `r` is nonzero
    (`r < 8`), `(n ^^^ (n - 1)) &&& 0x0101010101010100` equals `∑_{j=1..r} 2^(8*j)`, and
    multiplying by `0x0101010101010101` mod `2^64` then shifting right by `56` yields `r`. -/
private theorem nbCommonBytes_nat_exact (n : Nat) (_hn_lt : n < 2 ^ 64)
    (r : Nat) (hr : r < 8)
    (hlow : n % 2 ^ (8 * r) = 0)
    (hnz : (n / 2 ^ (8 * r)) % 256 ≠ 0) :
    (((n ^^^ (n - 1)) &&& 72340172838076672) * 72340172838076673 % 2 ^ 64) / 2 ^ 56 = r := by
  have hn_pos : 0 < n := by
    cases Nat.eq_zero_or_pos n with
    | inl h0 => subst h0; simp at hnz
    | inr hpos => exact hpos
  have hbit_xor : ∀ j : Nat, 1 ≤ j → j ≤ 7 →
      (n ^^^ (n - 1)).testBit (8 * j) = decide (j ≤ r) := by
    intro j hj1 hj7
    rw [Nat.testBit_xor]
    by_cases hle : j ≤ r
    · have hdvd : n % 2 ^ (8 * j) = 0 := by
        have hpow : 2 ^ (8 * j) ∣ 2 ^ (8 * r) := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpow (Nat.dvd_of_mod_eq_zero hlow))
      have hq_pos : 0 < n / 2 ^ (8 * j) := by
        have h1 : n = 2 ^ (8 * j) * (n / 2 ^ (8 * j)) := by
          have := Nat.div_add_mod n (2 ^ (8 * j)); omega
        cases Nat.eq_zero_or_pos (n / 2 ^ (8 * j)) with
        | inl hq0 => rw [hq0] at h1; omega
        | inr hp => exact hp
      have hsub_div : (n - 1) / 2 ^ (8 * j) = n / 2 ^ (8 * j) - 1 := by
        have h1 : n = 2 ^ (8 * j) * (n / 2 ^ (8 * j)) := by
          have := Nat.div_add_mod n (2 ^ (8 * j)); omega
        have h2 : 0 < 2 ^ (8 * j) := Nat.pow_pos (by omega)
        have h3 : n - 1 = 2 ^ (8 * j) * (n / 2 ^ (8 * j) - 1) + (2 ^ (8 * j) - 1) := by
          have hmul : 2 ^ (8 * j) * (n / 2 ^ (8 * j)) =
              2 ^ (8 * j) * (n / 2 ^ (8 * j) - 1) + 2 ^ (8 * j) := by
            have := Nat.mul_add_one (2 ^ (8 * j)) (n / 2 ^ (8 * j) - 1)
            rw [show n / 2 ^ (8 * j) - 1 + 1 = n / 2 ^ (8 * j) by omega] at this
            exact this
          omega
        rw [h3, Nat.mul_add_div h2]
        have hlt1 : 2 ^ (8 * j) - 1 < 2 ^ (8 * j) := by omega
        rw [Nat.div_eq_of_lt hlt1]; omega
      have h1and : ∀ x : Nat, 1 &&& x = x % 2 := fun x => by rw [Nat.and_comm, Nat.and_one_is_mod]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hsub_div, h1and, decide_eq_true hle]
      cases hpar : (n / 2 ^ (8 * j)) % 2 with
      | zero =>
        have hpar' : (n / 2 ^ (8 * j) - 1) % 2 = 1 := by omega
        rw [hpar']; decide
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        have hpar' : (n / 2 ^ (8 * j) - 1) % 2 = 0 := by omega
        rw [hpar']; decide
    · have hmod_nz : 0 < n % 2 ^ (8 * j) := by
        have hmul_pow : 2 ^ (8 * j) = 2 ^ (8 * r) * 2 ^ (8 * (j - r)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hmod_r : (n % 2 ^ (8 * j)) / 2 ^ (8 * r) % 256 = (n / 2 ^ (8 * r)) % 256 := by
          rw [hmul_pow, Nat.mod_mul_right_div_self]
          have h256 : 256 ∣ 2 ^ (8 * (j - r)) := by
            have : 256 = 2 ^ 8 := by decide
            rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
          exact Nat.mod_mod_of_dvd _ h256
        cases Nat.eq_zero_or_pos (n % 2 ^ (8 * j)) with
        | inl h0 => rw [h0] at hmod_r; simp at hmod_r; exact absurd hmod_r.symm hnz
        | inr hp => exact hp
      have hsub_div : (n - 1) / 2 ^ (8 * j) = n / 2 ^ (8 * j) := by
        have h2 : 0 < 2 ^ (8 * j) := Nat.pow_pos (by omega)
        have hlt : n % 2 ^ (8 * j) < 2 ^ (8 * j) := Nat.mod_lt n h2
        have h1 := Nat.div_add_mod n (2 ^ (8 * j))
        have h3 : n - 1 = 2 ^ (8 * j) * (n / 2 ^ (8 * j)) + (n % 2 ^ (8 * j) - 1) := by omega
        rw [h3, Nat.mul_add_div h2]
        have hlt1 : n % 2 ^ (8 * j) - 1 < 2 ^ (8 * j) := by omega
        rw [Nat.div_eq_of_lt hlt1]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hsub_div, bne_self_eq_false, decide_eq_false hle]
  have hand_eq : (n ^^^ (n - 1)) &&& 72340172838076672 =
      72340172838076672 % 2 ^ (8 * (r + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow, nbConst_bit_nat i]
    by_cases h8 : i = 8 ∨ i = 16 ∨ i = 24 ∨ i = 32 ∨ i = 40 ∨ i = 48 ∨ i = 56
    · rw [decide_eq_true h8, Bool.and_true, Bool.and_true]
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hbit_xor 1 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 2 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 3 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 4 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 5 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 6 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
      · rw [hbit_xor 7 (by omega) (by omega)]; simp only [decide_eq_decide]; omega
    · rw [decide_eq_false h8, Bool.and_false, Bool.and_false]
  rw [hand_eq]
  exact nbFin_eval r hr

/-- Helper: if `n % 2^(8*k) = 0` and `(n / 2^(8*k)) % 256 = 0`, then `n % 2^(8*(k+1)) = 0`. -/
private theorem mod_pow_next {n k : Nat} (h1 : n % 2 ^ (8 * k) = 0)
    (h2 : (n / 2 ^ (8 * k)) % 256 = 0) : n % 2 ^ (8 * (k + 1)) = 0 := by
  have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
  have ha : n = 2 ^ (8 * k) * (n / 2 ^ (8 * k)) := by
    have := Nat.div_add_mod n (2 ^ (8 * k)); omega
  have hb : n / 2 ^ (8 * k) = 256 * ((n / 2 ^ (8 * k)) / 256) := by
    have := Nat.div_add_mod (n / 2 ^ (8 * k)) 256; omega
  rw [hpow, ha, hb, ← Nat.mul_assoc]
  exact Nat.mul_mod_right _ _

private theorem wrd64_sub1_toNat (a : Wrd 64) (hpos : 0 < a.toNat) :
    (Wrd.sub a (Wrd.repr 64 1)).toNat = a.toNat - 1 := by
  have h1 : (Wrd.repr 64 1).toNat = 1 := by
    have := LibMem.unsigned_repr (w := 64) (z := 1) (by omega) (by omega); exact Int.ofNat.inj this
  have h2 := BitVec.toNat_sub a (Wrd.repr 64 1)
  rw [h1] at h2
  have hadd : (2 ^ 64 - 1) + a.toNat = (a.toNat - 1) + 2 ^ 64 := by
    have h1le : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
    omega
  have hlt : a.toNat - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at h2
  exact h2

private theorem wrd64_xor_toNat (a b : Wrd 64) : (Wrd.xor a b).toNat = a.toNat ^^^ b.toNat :=
  BitVec.toNat_xor a b

private theorem wrd64_and_toNat (a b : Wrd 64) : (Wrd.and a b).toNat = a.toNat &&& b.toNat :=
  BitVec.toNat_and a b

private theorem wrd64_mul_toNat (a b : Wrd 64) : (Wrd.mul a b).toNat = (a.toNat * b.toNat) % 2 ^ 64 :=
  BitVec.toNat_mul a b

private theorem wrd64_shru_toNat (a k : Wrd 64) (hk : k.toNat < 64) :
    (Wrd.shru a k).toNat = a.toNat / 2 ^ k.toNat := by
  unfold Wrd.shru
  dsimp only
  rw [ite_eq_right (by omega : ¬ (k.toNat ≥ 64)), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Bit-exact correctness of the C90 `LZ4_NbCommonBytes` formula for every nonzero 64-bit word. -/
theorem nbCommonBytesExpr_eq_firstNonzeroByte64 {val : Wrd 64} (hne : val ≠ (Wrd.zero : Wrd 64)) :
    let r := firstNonzeroByte64 val
    r < 8 ∧
    (∀ k, k < r → byteAt64 val k = 0) ∧
    byteAt64 val r ≠ 0 ∧
    nbCommonBytesExpr val = Wrd.repr 32 r := by
  have hn_lt : val.toNat < 2 ^ 64 := val.isLt
  have hn_pos : 0 < val.toNat := by
    cases Nat.eq_zero_or_pos val.toNat with
    | inl hv0 => exact absurd (BitVec.eq_of_toNat_eq (by simpa [Wrd.zero] using hv0)) hne
    | inr hp => exact hp
  have hspec : firstNonzeroByte64 val < 8 ∧
      (∀ k, k < firstNonzeroByte64 val → byteAt64 val k = 0) ∧
      byteAt64 val (firstNonzeroByte64 val) ≠ 0 ∧
      val.toNat % 2 ^ (8 * firstNonzeroByte64 val) = 0 := by
    by_cases b0 : byteAt64 val 0 = 0
    · have m1 : val.toNat % 2 ^ (8 * 1) = 0 := mod_pow_next (k := 0) (Nat.mod_one _) b0
      by_cases b1 : byteAt64 val 1 = 0
      · have m2 : val.toNat % 2 ^ (8 * 2) = 0 := mod_pow_next (k := 1) m1 b1
        by_cases b2 : byteAt64 val 2 = 0
        · have m3 : val.toNat % 2 ^ (8 * 3) = 0 := mod_pow_next (k := 2) m2 b2
          by_cases b3 : byteAt64 val 3 = 0
          · have m4 : val.toNat % 2 ^ (8 * 4) = 0 := mod_pow_next (k := 3) m3 b3
            by_cases b4 : byteAt64 val 4 = 0
            · have m5 : val.toNat % 2 ^ (8 * 5) = 0 := mod_pow_next (k := 4) m4 b4
              by_cases b5 : byteAt64 val 5 = 0
              · have m6 : val.toNat % 2 ^ (8 * 6) = 0 := mod_pow_next (k := 5) m5 b5
                by_cases b6 : byteAt64 val 6 = 0
                · have m7 : val.toNat % 2 ^ (8 * 7) = 0 := mod_pow_next (k := 6) m6 b6
                  have b7 : byteAt64 val 7 ≠ 0 := by
                    intro h7
                    have m8 : val.toNat % 2 ^ (8 * 8) = 0 := mod_pow_next (k := 7) m7 h7
                    rw [show 8 * 8 = 64 by rfl, Nat.mod_eq_of_lt hn_lt] at m8
                    omega
                  have hr : firstNonzeroByte64 val = 7 := by
                    unfold firstNonzeroByte64
                    rw [ite_eq_left b0, ite_eq_left b1, ite_eq_left b2, ite_eq_left b3,
                        ite_eq_left b4, ite_eq_left b5, ite_eq_left b6, ite_eq_right b7]
                  rw [hr]; exact ⟨by omega, fun k hk => by
                    match k with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | 3 => exact b3 | 4 => exact b4 | 5 => exact b5 | 6 => exact b6 | _ + 7 => omega, b7, m7⟩
                · have hr : firstNonzeroByte64 val = 6 := by
                    unfold firstNonzeroByte64
                    rw [ite_eq_left b0, ite_eq_left b1, ite_eq_left b2, ite_eq_left b3,
                        ite_eq_left b4, ite_eq_left b5, ite_eq_right b6]
                  rw [hr]; exact ⟨by omega, fun k hk => by
                    match k with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | 3 => exact b3 | 4 => exact b4 | 5 => exact b5 | _ + 6 => omega, b6, m6⟩
              · have hr : firstNonzeroByte64 val = 5 := by
                  unfold firstNonzeroByte64
                  rw [ite_eq_left b0, ite_eq_left b1, ite_eq_left b2, ite_eq_left b3,
                      ite_eq_left b4, ite_eq_right b5]
                rw [hr]; exact ⟨by omega, fun k hk => by
                  match k with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | 3 => exact b3 | 4 => exact b4 | _ + 5 => omega, b5, m5⟩
            · have hr : firstNonzeroByte64 val = 4 := by
                unfold firstNonzeroByte64
                rw [ite_eq_left b0, ite_eq_left b1, ite_eq_left b2, ite_eq_left b3, ite_eq_right b4]
              rw [hr]; exact ⟨by omega, fun k hk => by
                match k with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | 3 => exact b3 | _ + 4 => omega, b4, m4⟩
          · have hr : firstNonzeroByte64 val = 3 := by
              unfold firstNonzeroByte64
              rw [ite_eq_left b0, ite_eq_left b1, ite_eq_left b2, ite_eq_right b3]
            rw [hr]; exact ⟨by omega, fun k hk => by
              match k with | 0 => exact b0 | 1 => exact b1 | 2 => exact b2 | _ + 3 => omega, b3, m3⟩
        · have hr : firstNonzeroByte64 val = 2 := by
            unfold firstNonzeroByte64
            rw [ite_eq_left b0, ite_eq_left b1, ite_eq_right b2]
          rw [hr]; exact ⟨by omega, fun k hk => by
            match k with | 0 => exact b0 | 1 => exact b1 | _ + 2 => omega, b2, m2⟩
      · have hr : firstNonzeroByte64 val = 1 := by
          unfold firstNonzeroByte64
          rw [ite_eq_left b0, ite_eq_right b1]
        rw [hr]; exact ⟨by omega, fun k hk => by
          match k with | 0 => exact b0 | _ + 1 => omega, b1, m1⟩
    · have hr : firstNonzeroByte64 val = 0 := by
        unfold firstNonzeroByte64; rw [ite_eq_right b0]
      rw [hr]; exact ⟨by omega, fun k hk => by omega, b0, Nat.mod_one _⟩
  obtain ⟨hr_lt, hlow_bytes, hnz_r, hlow_mod⟩ := hspec
  refine ⟨hr_lt, hlow_bytes, hnz_r, ?_⟩
  have hnat := nbCommonBytes_nat_exact val.toNat hn_lt (firstNonzeroByte64 val) hr_lt hlow_mod hnz_r
  unfold nbCommonBytesExpr
  have hm_nat : (Wrd.repr 64 72340172838076673).toNat = 72340172838076673 := by
    have := LibMem.unsigned_repr (w := 64) (z := 72340172838076673) (by omega) (by omega); exact Int.ofNat.inj this
  have h56_nat : (Wrd.repr 64 56).toNat = 56 := by
    have := LibMem.unsigned_repr (w := 64) (z := 56) (by omega) (by omega); exact Int.ofNat.inj this
  have hsub1 : (Wrd.sub val (Wrd.repr 64 1)).toNat = val.toNat - 1 :=
    wrd64_sub1_toNat val hn_pos
  have hxor : (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1))).toNat = val.toNat ^^^ (val.toNat - 1) := by
    rw [wrd64_xor_toNat, hsub1]
  have hm1 : (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1)).toNat = 72340172838076672 := by
    have h := wrd64_sub1_toNat (Wrd.repr 64 72340172838076673) (by rw [hm_nat]; omega)
    rw [hm_nat] at h
    omega
  have hand : (Wrd.and (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))
      (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1))).toNat =
      (val.toNat ^^^ (val.toNat - 1)) &&& 72340172838076672 := by
    rw [wrd64_and_toNat, hxor, hm1]
  have hmul : (Wrd.mul
      (Wrd.and (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))
        (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1)))
      (Wrd.repr 64 72340172838076673)).toNat =
      ((val.toNat ^^^ (val.toNat - 1)) &&& 72340172838076672) * 72340172838076673 % 2 ^ 64 := by
    rw [wrd64_mul_toNat, hand, hm_nat]
  have hshr : (Wrd.shru
      (Wrd.mul
        (Wrd.and (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))
          (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1)))
        (Wrd.repr 64 72340172838076673))
      (Wrd.repr 64 56)).toNat = firstNonzeroByte64 val := by
    rw [wrd64_shru_toNat _ _ (by rw [h56_nat]; omega), hmul, h56_nat]
    exact hnat
  exact congrArg (fun k : Nat => Wrd.repr 32 (k : Int)) hshr

def nbCommonBytesSpec : WP.Spec where
  X := Wrd 64
  Pre := fun _ args val => args = [.Vlong val] ∧ val ≠ (Wrd.zero : Wrd 64)
  Post := fun val _ m t v m' =>
    t = E0 ∧
    v = .Vint (Wrd.repr 32 (firstNonzeroByte64 val)) ∧
    firstNonzeroByte64 val < 8 ∧
    (∀ k, k < firstNonzeroByte64 val → byteAt64 val k = 0) ∧
    byteAt64 val (firstNonzeroByte64 val) ≠ 0 ∧
    Pure m m'

theorem LZ4_NbCommonBytes_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_NbCommonBytes nbCommonBytesSpec := by
  rintro m₀ args val ⟨rfl, hne⟩ hflat n
  cstep_entry LZ4_NbCommonBytes
  -- Step 1: `(void)0; if (LZ4_isLittleEndian())`
  refine wp_det det_seq (wp_det det_do ?_)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_cast (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T15 T9 m = some (.Vint (Wrd.repr 32 0)) from rfl)) ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_if ?_))
  csp_call (LZ4_isLittleEndian_ok S hS)
  refine ⟨(), rfl, ?_⟩
  step_after ⟨rfl, rfl, hpure⟩
  step_link hpure
  -- Step 2: `if (sizeof(val) == 8) { const U64 m = ...; val ^= val - 1; return ...; }`
  refine wp_det (det_val_if (b := true) rfl) (wp_det det_if ?_)
  have hev_sz8 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Esizeof T11 T11) (.Eval (.Vint (Wrd.repr 32 8)) T15) T15)
      (Val.ofBool true) := by
    have hev_sz : Cstrategy.EvalSimpleRvalue ge e m (.Esizeof T11 T11) (.Vlong (Wrd.repr 64 8)) := by
      have h := Cstrategy.EvalSimpleRvalue.esr_sizeof (ge := ge) (e := e) (m := m) T11 T11
      rw [show sizeof ge.genvCenv T11 = 8 from rfl] at h; exact h
    exact ev_binop hev_sz (.esr_val _ _) rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_sz8) ?_
  refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
  refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl (.esr_val _ _) (semCast_T11_T11 _ _) rfl
    fun m1 hL1 hst1 => ?_
  have hK1 := pk_link hK (link_store_block hst1)
  loc_norm at hL1
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
  have hev_val1 : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 348831 T11) T11) (.Vlong val) :=
    ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
  refine wp_assignop_loc_at' (C := id) rfl hL1 (by decide) rfl rfl rfl rfl rfl
    (ev_binop hev_val1 (.esr_val _ _) (sem_u64_sub1 _ _ _)) (sem_u64_xor _ _ _ _) (semCast_T11_T11 _ _)
    fun m2 hL2 hst2 => ?_
  have hK2 := pk_link hK1 (link_store_block hst2)
  loc_norm at hL2
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
  have hev_val2 : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 348831 T11) T11)
      (.Vlong (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))) :=
    ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
  have hev_m2 : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 86 T11) T11)
      (.Vlong (Wrd.repr 64 72340172838076673)) :=
    ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
  have hshr56 := sem_u64_shr_const ge.genvCenv
    (Wrd.mul (Wrd.and (Wrd.xor val (Wrd.sub val (Wrd.repr 64 1)))
      (Wrd.sub (Wrd.repr 64 72340172838076673) (Wrd.repr 64 1))) (Wrd.repr 64 72340172838076673))
    56 T15 (by decide) (by decide) (Or.inr rfl) m2
  have hev_ret : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ecast (.Ebinop .Oshr
        (.Ecast (.Ebinop .Omul
          (.Ebinop .Oand (.Evalof (.Evar 348831 T11) T11)
            (.Ebinop .Osub (.Evalof (.Evar 86 T11) T11) (.Eval (.Vint (Wrd.repr 32 1)) T15) T11) T11)
          (.Evalof (.Evar 86 T11) T11) T11) T11)
        (.Eval (.Vint (Wrd.repr 32 56)) T15) T11) T0)
      (.Vint (nbCommonBytesExpr val)) :=
    ev_cast
      (ev_binop
        (ev_cast
          (ev_binop
            (ev_binop hev_val2 (ev_binop hev_m2 (.esr_val _ _) (sem_u64_sub1 _ _ _)) (sem_u64_and _ _ _ _))
            hev_m2 (sem_u64_mul _ _ _ _))
          (semCast_T11_T11 _ _))
        (.esr_val _ _) hshr56)
      (sem_u64_cast_u32 _ _)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
  refine wp_ret_loc' hL2 rfl (semCast_T0_T0 _ _) fun m' hu' hu'' => ?_
  obtain ⟨hr_lt, hlow, hnz, heq⟩ := nbCommonBytesExpr_eq_firstNonzeroByte64 hne
  rw [heq]
  exact ⟨rfl, rfl, hr_lt, hlow, hnz,
    (ret_modif hL2 hK2 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩

theorem LZ4_NbCommonBytes_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_NbCommonBytes
      (nbCommonBytesSpec.full ge fdC_LZ4_NbCommonBytes) :=
  (LZ4_NbCommonBytes_body S hS).ok

end Lz4Proof.Compress
