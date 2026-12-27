import Lz4Proof.Program.Extern
import Lz4Proof.Lib.PtrCmp

/-!
# Verification of `LZ4_isLittleEndian`, `LZ4_read16`, and `LZ4_readLE16` (`lib/lz4.c`)

Proves absence of undefined behavior, little-endian 16-bit decoding (`b0 + 256 * b1`), and memory
purity (`Pure m m'`) directly on `fn_LZ4_isLittleEndian`, `fn_LZ4_read16`, and `fn_LZ4_readLE16`
from `lib/lz4.c`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open SafeCompCert.Compress.MemSpec (byteMv)

set_option maxRecDepth 200000

/-! ## `LZ4_isLittleEndian` -/

/-- Specification of `LZ4_isLittleEndian()`: on x86-64 (little-endian), always returns `1`
    with no externally visible memory changes (`Pure m m'`). -/
def isLittleEndianSpec : WP.Spec where
  X := Unit
  Pre := fun _ args _ => args = []
  Post := fun _ _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 1) ∧ Pure m m'

/-- Storing 32-bit integer `1` at offset `0` of a block on little-endian x86-64 yields byte `1`
    at offset `0`. -/
private theorem load_byte0_of_store_u32_one {m m' : Mem} {b : Block} (hpos : 1 ≤ b)
    (hs : Mem.store .Mint32 m b 0 (.Vint (Wrd.repr 32 1)) = some m') :
    Mem.load .Mint8unsigned m' b 0 = some (.Vint (Wrd.repr 32 1)) := by
  have hlb := LibMem.loadbytes_store hpos hs
  have henc : encodeVal .Mint32 (.Vint (Wrd.repr 32 1)) =
      [byteMv 1, byteMv 0, byteMv 0, byteMv 0] := by
    rfl
  rw [henc] at hlb
  have hB : BytesIn m' b 0 [1, 0, 0, 0] := hlb
  have hb0 := LibMem.load_byte_of_loadbytes hB (i := 0) (by decide)
  simpa using hb0

/-- Type and composite ID of the anonymous `union { U32 u; BYTE c[4]; } one` local in
    `LZ4_isLittleEndian`, extracted symbolically so `ReadLE16` never breaks on line-number shifts. -/
private def ty_union_le : CType :=
  match fn_LZ4_isLittleEndian.fnVars with
  | (_, ty) :: _ => ty
  | [] => .Tvoid

private def id_union_le : Ident :=
  match ty_union_le with
  | .Tunion id _ => id
  | _ => 0

/-- Composite info for `union { U32 u; BYTE c[4]; }` in `LZ4_isLittleEndian`. -/
private def co_union_le : Composite := (ge.genvCenv.get id_union_le).getD default

private theorem get_co_union_le : ge.genvCenv.get id_union_le = some co_union_le := by
  with_unfolding_all rfl

private theorem uoff_u : unionFieldOffset ge.genvCenv 94 co_union_le.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem uoff_c : unionFieldOffset ge.genvCenv 76 co_union_le.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem ty_union_le_eq : ty_union_le = .Tunion id_union_le noattr := by
  with_unfolding_all rfl

/-- Body proof of `LZ4_isLittleEndian` directly on `fn_LZ4_isLittleEndian`. -/
theorem LZ4_isLittleEndian_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_isLittleEndian isLittleEndianSpec := by
  rintro m₀ args ⟨⟩ rfl hflat n
  step_entry LZ4_isLittleEndian
  -- `one.u = 1;` (store `.Mint32` into union `one` at `(m₀.nextblock + 0, 0)`)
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
  -- `return one.c[0];`
  csp_steps
  have hlv_one' : Cstrategy.EvalSimpleLvalue ge e m (.Evar 320984 ty_union_le)
      (m₀.nextblock + 0) Ptrofs.zero .Full :=
    lv_loc hL (by decide) (by rfl) (by rfl)
  have hrv_one' := ev_copy hlv_one' rfl rfl rfl
  have hlv_c : Cstrategy.EvalSimpleLvalue ge e m (.Efield (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T11)
      (m₀.nextblock + 0) Ptrofs.zero .Full := by
    have h := Cstrategy.EvalSimpleLvalue.esl_field_union (.Evalof (.Evar 320984 ty_union_le) ty_union_le) 76 T11
      (m₀.nextblock + 0) Ptrofs.zero id_union_le co_union_le noattr 0 .Full
      hrv_one' ty_union_le_eq uoff_c get_co_union_le
    simpa only [show Ptrofs.add Ptrofs.zero (Ptrofs.repr 0) = Ptrofs.zero from by decide] using h
  have hrv_c := ev_ref hlv_c rfl rfl rfl
  have hadd0 : semBinaryOperation ge.genvCenv .Oadd (.Vptr (m₀.nextblock + 0) Ptrofs.zero) T11
      (.Vint (Wrd.repr 32 0)) T17 m = some (.Vptr (m₀.nextblock + 0) Ptrofs.zero) := by
    unfold semBinaryOperation semAdd
    rw [show classifyAdd T11 T17 = AddCase.pi T2 .Signed from rfl]
    simp only [semAddPtrInt, sizeof_T2]
    have h0 : Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 1) (ptrofsOfInt .Signed (Wrd.repr 32 0))) =
        Ptrofs.zero := by decide
    rw [h0]
  have hbyte0_m : Mem.load .Mint8unsigned m (m₀.nextblock + 0) 0 = some (.Vint (Wrd.repr 32 1)) := by
    mem_fact
  have hrv_ret := ev_load (ty := T2)
    (lv_deref (ty := T2) (ev_binop (ty := T3) hrv_c (.esr_val _ _) hadd0)) rfl rfl rfl
    (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hbyte0_m)
  refine wp_simple (c := ctx S hS) rfl (by intro _ _ h; cases h) hrv_ret ?_
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_isLittleEndian_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_isLittleEndian
      (isLittleEndianSpec.full ge fdC_LZ4_isLittleEndian) :=
  (LZ4_isLittleEndian_body S hS).ok

/-! ## `LZ4_read16` and `LZ4_readLE16` -/

/-- Little-endian 16-bit integer decoded from two bytes `[b0, b1]`. -/
def le16 (b0 b1 : UInt8) : Nat := b0.toNat + 256 * b1.toNat

/-- Arguments for `LZ4_read16(memPtr)` and `LZ4_readLE16(memPtr)`. -/
structure Read16Args where
  b : Block
  o : Nat
  b0 : UInt8
  b1 : UInt8

/-- Shared specification of `LZ4_read16(memPtr)` and `LZ4_readLE16(memPtr)` on x86-64:
    reads 2 bytes `[b0, b1]` at `(b, o)` and returns `b0 + 256 * b1` without modifying caller
    memory (`Pure m m'`). -/
def read16Spec : WP.Spec where
  X := Read16Args
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o)] ∧
    BytesIn m x.b x.o [x.b0, x.b1] ∧
    x.o + 2 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 (le16 x.b0 x.b1)) ∧ Pure m m'

/-- Reading 2 bytes `[b0, b1]` at an even offset `0` via `Mem.load .Mint16unsigned` gives
    `le16 b0 b1`. -/
private theorem load16_of_bytesIn_zero {m : Mem} {b : Block} {b0 b1 : UInt8}
    (hB : BytesIn m b 0 [b0, b1]) :
    Mem.load .Mint16unsigned m b 0 = some (.Vint (Wrd.repr 32 (le16 b0 b1))) := by
  have hl := LibMem.load_of_loadbytes (ch := .Mint16unsigned) (m := m) (b := b) (o := 0)
    (bytes := [byteMv b0, byteMv b1]) hB (zdivides_of (by decide) (by decide))
  rw [hl]
  unfold byteMv le16
  rw [LibMem.decodeVal_u16le]
  rfl

/-- Body proof of `LZ4_read16` directly on `fn_LZ4_read16`. -/
theorem LZ4_read16_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_read16 read16Spec := by
  rintro m₀ args ⟨b, o, b0, b1⟩ ⟨rfl, hB0, hoBound⟩ hflat n
  dsimp only at hB0 hoBound
  step_entry LZ4_read16
  have hB_m : BytesIn m b o [b0, b1] := by mem_fact
  have hW_val : Mem.rangePerm m (m₀.nextblock + 1) 0 2 .Cur .Writable = true := by mem_valid
  have hw_val : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_rangePerm_le hW_val (by omega) (by omega) (by omega)
  have hw_src : Mem.weakValidPointer m b o = true :=
    weakValid_of_bytesIn hB_m (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp)
  have hb_ne : b ≠ m₀.nextblock + 1 := by
    have hlt : b < m₀.nextblock := (block_of_bytesIn hflat.1 hB0 (by simp)).2
    somega
  -- Local `val` (slot 1) is already `none` (uninitialized), ready for `memcpy(&val, memPtr, 2)`
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨m₀.nextblock + 1, 0, b, o, [b0, b1]⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by step_val, hB_m, by simpa using hW_val, hw_val, hw_src, Or.inl hb_ne,
      by simp only [List.length_cons, List.length_nil]; omega,
      by simp only [List.length_cons, List.length_nil]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  step_link hmod
  -- Restore local `val` (slot 1) from the 2 bytes written by `memcpy`
  have hval : Mem.load .Mint16unsigned m (m₀.nextblock + 1) 0 =
      some (.Vint (Wrd.repr 32 (le16 b0 b1))) :=
    load16_of_bytesIn_zero hcopied
  step_remember 1 hval
  -- `return val;`
  csp_steps
  step_ret
  refine ⟨rfl, ?_, by step_frame⟩
  have hlt16 : le16 b0 b1 < 2 ^ 16 := by
    have := b0.toNat_lt; have := b1.toNat_lt; unfold le16; omega
  step_val

theorem LZ4_read16_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_read16 (read16Spec.full ge fdC_LZ4_read16) :=
  (LZ4_read16_body S hS hC).ok

/-- Body proof of `LZ4_readLE16` directly on `fn_LZ4_readLE16`, composing
    `LZ4_isLittleEndian_ok` and `LZ4_read16_ok`. -/
theorem LZ4_readLE16_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_readLE16 read16Spec := by
  rintro m₀ args ⟨b, o, b0, b1⟩ ⟨rfl, hB0, hoBound⟩ hflat n
  dsimp only at hB0 hoBound
  step_entry LZ4_readLE16
  -- `if (LZ4_isLittleEndian())`
  csp_steps
  csp_call (LZ4_isLittleEndian_ok S hS)
  refine ⟨(), rfl, ?_⟩
  step_after ⟨rfl, rfl, hpure1⟩
  step_link hpure1
  -- `1 != 0`, so `csp_steps` directly enters the `then` branch: `return LZ4_read16(memPtr);`
  csp_steps
  have hB_m : BytesIn m b o [b0, b1] := by mem_fact
  csp_call (LZ4_read16_ok S hS hC)
  refine ⟨⟨b, o, b0, b1⟩, ?_, ?_⟩
  · spec_open
    exact ⟨rfl, hB_m, hoBound⟩
  step_after ⟨rfl, rfl, hpure2⟩
  step_link hpure2
  csp_steps
  step_ret
  refine ⟨rfl, ?_, by step_frame⟩
  have hlt16 : le16 b0 b1 < 2 ^ 16 := by
    have := b0.toNat_lt; have := b1.toNat_lt; unfold le16; omega
  step_val

theorem LZ4_readLE16_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_readLE16 (read16Spec.full ge fdC_LZ4_readLE16) :=
  (LZ4_readLE16_body S hS hC).ok

end Lz4Proof
