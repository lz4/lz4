import Lz4Proof.DecompressNoDict.SafeMatch

/-!
# Fast decode loop verification for `LZ4_decompress_fastloop_noDict`

Proves `LZ4_decompress_fastloop_noDict_ok` as a standalone `Transport.SpecOK` theorem on the real
`fn_LZ4_decompress_fastloop_noDict` from `lib/lz4.c`:
- Tracks output offset `pos` from `lowPrefix`, validating `offset > pos` via a single UB-free
  unsigned integer comparison without forming an out-of-bounds pointer `op - offset`,
- Handles all literal lengths (`ll < 15` via 16-byte `memcpy`, `ll == 15` via `read_variable_length`
  + wildcopy guard + `LZ4_wildCopy64`),
- Handles all match lengths (`ml < 15` with `offset ≥ 8` via `LZ4_copy18`, `ml == 15` with
  `s ≤ 45 && offset ≥ 32` via 2×32-byte `memcpy`, `s == 255` via `read_variable_length` + overflow
  check, `pos + ml ≥ fastOendPos` handoff returning `LZ4_dec_safeMatch = 2`, and `LZ4_copyMatchFast`),
- Frames all modifications strictly within `{*ipPtr, *opPtr, *offsetPtr, *mlPtr} ∪ outFootprint x`.
-/

namespace Lz4Proof
namespace DecompressNoDict

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open Lz4Proof.Decompress64k (dropSeq headSeq
  step_void_zero_stmt ev_loc_of_getElem? semSub_T3_int semSub_T3_uint
  semAdd_T3_u64 semSub_T3_u64 semAdd_u64_i32 semGt_u64 semLt_u64
  wp_mem_wf wp_mem_wf_ret loc_weaken_vals local_store_link consts_of_local_store
  consts_of_modif_dst
  sem_shr4_u32 sem_and15_u32 semCast_u32_to_u64 semCast_u16_to_u64
  sem_u64_add sem_u64_eq sem_u64_ne sem_u64_le
  sem_u64_eq_u32 sem_u64_ne_u32 sem_u64_ge_i32 sem_u64_lt_i32 sem_u64_ge_u32 sem_u64_sub_neg1
  semAdd_T3_int sem_and_ofBool sem_or_ofBool sem_ne0_ofBool
  wildCopyLen_bounds periodicList_take_eq_copyMatchOut
  copyMatchFastWritten copyMatchFastWritten_bounds copyMatchFastSpec LZ4_copyMatchFast_ok)

/-! ## Additional `u64` / `u32` arithmetic helpers -/

theorem sem_u64_sub (ce : CompositeEnv) {a b : Nat} (hle : b ≤ a) (m : Mem) :
    semBinaryOperation ce .Osub (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (.Vlong (Wrd.repr 64 (a - b : Nat))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T8 T8 = SubCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  change some (Val.Vlong (Wrd.sub (Wrd.repr 64 a) (Wrd.repr 64 b))) =
    some (Val.Vlong (Wrd.repr 64 ((a - b : Nat) : Int)))
  congr 2
  rw [sub_repr]
  congr 1; omega

theorem semGe_u64 (ce : CompositeEnv) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Oge (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (b ≤ a))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  change some (Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 64 a) (Wrd.repr 64 b))) =
    some (Val.ofBool (decide (b ≤ a)))
  congr 2
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ b) (by omega : (b : Int) < 2 ^ 64)]
  by_cases h : b ≤ a
  · simp [h, show ¬ ((a : Int) < (b : Int)) by omega]
  · simp [h, show (a : Int) < (b : Int) by omega]

theorem sem_u32_ne_i32 (ce : CompositeEnv) {u k : Nat} (hu : u < 2 ^ 31) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .One (.Vint (Wrd.repr 32 u)) T0 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (u ≠ k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T0 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T17 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  change some (Val.ofBool (Wrd.cmpu .Cne (Wrd.repr 32 u) (Wrd.repr 32 k))) =
    some (Val.ofBool (decide (u ≠ k)))
  congr 2
  simp only [Wrd.cmpu, Wrd.eq]
  have hu' : Wrd.unsigned (Wrd.repr 32 u) = (u : Int) :=
    LibMem.unsigned_repr (by omega) (by omega)
  have hk' : Wrd.unsigned (Wrd.repr 32 k) = (k : Int) :=
    LibMem.unsigned_repr (by omega) (by omega)
  by_cases h : u = k
  · subst h; simp
  · have hne : (Wrd.repr 32 u : Wrd 32) ≠ Wrd.repr 32 k := fun heq =>
      h (by have := congrArg Wrd.unsigned heq; rw [hu', hk'] at this; omega)
    simp [h, hne]

theorem sem_u32_le_i32 (ce : CompositeEnv) {u k : Nat} (hu : u < 2 ^ 31) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Ole (.Vint (Wrd.repr 32 u)) T0 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (u ≤ k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T0 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T17 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  change some (Val.ofBool (Wrd.cmpu .Cle (Wrd.repr 32 u) (Wrd.repr 32 k))) =
    some (Val.ofBool (decide (u ≤ k)))
  congr 2
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 32),
    LibMem.unsigned_repr (by omega : (0 : Int) ≤ k) (by omega : (k : Int) < 2 ^ 32)]
  by_cases h : u ≤ k
  · simp [h, show ¬ ((k : Int) < (u : Int)) by omega]
  · simp [h, show (k : Int) < (u : Int) by omega]

theorem sem_u32_add_u32 (ce : CompositeEnv) {a b : Nat} (m : Mem) :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 a)) T0 (.Vint (Wrd.repr 32 b)) T0 m =
      some (.Vint (Wrd.repr 32 (a + b : Nat))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T0 T0 = AddCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T0 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  change some (Val.Vint (Wrd.add (Wrd.repr 32 a) (Wrd.repr 32 b))) =
    some (Val.Vint (Wrd.repr 32 ((a + b : Nat) : Int)))
  congr 2
  rw [add_repr]
  simp only [Int.natCast_add]

theorem sem_u64_sub_neg1_u32 (ce : CompositeEnv) {k : Nat} (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Osub
      (.Vlong (Wrd.repr 64 (-1))) T8 (.Vint (Wrd.repr 32 k)) T0 m =
      some (.Vlong (Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T8 T0 = SubCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T0 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 (-1))) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 (-1))) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T0 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := by
    unfold semCast
    rw [show classifyCast T0 (.Tlong .Unsigned noattr) = CastCase.i2l .Unsigned from rfl]
    dsimp only [castIntLong]
    congr 2
    rw [LibMem.unsigned_repr (by omega) (by omega)]
  rw [hc1, hc2]; dsimp only
  apply congrArg (fun w => some (Val.Vlong w))
  show Wrd.sub (Wrd.repr 64 (-1)) (Wrd.repr 64 k) = Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int)
  rw [sub_repr]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  unfold rvlErrorVal
  omega

private theorem link_comp {U : Mem.LocPred} {m1 m2 m3 : Mem}
    (h1 : Link U (fun _ _ => True) m1 m2) (h2 : Link U (fun _ _ => True) m2 m3) :
    Link U (fun _ _ => True) m1 m3 :=
  ⟨Mem.unchangedOn_trans h1.unch h2.unch, pk_link h1.perm h2⟩

private theorem list_drop_cons {xs : List UInt8} {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs[i]'hi :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

/-- Pure list lemma: two sequential 32-byte copies at backward distance `offset ≥ 32`
    produce `applyMatch hist offset 64`. -/
private theorem copy64_two_memcpy_eq (hist : List UInt8) (offset : Nat)
    (hoff32 : 32 ≤ offset) (hoff_le : offset ≤ hist.length) :
    let pref := hist.drop (hist.length - offset)
    let blk1 := pref.take 32
    let blk2 := ((hist ++ blk1).drop (hist.length - offset + 32)).take 32
    blk1 ++ blk2 = applyMatch hist offset 64 := by
  intro pref blk1 blk2
  have hpref_len : pref.length = offset := by simp [pref]; omega
  have hblk1_len : blk1.length = 32 := by simp [blk1, hpref_len]; omega
  have hblk2_len : blk2.length = 32 := by simp [blk2, hblk1_len]; omega
  have hpos : 0 < pref.length := by omega
  have hper : copyMatchOut pref 64 = periodicList pref 64 := by
    unfold copyMatchOut
    rw [copyMatchAcc_eq_periodic pref hpos 64]
    apply List.ext_getElem
    · simp [periodicList_length]
    · intro i hi _
      simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range]
      rw [Nat.add_mod_left]
  have hEq : blk1 ++ blk2 = periodicList pref 64 := by
    apply List.ext_getElem
    · simp [hblk1_len, hblk2_len, periodicList_length]
    · intro idx hidx _
      have hlt64 : idx < 64 := by simp [hblk1_len, hblk2_len] at hidx; omega
      have hper_get : (periodicList pref 64)[idx]'(by simp [periodicList_length]; exact hlt64) =
          pref[idx % pref.length]'(Nat.mod_lt _ hpos) := by
        simp [periodicList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
      rw [hper_get]
      by_cases hi32 : idx < 32
      · rw [List.getElem_append_left (by omega)]
        have hmod : idx % pref.length = idx := Nat.mod_eq_of_lt (by omega)
        have hb1 : blk1[idx]'(by omega) = pref[idx]'(by omega) := List.getElem_take
        rw [hb1]
        simp only [hmod]
      · rw [List.getElem_append_right (by omega)]
        have hb2 : blk2[idx - blk1.length]'(by omega) =
            (hist ++ blk1)[hist.length - offset + 32 + (idx - blk1.length)]'(by
              rw [List.length_append, hblk1_len]; omega) := by
          simp only [blk2, List.getElem_take, List.getElem_drop]
        rw [hb2]
        by_cases hlt_off : idx < offset
        · have h2 : hist.length - offset + 32 + (idx - blk1.length) < hist.length := by omega
          rw [List.getElem_append_left h2]
          have hmod : idx % pref.length = idx := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have hp : pref[idx]'(by omega) = hist[hist.length - offset + idx]'(by omega) := List.getElem_drop
          rw [hp]
          have hidxEq : hist.length - offset + 32 + (idx - blk1.length) = hist.length - offset + idx := by omega
          simp only [hidxEq]
        · have h2 : hist.length ≤ hist.length - offset + 32 + (idx - blk1.length) := by omega
          rw [List.getElem_append_right h2]
          have hmod : idx % pref.length = idx - offset := by
            rw [hpref_len, Nat.mod_eq_sub_mod (by omega : offset ≤ idx), Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          have hidxEq : hist.length - offset + 32 + (idx - blk1.length) - hist.length = idx - offset := by omega
          have hb1 : blk1[hist.length - offset + 32 + (idx - blk1.length) - hist.length]'(by
              rw [hblk1_len]; omega) =
              pref[idx - offset]'(by omega) := by
            have h1 : blk1[hist.length - offset + 32 + (idx - blk1.length) - hist.length]'(by
                rw [hblk1_len]; omega) =
                pref[hist.length - offset + 32 + (idx - blk1.length) - hist.length]'(by omega) :=
              List.getElem_take
            rw [h1]; simp only [hidxEq]
          exact hb1
  unfold applyMatch
  rw [ite_eq_right (by omega : offset ≠ 0)]
  exact hEq.trans hper.symm

private theorem validAccess_of_pk {m₀ m : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {p : Permission}
    (hK : PermsGe (fun _ _ => True) m₀ m) (hva : Mem.validAccess m₀ ch b o p = true) :
    Mem.validAccess m ch b o p = true := by
  unfold Mem.validAccess at hva ⊢
  rcases Bool.and_eq_true_iff.1 hva with ⟨hrp, hal⟩
  refine Bool.and_eq_true_iff.2 ⟨(rangePerm_iff m b .Cur p o (o + ch.size)).2 fun z h1 h2 => ?_, hal⟩
  exact hK b z .Cur p trivial ((rangePerm_iff m₀ b .Cur p o (o + ch.size)).1 hrp z h1 h2)

private theorem store_ptr_cell {m : Mem} {bPtr : Block} {ch : MemoryChunk} {v : Val}
    (hwf : Mem.Wf m) (hva : Mem.validAccess m ch bPtr 0 .Writable = true) :
    ∃ m', Mem.store ch m bPtr 0 v = some m' ∧
      Modif (rng bPtr 0 ch.size) m m' ∧
      Mem.load ch m' bPtr 0 = some (Val.loadResult ch v) ∧
      Mem.Wf m' := by
  have hst : ∃ m', Mem.store ch m bPtr 0 v = some m' := by
    unfold Mem.store; simp only [hva, ite_true]; exact ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ := hst
  have hpos : 1 ≤ bPtr := (block_of_validAccess hwf hva).1
  have hmod : Modif (rng bPtr 0 ch.size) m m' :=
    (link_store hpos hm').mono (fun _ _ h ⟨h1, h2, h3⟩ => h ⟨h1, h2, by omega⟩) (fun _ _ _ => trivial)
  exact ⟨m', hm', hmod, Mem.load_store_same hpos hm', Mem.wf_store_of_success hwf hm'⟩

/-! ## Specification of `LZ4_decompress_fastloop_noDict` -/

/-- Arguments for `LZ4_decompress_fastloop_noDict`. -/
structure FastLoopNoDictArgs where
  x : DecompressNoDictArgs
  bIpPtr : Block
  bOpPtr : Block
  bOffPtr : Block
  bMlPtr : Block
  fastOendPos : Nat

/-- Memory footprint modified by `LZ4_decompress_fastloop_noDict`. -/
def fastLoopNoDictModif (a : FastLoopNoDictArgs) : Mem.LocPred :=
  fun b o =>
    rng a.bIpPtr 0 8 b o ∨
    rng a.bOpPtr 0 8 b o ∨
    rng a.bOffPtr 0 8 b o ∨
    rng a.bMlPtr 0 8 b o ∨
    outFootprint a.x b o

/-- Precondition of `LZ4_decompress_fastloop_noDict`. -/
def FastLoopNoDictValid (m : Mem) (a : FastLoopNoDictArgs) : Prop :=
  DecompressNoDictValid m a.x ∧
  0 < a.x.srcSize ∧ 0 < a.x.outputSize ∧
  23 ≤ a.x.srcBytes.length ∧ 64 ≤ outCap a.x ∧
  a.fastOendPos + 64 ≤ a.x.prefixBytes.length + outCap a.x ∧
  a.bIpPtr ≠ a.bOpPtr ∧ a.bIpPtr ≠ a.bOffPtr ∧ a.bIpPtr ≠ a.bMlPtr ∧
  a.bOpPtr ≠ a.bOffPtr ∧ a.bOpPtr ≠ a.bMlPtr ∧ a.bOffPtr ≠ a.bMlPtr ∧
  (∀ b ∈ [a.bIpPtr, a.bOpPtr, a.bOffPtr, a.bMlPtr],
    b ≠ a.x.bSrc ∧ b ≠ a.x.bDst ∧
    b ≠ inc32table_blk ∧ b ≠ dec64table_blk ∧ b ≠ rvl_error_blk) ∧
  Mem.load .Mptr m a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff)) ∧
  Mem.load .Mptr m a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff)) ∧
  Mem.validAccess m .Mptr a.bIpPtr 0 .Writable = true ∧
  Mem.validAccess m .Mptr a.bOpPtr 0 .Writable = true ∧
  Mem.validAccess m .Mint64 a.bOffPtr 0 .Writable = true ∧
  Mem.validAccess m .Mint64 a.bMlPtr 0 .Writable = true

/-- Postcondition of `LZ4_decompress_fastloop_noDict`. -/
def FastLoopNoDictPost (a : FastLoopNoDictArgs) (m₀ m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  Modif (fastLoopNoDictModif a) m₀ m' ∧
  ( (∃ err : Int, (err = -1 ∨ err = -3) ∧ v = .Vint (Wrd.repr 32 err))
  ∨ (v = .Vint (Wrd.repr 32 0) ∧
     ∃ ipRel out,
       ipRel < a.x.srcBytes.length ∧
       out.length ≤ outCap a.x ∧
       Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipRel out ∧
       BytesIn m' a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ out) ∧
       Mem.load .Mptr m' a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) ∧
       Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + out.length))))
  ∨ (v = .Vint (Wrd.repr 32 2) ∧
     ∃ ipBefore ipAfter mid lits offset ml,
       ipAfter < a.x.srcBytes.length ∧
       (mid ++ lits).length ≤ outCap a.x ∧
       4 ≤ ml ∧
       ml + 12 < 2 ^ 64 ∧
       offset < 65536 ∧
       offset ≤ (a.x.prefixBytes ++ mid ++ lits).length ∧
       Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipBefore mid ∧
       Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid ipAfter
         (mid ++ lits ++ applyMatch (a.x.prefixBytes ++ mid ++ lits) offset ml) ∧
       BytesIn m' a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ mid ++ lits) ∧
       Mem.load .Mptr m' a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfter))) ∧
       Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + (mid ++ lits).length))) ∧
       Mem.load .Mint64 m' a.bOffPtr 0 = some (.Vlong (Wrd.repr 64 offset)) ∧
       Mem.load .Mint64 m' a.bMlPtr 0 = some (.Vlong (Wrd.repr 64 ml))) )

/-- Standalone specification for `LZ4_decompress_fastloop_noDict`. -/
def fastLoopNoDictSpec : WP.Spec where
  X := FastLoopNoDictArgs
  Pre := fun m args a =>
    args = [
      .Vptr a.bIpPtr Ptrofs.zero,
      .Vptr a.bOpPtr Ptrofs.zero,
      .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + a.x.srcBytes.length)),
      .Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + outCap a.x)),
      .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + a.x.srcBytes.length - 23)),
      .Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x + a.fastOendPos)),
      .Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x)),
      .Vptr a.bOffPtr Ptrofs.zero,
      .Vptr a.bMlPtr Ptrofs.zero
    ] ∧
    FastLoopNoDictValid m a
  Post := fun a _ m₀ t v m' => FastLoopNoDictPost a m₀ m' t v

/-! ## Compact 28-slot local frame for `fn_LZ4_decompress_fastloop_noDict` -/

def frameFastNoDict (a : FastLoopNoDictArgs)
    (ip pos : Option Nat)
    (tok : Option UInt8 := none)
    (ll off ml : Option Nat := none) : List (Option Val) :=
  [ some (.Vptr a.bIpPtr Ptrofs.zero)                                                   -- [0]  ipPtr
  , some (.Vptr a.bOpPtr Ptrofs.zero)                                                   -- [1]  opPtr
  , some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + a.x.srcBytes.length)))              -- [2]  iend
  , some (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + outCap a.x)))                       -- [3]  oend
  , some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + a.x.srcBytes.length - 23)))         -- [4]  fastIend
  , some (.Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x + a.fastOendPos)))              -- [5]  fastOend
  , some (.Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x)))                              -- [6]  lowPrefix
  , some (.Vptr a.bOffPtr Ptrofs.zero)                                                  -- [7]  offsetPtr
  , some (.Vptr a.bMlPtr Ptrofs.zero)                                                   -- [8]  mlPtr
  , ip.map fun v => .Vptr a.x.bSrc (Ptrofs.repr v)                                      -- [9]  ip
  , some (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff))                                      -- [10] dst
  , some (.Vlong (Wrd.repr 64 a.x.prefixBytes.length))                                  -- [11] prefixSize
  , some (.Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x)))                              -- [12] base
  , pos.map fun v => .Vlong (Wrd.repr 64 v)                                             -- [13] pos
  , some (.Vlong (Wrd.repr 64 a.fastOendPos))                                           -- [14] fastOendPos
  , some (.Vlong (Wrd.repr 64 (a.x.prefixBytes.length + outCap a.x)))                   -- [15] oendPos
  , tok.map fun v => .Vint (Wrd.repr 32 v.toNat)                                        -- [16] token
  , ll.map fun v => .Vlong (Wrd.repr 64 v)                                              -- [17] ll
  , off.map fun v => .Vlong (Wrd.repr 64 v)                                             -- [18] offset
  , ml.map fun v => .Vlong (Wrd.repr 64 v)                                              -- [19] ml
  , none, none, none, none, none, none, none, none                                      -- [20..27]
  ]

theorem frameFastNoDict_length (a : FastLoopNoDictArgs) (ip pos : Option Nat)
    (tok : Option UInt8) (ll off ml : Option Nat) :
    (frameFastNoDict a ip pos tok ll off ml).length = 28 := rfl

/-! ## Memory & loop invariants (during loop, `Loc` is framed by `outFootprint a.x`) -/

def FastNoDictMemInv (a : FastLoopNoDictArgs) (m₀ m : Mem) (ipRel : Nat) (out : List UInt8) : Prop :=
  ipRel ≤ a.x.srcBytes.length ∧
  out.length ≤ outCap a.x ∧
  Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipRel out ∧
  BytesIn m a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ out) ∧
  BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes ∧
  Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true ∧
  Lz4Consts m ∧
  PermsGe (fun _ _ => True) m₀ m ∧
  Mem.Wf m ∧
  m₀.nextblock + 28 ≤ m.nextblock

/-- Invariant at the start of each `do ... while` iteration (`ip < fastIend` and `pos < fastOendPos`). -/
def FastNoDictInv (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ ipRel out,
      FastNoDictMemInv a m₀ m ipRel out ∧
      ipRel + 23 < a.x.srcBytes.length ∧
      a.x.prefixBytes.length + out.length < a.fastOendPos ∧
      Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m
        (frameFastNoDict a
          (some (a.x.srcOff + ipRel))
          (some (a.x.prefixBytes.length + out.length)))

/-- Invariant at the end of an iteration (normal or `continue`), before testing `while (...)`. -/
def FastNoDictEndInv (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ ipRel out,
      FastNoDictMemInv a m₀ m ipRel out ∧
      ipRel < a.x.srcBytes.length ∧
      Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m
        (frameFastNoDict a
          (some (a.x.srcOff + ipRel))
          (some (a.x.prefixBytes.length + out.length)))

/-- Invariant after exiting `if (...) do ... while (...)`. -/
def FastNoDictExitInv (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  FastNoDictEndInv a e m₀

/-! ## Local-frame helpers for `fn_LZ4_decompress_fastloop_noDict` -/

private theorem ip_cell_of_loc_noDict {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {ipOff : Nat}
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m vs)
    (hv : vs[9]? = some (some (.Vptr bSrc (Ptrofs.repr ipOff)))) :
    Mem.load .Mptr m (m₀.nextblock + 9) 0 = some (.Vptr bSrc (Ptrofs.repr ipOff)) ∧
    Mem.validAccess m .Mptr (m₀.nextblock + 9) 0 .Writable = true := by
  obtain ⟨hbk, hl⟩ := hL.frame.blk 9 (by decide)
  obtain ⟨ch, hcm, hld⟩ := hl _ hv
  have hch : ch = .Mptr := by
    dsimp only [declChunk, decls, fn_LZ4_decompress_fastloop_noDict, T3, accessMode] at hcm
    cases hcm; rfl
  subst hch
  refine ⟨hld, ?_⟩
  unfold Mem.validAccess
  refine Bool.and_eq_true_iff.2 ⟨?_, by decide⟩
  refine (rangePerm_iff m (m₀.nextblock + 9) .Cur .Writable 0 8).2 fun o h1 h2 => ?_
  exact perm_of_freeable (hbk.perm o h1 (by change o < sizeof ge.genvCenv T3; exact h2))

private theorem loc_of_rvl_ip_noDict {e : CEnv} {m₀ m m' : Mem} {W : Mem.LocPred}
    {vs : List (Option Val)} {bSrc : Block} {newIp : Nat}
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m vs)
    (hmod : Modif (rng (m₀.nextblock + 9) 0 8) m m')
    (hld1 : Mem.load .Mptr m' (m₀.nextblock + 9) 0 = some (.Vptr bSrc (Ptrofs.repr newIp))) :
    Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m'
      (vs.set 9 (some (.Vptr bSrc (Ptrofs.repr newIp)))) := by
  have hn := hL.next
  refine ⟨⟨by simp [hL.frame.len], fun i hi => ?_⟩,
    Mem.unchangedOn_trans hL.fr (Mem.unchangedOn_mono hmod.unch fun b o ⟨hb, _⟩ _ h => by
      rcases h with ⟨hEq, _, _⟩; bomega),
    hL.wf₀, Nat.le_trans hL.next hmod.unch.nextblock, hL.ent⟩
  obtain ⟨hbk, hl⟩ := hL.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by simp [Mem.validBlock]; bomega
  by_cases hi9 : i = 9
  · subst hi9
    refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_self (by rw [hL.frame.len]; exact hi)] at hw
    cases hw; exact ⟨.Mptr, rfl, hld1⟩
  · refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_ne (fun h => hi9 h.symm)] at hw
    obtain ⟨ch, hcm, hld⟩ := hl w hw
    exact ⟨ch, hcm, load_unchanged hmod.unch hv
      (fun _ _ _ h => hi9 (by rcases h with ⟨hEq, _, _⟩; bomega)) hld⟩

private theorem loc_of_rvl_ip_noDict_none {e : CEnv} {m₀ m m' : Mem} {W : Mem.LocPred}
    {vs : List (Option Val)}
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m vs)
    (hmod : Modif (rng (m₀.nextblock + 9) 0 8) m m') :
    Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m' (vs.set 9 none) := by
  have hn := hL.next
  refine ⟨⟨by simp [hL.frame.len], fun i hi => ?_⟩,
    Mem.unchangedOn_trans hL.fr (Mem.unchangedOn_mono hmod.unch fun b o ⟨hb, _⟩ _ h => by
      rcases h with ⟨hEq, _, _⟩; bomega),
    hL.wf₀, Nat.le_trans hL.next hmod.unch.nextblock, hL.ent⟩
  obtain ⟨hbk, hl⟩ := hL.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by simp [Mem.validBlock]; bomega
  by_cases hi9 : i = 9
  · subst hi9
    refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_self (by rw [hL.frame.len]; exact hi)] at hw; cases hw
  · refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_ne (fun h => hi9 h.symm)] at hw
    obtain ⟨ch, hcm, hld⟩ := hl w hw
    exact ⟨ch, hcm, load_unchanged hmod.unch hv
      (fun _ _ _ h => hi9 (by rcases h with ⟨hEq, _, _⟩; bomega)) hld⟩

private theorem step_read_byte_noDict {c : Ctx} {Q : Trace → Val → Mem → Prop} {e : CEnv}
    {k : Cont} {n : Nat} {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {srcOff ipRel : Nat} {srcBytes : List UInt8} {tokVar : Ident}
    (hcge : c.ge = ge)
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m vs)
    (hwf : Mem.Wf m)
    (hbSrc_lt : bSrc < m₀.nextblock)
    (hSrc : BytesIn m bSrc srcOff srcBytes)
    (hip_lt : ipRel < srcBytes.length)
    (hsrc_bound : srcOff + srcBytes.length < 2 ^ 64)
    (hip_slot : vs[9]? = some (some (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel)))))
    (htok_j : idx fn_LZ4_decompress_fastloop_noDict tokVar < (decls fn_LZ4_decompress_fastloop_noDict).length)
    (htok_x : (decls fn_LZ4_decompress_fastloop_noDict)[idx fn_LZ4_decompress_fastloop_noDict tokVar].1 = tokVar)
    (htok_ty : (decls fn_LZ4_decompress_fastloop_noDict)[idx fn_LZ4_decompress_fastloop_noDict tokVar].2 = T0)
    (hcont : ∀ m1 m2,
      Mem.store .Mptr m (m₀.nextblock + 9) 0 (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))) = some m1 →
      Mem.store .Mint32 m1 (m₀.nextblock + idx fn_LZ4_decompress_fastloop_noDict tokVar) 0
        (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)) = some m2 →
      Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m2
        ((vs.set 9 (some (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))))).set
          (idx fn_LZ4_decompress_fastloop_noDict tokVar)
          (some (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)))) →
      Wp c Q n E0 (.State fn_LZ4_decompress_fastloop_noDict .Sskip k e m2)) :
    Wp c Q n E0
      (.State fn_LZ4_decompress_fastloop_noDict
        (.Sdo (.Eassign (.Evar tokVar T0)
          (.Evalof (.Ederef (.Epostincr .Incr (.Evar 5714 T3) T3) T2) T2) T0))
        k e m) := by
  refine wp_det det_do ?_
  have hadd1 : semBinaryOperation ge.genvCenv .Oadd
      (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel))) T3 (.Vint (Wrd.repr 32 1)) T17 m =
      some (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))) := by
    have h := semAdd_T3_int ge.genvCenv (b := bSrc) (s := ((srcOff + ipRel : Nat) : Int)) (d := 1)
      ⟨by omega, by omega⟩ m
    have heq : ((srcOff + ipRel : Nat) : Int) + 1 = ((srcOff + (ipRel + 1) : Nat) : Int) := by omega
    rwa [heq] at h
  have hip_idx : vs[idx fn_LZ4_decompress_fastloop_noDict 5714]? =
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

private theorem loc_frameFastNoDict_drop {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {a : FastLoopNoDictArgs} {ip pos : Option Nat} {vs : List (Option Val)}
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m vs)
    (hsub : ∀ (i : Nat) (v : Val), i < 16 →
      (frameFastNoDict a ip pos)[i]? = some (some v) → vs[i]? = some (some v)) :
    Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ W m (frameFastNoDict a ip pos) := by
  refine loc_weaken_vals hL rfl fun i v hv => ?_
  by_cases hlt : i < 16
  · exact hsub i v hlt hv
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => cases hv
    | _ + 28 => cases hv

private theorem loc_modif_outFootprint_noDict {e : CEnv} {m₀ m m' : Mem}
    {a : FastLoopNoDictArgs} {vs : List (Option Val)} {lo hi : Int}
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m vs)
    (hbDst_lt : a.x.bDst < m₀.nextblock)
    (hlo : (a.x.dstOff : Int) ≤ lo) (hhi : hi ≤ (a.x.dstOff + outCap a.x : Int))
    (hmod : Modif (rng a.x.bDst lo hi) m m') :
    Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m' vs :=
  (loc_modifies hL hmod.unch fun _ _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
    fun _ _ h => by
      rcases h with h | ⟨hEq, h1, h2⟩
      · exact h
      · exact ⟨hEq, by omega, by omega⟩

private theorem fastNoDict_ret_err {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoopNoDictArgs} {e : CEnv} {m₀ m : Mem} {k : Cont} {n : Nat}
    {vs : List (Option Val)} {err : Int} {code : Nat}
    (hk : callCont k = .Kstop)
    (herr : err = -1 ∨ err = -3)
    (hcode : Wrd.repr 32 (code : Int) = Wrd.repr 32 err)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m vs) :
    Wp (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_noDict
        (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 code)) T17))) k e m) := by
  refine wp_det det_return_some ?_
  have hL' : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m vs :=
    hL.mono fun _ _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))
  rw [hcode]
  have hcast : semCast (.Vint (Wrd.repr 32 err)) T17 T17 m = some (.Vint (Wrd.repr 32 err)) := by
    rcases herr with rfl | rfl <;> rfl
  apply wp_ret_loc' hL' hk hcast
  intro m' hu' hu''
  exact ⟨rfl, ret_modif hL' hK hu' hu'', Or.inl ⟨err, herr, rfl⟩⟩

private theorem fastNoDict_ret_ok {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoopNoDictArgs} {e : CEnv} {m₀ m : Mem} {n : Nat}
    {ipRel : Nat} {out : List UInt8}
    (hValid : FastLoopNoDictValid m₀ a)
    (hmem : FastNoDictMemInv a m₀ m ipRel out)
    (hip_lt : ipRel < a.x.srcBytes.length)
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m
      (frameFastNoDict a (some (a.x.srcOff + ipRel)) (some (a.x.prefixBytes.length + out.length)))) :
    Wp (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_noDict (dropSeq 8 fn_LZ4_decompress_fastloop_noDict.fnBody)
        .Kstop e m) := by
  rcases hValid with ⟨hValid0, hsrcPos, houtPos, _, _, _,
    hneIpOp, _, _, _, _, _, hdisjPtr, _, _, hvaIp0, hvaOp0, _, _⟩
  rcases hmem with ⟨_, hout_le, hsteps, hHist, _, _, _, hK, hwf, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, hpre_le, _, _, hout_valid, _⟩ := hValid0
  have hwf₀ := hL.wf₀
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaIp0).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaOp0).2
  have hbDst_lt : a.x.bDst < m₀.nextblock :=
    (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by
    have hcap : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
    rw [hcap]; exact (hout_valid houtPos).2
  have hneIpDst : a.bIpPtr ≠ a.x.bDst := (hdisjPtr a.bIpPtr (by simp)).2.1
  have hneOpDst : a.bOpPtr ≠ a.x.bDst := (hdisjPtr a.bOpPtr (by simp)).2.1
  -- `*ipPtr = ip;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr := ev_loc_of_getElem? hL (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m1, hst1, hmod1, hldIp1, hwf1⟩ :=
    store_ptr_cell (v := .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) hwf (validAccess_of_pk hK hvaIp0)
  have hK1 := pk_link hK hmod1
  have hL1 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m1 _ :=
    (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact Or.inl h
  have hHist1 := hmod1.bytesIn hwf hHist (fun _ _ _ ⟨hEq, _, _⟩ => hneIpDst hEq.symm)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bIpPtr Ptrofs.zero hev_ipPtr) hev_ip rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst1)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `*opPtr = base + pos;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_base1 := ev_loc_of_getElem? hL1 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_pos1 := ev_loc_of_getElem? hL1 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_opVal1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + out.length))) := by
    refine ev_binop hev_base1 hev_pos1 ?_
    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowPrefixOff a.x)
      (u := a.x.prefixBytes.length + out.length) (by omega) m1
    have heq : (lowPrefixOff a.x : Int) + ((a.x.prefixBytes.length + out.length : Nat) : Int) =
        ((a.x.dstOff + out.length : Nat) : Int) := by dsimp only [lowPrefixOff]; omega
    rwa [heq] at h
  obtain ⟨m2, hst2, hmod2, hldOp2, hwf2⟩ :=
    store_ptr_cell (v := .Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + out.length))) hwf1 (validAccess_of_pk hK1 hvaOp0)
  have hK2 := pk_link hK1 hmod2
  have hL2 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m2 _ :=
    (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact h; exact Or.inr (Or.inl h)
  have hHist2 := hmod2.bytesIn hwf1 hHist1 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
  have hldIp2 := hmod2.load hwf1 hldIp1 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOp hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr1) hev_opVal1 rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst2)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `return 0;`
  refine wp_det det_return_some ?_
  apply wp_ret_loc' hL2 rfl rfl
  intro m' hu' hu''
  have hmod' := ret_modif hL2 hK2 hu' hu''
  have hlink' := ret_link hwf2 hu''
  refine ⟨rfl, hmod', Or.inr (Or.inl ⟨rfl, ipRel, out, hip_lt, hout_le, hsteps,
    hlink'.bytesIn hwf2 hHist2 (fun _ _ _ => Or.inl hbDst_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using
      hlink'.load hwf2 hldIp2 (fun _ _ _ => Or.inl hbIp_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using
      hlink'.load hwf2 hldOp2 (fun _ _ _ => Or.inl hbOp_lt)⟩)⟩

/-- Shared handoff epilogue `*ipPtr = ip; *opPtr = base + pos; *offsetPtr = offset; *mlPtr = ml; return 2;`. -/
private theorem fastNoDict_ret_safeMatch {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoopNoDictArgs} {e : CEnv} {m₀ m : Mem} {k : Cont} {n : Nat}
    {ipBefore ipAfter : Nat} {mid lits : List UInt8} {offset ml : Nat} {vs : List (Option Val)}
    (hk : callCont k = .Kstop)
    (hValid : FastLoopNoDictValid m₀ a)
    (hip_lt : ipAfter < a.x.srcBytes.length)
    (hcur_le : (mid ++ lits).length ≤ outCap a.x)
    (hml4 : 4 ≤ ml) (hml_bound : ml + 12 < 2 ^ 64)
    (hoff_lt : offset < 65536) (hoff_le : offset ≤ (a.x.prefixBytes ++ mid ++ lits).length)
    (hSteps : Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipBefore mid)
    (hStep : Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid ipAfter
      (mid ++ lits ++ applyMatch (a.x.prefixBytes ++ mid ++ lits) offset ml))
    (hHist : BytesIn m a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ mid ++ lits))
    (hK : PermsGe (fun _ _ => True) m₀ m) (hwf : Mem.Wf m)
    (hL : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m vs)
    (hipPtr_v : vs[0]? = some (some (.Vptr a.bIpPtr Ptrofs.zero)))
    (hopPtr_v : vs[1]? = some (some (.Vptr a.bOpPtr Ptrofs.zero)))
    (hoffPtr_v : vs[7]? = some (some (.Vptr a.bOffPtr Ptrofs.zero)))
    (hmlPtr_v : vs[8]? = some (some (.Vptr a.bMlPtr Ptrofs.zero)))
    (hip_v : vs[9]? = some (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfter)))))
    (hbase_v : vs[12]? = some (some (.Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x)))))
    (hpos_v : vs[13]? = some (some (.Vlong (Wrd.repr 64 (a.x.prefixBytes.length + (mid ++ lits).length)))))
    (hoff_v : vs[18]? = some (some (.Vlong (Wrd.repr 64 offset))))
    (hml_v : vs[19]? = some (some (.Vlong (Wrd.repr 64 ml)))) :
    Wp (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_noDict
        (.Ssequence
          (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539346 T37) T37) T3) (.Evalof (.Evar 5714 T3) T3) T3))
          (.Ssequence
            (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3)
              (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3) T3))
            (.Ssequence
              (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 25745302303601624 T40) T40) T8) (.Evalof (.Evar 100100273112 T8) T8) T8))
              (.Ssequence
                (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539094 T40) T40) T8) (.Evalof (.Evar 5462 T8) T8) T8))
                (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 2)) T17)))))))
        k e m) := by
  rcases hValid with ⟨hValid0, _, houtPos, _, _, _,
    hneIpOp, hneIpOff, hneIpMl, hneOpOff, hneOpMl, hneOffMl, hdisjPtr, _, _,
    hvaIp0, hvaOp0, hvaOff0, hvaMl0⟩
  obtain ⟨_, _, _, _, _, _, _, _, hpre_le, _, _, hout_valid, _⟩ := hValid0
  have hwf₀ := hL.wf₀
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaIp0).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaOp0).2
  have hbOff_lt : a.bOffPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaOff0).2
  have hbMl_lt : a.bMlPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaMl0).2
  have hbDst_lt : a.x.bDst < m₀.nextblock :=
    (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by
    have hcap : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
    rw [hcap]; exact (hout_valid houtPos).2
  have hneIpDst : a.bIpPtr ≠ a.x.bDst := (hdisjPtr a.bIpPtr (by simp)).2.1
  have hneOpDst : a.bOpPtr ≠ a.x.bDst := (hdisjPtr a.bOpPtr (by simp)).2.1
  have hneOffDst : a.bOffPtr ≠ a.x.bDst := (hdisjPtr a.bOffPtr (by simp)).2.1
  have hneMlDst : a.bMlPtr ≠ a.x.bDst := (hdisjPtr a.bMlPtr (by simp)).2.1
  -- `*ipPtr = ip;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr := ev_loc_of_getElem? hL (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl hipPtr_v
  have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl hip_v
  obtain ⟨m1, hst1, hmod1, hldIp1, hwf1⟩ :=
    store_ptr_cell (v := .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfter))) hwf (validAccess_of_pk hK hvaIp0)
  have hK1 := pk_link hK hmod1
  have hL1 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m1 vs :=
    (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact Or.inl h
  have hHist1 := hmod1.bytesIn hwf hHist (fun _ _ _ ⟨hEq, _, _⟩ => hneIpDst hEq.symm)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bIpPtr Ptrofs.zero hev_ipPtr) hev_ip rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst1)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `*opPtr = base + pos;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl hopPtr_v
  have hev_base1 := ev_loc_of_getElem? hL1 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl hbase_v
  have hev_pos1 := ev_loc_of_getElem? hL1 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v
  have hev_opVal1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + (mid ++ lits).length))) := by
    refine ev_binop hev_base1 hev_pos1 ?_
    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowPrefixOff a.x)
      (u := a.x.prefixBytes.length + (mid ++ lits).length) (by omega) m1
    have heq : (lowPrefixOff a.x : Int) + ((a.x.prefixBytes.length + (mid ++ lits).length : Nat) : Int) =
        ((a.x.dstOff + (mid ++ lits).length : Nat) : Int) := by dsimp only [lowPrefixOff]; omega
    rwa [heq] at h
  obtain ⟨m2, hst2, hmod2, hldOp2, hwf2⟩ :=
    store_ptr_cell (v := .Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + (mid ++ lits).length))) hwf1 (validAccess_of_pk hK1 hvaOp0)
  have hK2 := pk_link hK1 hmod2
  have hL2 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m2 vs :=
    (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact h; exact Or.inr (Or.inl h)
  have hHist2 := hmod2.bytesIn hwf1 hHist1 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
  have hldIp2 := hmod2.load hwf1 hldIp1 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOp hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr1) hev_opVal1 rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst2)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `*offsetPtr = offset;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_offPtr2 := ev_loc_of_getElem? hL2 (x := 25745302303601624) (ty := T40) (by decide) rfl rfl rfl rfl rfl hoffPtr_v
  have hev_off2 := ev_loc_of_getElem? hL2 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v
  obtain ⟨m3, hst3, hmod3, hldOff3, hwf3⟩ :=
    store_ptr_cell (ch := .Mint64) (v := .Vlong (Wrd.repr 64 offset)) hwf2 (validAccess_of_pk hK2 hvaOff0)
  have hK3 := pk_link hK2 hmod3
  have hL3 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m3 vs :=
    (loc_modifies hL2 hmod3.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact h; exact Or.inr (Or.inr (Or.inl h))
  have hHist3 := hmod3.bytesIn hwf2 hHist2 (fun _ _ _ ⟨hEq, _, _⟩ => hneOffDst hEq.symm)
  have hldIp3 := hmod3.load hwf2 hldIp2 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOff hEq)
  have hldOp3 := hmod3.load hwf2 hldOp2 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpOff hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T8 a.bOffPtr Ptrofs.zero hev_offPtr2) hev_off2 rfl
    (AssignLoc.assign_loc_value _ .Mint64 _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst3)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `*mlPtr = ml;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_mlPtr3 := ev_loc_of_getElem? hL3 (x := 1534539094) (ty := T40) (by decide) rfl rfl rfl rfl rfl hmlPtr_v
  have hev_ml3 := ev_loc_of_getElem? hL3 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v
  obtain ⟨m4, hst4, hmod4, hldMl4, hwf4⟩ :=
    store_ptr_cell (ch := .Mint64) (v := .Vlong (Wrd.repr 64 ml)) hwf3 (validAccess_of_pk hK3 hvaMl0)
  have hK4 := pk_link hK3 hmod4
  have hL4 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (fastLoopNoDictModif a) m4 vs :=
    (loc_modifies hL3 hmod4.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun _ _ h => by rcases h with h | h; exact h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hHist4 := hmod4.bytesIn hwf3 hHist3 (fun _ _ _ ⟨hEq, _, _⟩ => hneMlDst hEq.symm)
  have hldIp4 := hmod4.load hwf3 hldIp3 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpMl hEq)
  have hldOp4 := hmod4.load hwf3 hldOp3 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpMl hEq)
  have hldOff4 := hmod4.load hwf3 hldOff3 (fun _ _ _ ⟨hEq, _, _⟩ => hneOffMl hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T8 a.bMlPtr Ptrofs.zero hev_mlPtr3) hev_ml3 rfl
    (AssignLoc.assign_loc_value _ .Mint64 _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst4)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- `return 2;`
  refine wp_det det_return_some ?_
  apply wp_ret_loc' hL4 hk rfl
  intro m' hu' hu''
  have hmod' := ret_modif hL4 hK4 hu' hu''
  have hlink' := ret_link hwf4 hu''
  refine ⟨rfl, hmod', Or.inr (Or.inr ⟨rfl, ipBefore, ipAfter, mid, lits, offset, ml,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hoff_le, hSteps, hStep,
    hlink'.bytesIn hwf4 hHist4 (fun _ _ _ => Or.inl hbDst_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using
      hlink'.load hwf4 hldIp4 (fun _ _ _ => Or.inl hbIp_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using
      hlink'.load hwf4 hldOp4 (fun _ _ _ => Or.inl hbOp_lt),
    by simpa [Val.loadResult] using hlink'.load hwf4 hldOff4 (fun _ _ _ => Or.inl hbOff_lt),
    by simpa [Val.loadResult] using hlink'.load hwf4 hldMl4 (fun _ _ _ => Or.inl hbMl_lt)⟩)⟩

/-! ## Sub-statement 1: `LZ4_copyMatchFast` tail of `sFastNoDictLoopBody` -/

/-- Tail of `sFastNoDictLoopBody` after `if (ml != 15) ... else ...`:
    `assert(pos + ml < oendPos - 64); { opLocal = base + pos; LZ4_copyMatchFast(...); } pos += ml;` -/
private abbrev sFastNoDictTail : Statement := dropSeq 8 sFastNoDictLoopBody

theorem fastNoDictTail_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : FastLoopNoDictValid m₀ a)
    (k : Cont) (N : Nat) (_hk : callCont k = .Kstop)
    (hCont : Conts (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_noDict e k N
      (FastNoDictEndInv a e m₀) (FastNoDictExitInv a e m₀) (FastNoDictEndInv a e m₀)) :
    ∀ {m : Mem} {ipBefore ipAfter : Nat} {mid lits : List UInt8} {offset ml : Nat} {vs : List (Option Val)},
      ipAfter < a.x.srcBytes.length →
      4 ≤ ml →
      a.x.prefixBytes.length + (mid ++ lits).length + ml < a.fastOendPos →
      offset < 65536 →
      offset ≤ (a.x.prefixBytes ++ mid ++ lits).length →
      Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipBefore mid →
      Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid ipAfter
        (mid ++ lits ++ applyMatch (a.x.prefixBytes ++ mid ++ lits) offset ml) →
      BytesIn m a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ mid ++ lits) →
      BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes →
      Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true →
      Lz4Consts m → PermsGe (fun _ _ => True) m₀ m → Mem.Wf m → m₀.nextblock + 28 ≤ m.nextblock →
      Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m vs →
      (∀ i v, i < 16 →
        (frameFastNoDict a (some (a.x.srcOff + ipAfter))
          (some (a.x.prefixBytes.length + (mid ++ lits).length)))[i]? = some (some v) →
        vs[i]? = some (some v)) →
      vs[18]? = some (some (.Vlong (Wrd.repr 64 offset))) →
      vs[19]? = some (some (.Vlong (Wrd.repr 64 ml))) →
      WpA (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) N E0
        (.State fn_LZ4_decompress_fastloop_noDict sFastNoDictTail k e m) := by
  intro m ipBefore ipAfter mid lits offset ml vs
    hip_lt hml4 hpos_ml_lt hoff_lt hoff_le hSteps hStep hHist hSrc hW hConsts hK hwf hnext
    hL hsub hoff_v hml_v j hj
  rcases hValid with ⟨hValid0, hsrcPos, houtPos, _, _, hfo_le, _⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, hsrc_hi, _, _, hpre_le, _, hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid0
  have hwf₀ := hL.wf₀
  mem_blocks hwf₀
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (by omega)).2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  let posCur := a.x.prefixBytes.length + curOut.length
  let opCur := a.x.dstOff + curOut.length
  let lowOff := lowPrefixOff a.x
  have hcur_le : curOut.length + ml + 64 ≤ outCap a.x := by dsimp only [curOut]; omega
  have hHist' : BytesIn m a.x.bDst lowOff (a.x.prefixBytes ++ curOut) := by
    simpa [curOut, lowOff, List.append_assoc] using hHist
  have hhist_len : (a.x.prefixBytes ++ curOut).length = posCur := by simp [posCur]
  have hoff_le_pos : offset ≤ posCur := by simpa [curOut, List.append_assoc, hhist_len] using hoff_le
  have hoff_le_op : offset ≤ opCur := by dsimp only [opCur, posCur] at hoff_le_pos ⊢; omega
  -- `assert(pos + ml < oendPos - 64);` -> `((void)0)`
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- `{ BYTE* const opLocal = base + pos; LZ4_copyMatchFast(opLocal, opLocal - offset, opLocal + ml, offset); }`
  refine wp_det det_seq (wp_det det_seq (wp_det det_do ?_))
  have hbase_v : vs[12]? = some (some (.Vptr a.x.bDst (Ptrofs.repr lowOff))) := hsub 12 _ (by omega) rfl
  have hpos_v : vs[13]? = some (some (.Vlong (Wrd.repr 64 posCur))) := hsub 13 _ (by omega) rfl
  have hev_base := ev_loc_of_getElem? hL (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl hbase_v
  have hev_pos := ev_loc_of_getElem? hL (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v
  have hev_opLocal : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr opCur)) := by
    refine ev_binop hev_base hev_pos ?_
    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowOff) (u := posCur) (by omega) m
    have heq : (lowOff : Int) + (posCur : Int) = (opCur : Int) := by
      dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL (x := 1206675883119801944) (by decide) rfl rfl rfl rfl
    hev_opLocal rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 := Mem.wf_store_of_success hwf hst1
  have hK1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 28 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 := consts_of_local_store hwf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 := hlink1.bytesIn hwf hHist' fun _ _ _ => hbDst_lt
  have hW1 := hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
  -- Call `LZ4_copyMatchFast(opLocal, opLocal - offset, opLocal + ml, offset)`
  let prefSlice := (a.x.prefixBytes ++ curOut).drop (posCur - offset)
  have hpref_len : prefSlice.length = offset := by
    simp only [prefSlice, List.length_drop, hhist_len]; omega
  have hpref_in : BytesIn m1 a.x.bDst ((opCur - offset : Nat) : Int) prefSlice := by
    have hw := bytesIn_window hHist1 (posCur - offset) offset (by rw [hhist_len]; omega)
    have htake : ((a.x.prefixBytes ++ curOut).drop (posCur - offset)).take offset = prefSlice := by
      simp only [prefSlice]
      exact List.take_of_length_le (by simp [hhist_len]; omega)
    rw [htake] at hw
    have hoff : (lowOff : Int) + ((posCur - offset : Nat) : Int) = ((opCur - offset : Nat) : Int) := by
      dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
    rwa [hoff] at hw
  have hW_cmf : Mem.rangePerm m1 a.x.bDst opCur (opCur + ml + 64) .Cur .Writable = true :=
    rangePerm_sub hW1 (by dsimp only [opCur]; omega) (by dsimp only [opCur]; omega)
  have hw_cmf : Mem.weakValidPointer m1 a.x.bDst (opCur + ml + 64) = true :=
    weakValid_of_rangePerm_le hW1 (by dsimp only [opCur]; omega) (by dsimp only [opCur]; omega) (by omega)
  have hml_v1 : (vs.set 27 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[19]? =
      some (some (.Vlong (Wrd.repr 64 ml))) := by rw [List.getElem?_set_ne (by decide)]; exact hml_v
  have hoff_v1 : (vs.set 27 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[18]? =
      some (some (.Vlong (Wrd.repr 64 offset))) := by rw [List.getElem?_set_ne (by decide)]; exact hoff_v
  have hopL_v1 : (vs.set 27 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[27]? =
      some (some (.Vptr a.x.bDst (Ptrofs.repr opCur))) :=
    List.getElem?_set_self (by rw [hL.frame.len]; decide)
  have hev_cmf_fn : Cstrategy.EvalSimpleRvalue ge e m1
      (.Evalof (.Evar 7403087335746665888530914889583 T34) T34)
      (.Vptr LZ4_copyMatchFast_blk Ptrofs.zero) :=
    ev_ref (lv_global (hL1.get_none (by decide)) symb_LZ4_copyMatchFast) rfl rfl rfl
  have hev_opL1 := ev_loc_of_getElem? hL1 (x := 1206675883119801944) (ty := T3) (by decide) rfl rfl rfl rfl rfl hopL_v1
  have hev_off1 := ev_loc_of_getElem? hL1 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v1
  have hev_ml1 := ev_loc_of_getElem? hL1 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v1
  have hev_match1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Evalof (.Evar 1206675883119801944 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset : Nat) : Int))) := by
    refine ev_binop hev_opL1 hev_off1 ?_
    have h := semSub_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := offset) (by omega) m1
    have heq : (opCur : Int) - (offset : Int) = ((opCur - offset : Nat) : Int) := by
      dsimp only [opCur]; omega
    rwa [heq] at h
  have hev_end1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Oadd (.Evalof (.Evar 1206675883119801944 T3) T3) (.Evalof (.Evar 5462 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr ((opCur + ml : Nat) : Int))) := by
    refine ev_binop hev_opL1 hev_ml1 ?_
    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := ml) (by omega) m1
    have heq : (opCur : Int) + (ml : Int) = ((opCur + ml : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_copyMatchFast) (sp := copyMatchFastSpec)
    (C := id) rfl rfl hev_cmf_fn
    (evl_cons hev_opL1 rfl (evl_cons hev_match1 rfl (evl_cons hev_end1 rfl (evl_cons hev_off1 rfl evl_nil))))
    (findFunct_ptr fptr_LZ4_copyMatchFast) rfl (LZ4_copyMatchFast_ok S hS hC) ?_
  refine ⟨⟨a.x.bDst, opCur, ml, offset, prefSlice⟩, ?_, ?_⟩
  · dsimp only [copyMatchFastSpec]
    exact ⟨rfl, hConsts1, hbInc, hbDec, hbRvl, hoff_le_op, hoff_lt, by omega,
      hpref_len, fun _ => hpref_in, hW_cmf, hw_cmf, by dsimp only [opCur]; omega⟩
  · intro t2 v2 m2 hpost2 _
    apply wp_mem_wf; intro hwf2
    dsimp only [copyMatchFastSpec] at hpost2
    rcases hpost2 with ⟨rfl, rfl, hcop2, hmod2⟩
    have hwr_b : copyMatchFastWritten opCur ml offset ≤ ml + 64 :=
      (copyMatchFastWritten_bounds opCur ml offset).2
    have hhi_le : ((opCur : Int) + (copyMatchFastWritten opCur ml offset : Int)) ≤
        ((a.x.dstOff + outCap a.x : Nat) : Int) := by
      have : opCur + ml + 64 ≤ a.x.dstOff + outCap a.x := by dsimp only [opCur]; omega
      omega
    have hL2 := loc_modif_outFootprint_noDict hL1 hbDst_lt (by dsimp only [opCur]; omega) hhi_le hmod2
    have hK2 := pk_link hK1 hmod2
    have hnext2 : m₀.nextblock + 28 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
    have hConsts2 := consts_of_modif_dst hwf1 hConsts1 hmod2 hbInc hbDec hbRvl
    have hSrc2 : BytesIn m2 a.x.bSrc a.x.srcOff a.x.srcBytes :=
      hmod2.bytesIn hwf1 hSrc1 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
        rcases hdisj hsrcPos houtPos with hne | hle | hge
        · exact hne hEq
        · dsimp only [opCur] at h1; omega
        · rw [← hcap_eq] at hge; dsimp only [opCur] at h2; omega
    have hW2 : Mem.rangePerm m2 a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true :=
      hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    have hHist_pre2 : BytesIn m2 a.x.bDst lowOff (a.x.prefixBytes ++ curOut) :=
      hmod2.bytesIn hwf1 hHist1 fun o ho1 ho2 ⟨_, h1, _⟩ => by
        rw [hhist_len] at ho2; dsimp only [lowOff, lowPrefixOff, posCur, opCur] at h1 ho2; omega
    have hmatch_eq :
        (if offset = 0 then List.replicate ml 0 else copyMatchOut prefSlice ml) =
          applyMatch (a.x.prefixBytes ++ curOut) offset ml := by
      unfold applyMatch
      by_cases h0 : offset = 0
      · simp [h0]
      · simp [h0, prefSlice, hhist_len]
    have hcop2' : BytesIn m2 a.x.bDst opCur (applyMatch (a.x.prefixBytes ++ curOut) offset ml) := by
      simpa [hmatch_eq] using hcop2
    have hHist2 : BytesIn m2 a.x.bDst lowOff
        (a.x.prefixBytes ++ (curOut ++ applyMatch (a.x.prefixBytes ++ curOut) offset ml)) :=
      bytesIn_prefix_extend hpre_le hHist_pre2 hcop2'
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
    -- `pos += ml;`
    have hpos_v2 : (vs.set 27 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[13]? =
        some (some (.Vlong (Wrd.repr 64 posCur))) := by
      rw [List.getElem?_set_ne (by decide)]; exact hpos_v
    have hev_ml2 := ev_loc_of_getElem? hL2 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v1
    have hadd_pos : semBinaryOperation ge.genvCenv .Oadd
        (.Vlong (Wrd.repr 64 posCur)) T8 (.Vlong (Wrd.repr 64 ml)) T8 m2 =
        some (.Vlong (Wrd.repr 64 (posCur + ml : Nat))) := sem_u64_add ge.genvCenv m2
    refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 378393) (by decide) rfl rfl rfl rfl
      hpos_v2 hev_ml2 hadd_pos rfl fun m3 hL3 hst3 => ?_
    have hlink3 := local_store_link hst3
    have hwf3 := Mem.wf_store_of_success hwf2 hst3
    have hK3 := pk_link hK2 hlink3
    have hnext3 : m₀.nextblock + 28 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
    have hConsts3 := consts_of_local_store hwf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
    have hSrc3 := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
    have hHist3 := hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
    have hW3 := hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
    refine wp_det det_val_do ?_
    let newOut := curOut ++ applyMatch (a.x.prefixBytes ++ curOut) offset ml
    have hnewOut_len : newOut.length = curOut.length + ml := by
      have : (applyMatch (a.x.prefixBytes ++ curOut) offset ml).length = ml :=
        applyMatch_length (by simpa [curOut, List.append_assoc] using hoff_le)
      simp [newOut, this]
    have hSteps' : Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipAfter newOut := by
      refine Lz4Steps.step hSteps ?_
      simpa [newOut, curOut, List.append_assoc] using hStep
    have hL_end : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m3
        (frameFastNoDict a (some (a.x.srcOff + ipAfter)) (some (a.x.prefixBytes.length + newOut.length))) := by
      refine loc_frameFastNoDict_drop hL3 fun i v hi hv => ?_
      change ((vs.set 27 _).set 13 _)[i]? = some (some v)
      by_cases hi13 : i = 13
      · subst hi13
        rw [List.getElem?_set_self (by rw [List.length_set, hL.frame.len]; decide)]
        have hpos_eq : posCur + ml = a.x.prefixBytes.length + newOut.length := by
          dsimp only [posCur]; omega
        dsimp only [frameFastNoDict] at hv
        cases hv
        simp [Val.loadResult, hpos_eq]
      · rw [List.getElem?_set_ne (fun h => hi13 h.symm),
            List.getElem?_set_ne (by omega)]
        exact hsub i v hi (by
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => exact hv
          | 13 => exact absurd rfl hi13
          | _ + 16 => omega)
    exact hCont.normal E0 m3
      ⟨rfl, ipAfter, newOut,
        ⟨by omega, by omega, hSteps', hHist3, hSrc3, hW3, hConsts3, hK3, hwf3, hnext3⟩,
        hip_lt, hL_end⟩ j hj

/-! ## Sub-statement 2: After offset check (`if (offset > pos) return -3; ml = token & 15; ...`) -/

private abbrev sFastNoDictAfterOffset : Statement := dropSeq 5 sFastNoDictLoopBody

theorem fastNoDictAfterOffset_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : FastLoopNoDictValid m₀ a)
    (k : Cont) (N : Nat) (hk : callCont k = .Kstop)
    (hCont : Conts (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_noDict e k N
      (FastNoDictEndInv a e m₀) (FastNoDictExitInv a e m₀) (FastNoDictEndInv a e m₀)) :
    ∀ {m : Mem} {ipBefore ipAfterOff : Nat} {tok b0 b1 : UInt8}
      {ll ipAfterLL : Nat} {mid lits : List UInt8} {vs : List (Option Val)},
      ipBefore < a.x.srcBytes.length →
      a.x.srcBytes[ipBefore]? = some tok →
      DecodeLen a.x.srcBytes (tok.toNat / 16) (ipBefore + 1) ll ipAfterLL →
      ipAfterOff = ipAfterLL + ll + 2 →
      ipAfterOff + 6 ≤ a.x.srcBytes.length →
      a.x.srcBytes[ipAfterLL + ll]? = some b0 →
      a.x.srcBytes[ipAfterLL + ll + 1]? = some b1 →
      lits = (a.x.srcBytes.drop ipAfterLL).take ll →
      (mid ++ lits).length + 50 ≤ outCap a.x →
      Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipBefore mid →
      BytesIn m a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ mid ++ lits) →
      BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes →
      Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true →
      Lz4Consts m → PermsGe (fun _ _ => True) m₀ m → Mem.Wf m → m₀.nextblock + 28 ≤ m.nextblock →
      Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m vs →
      (∀ i v, i < 16 →
        (frameFastNoDict a (some (a.x.srcOff + ipAfterOff))
          (some (a.x.prefixBytes.length + (mid ++ lits).length)))[i]? = some (some v) →
        vs[i]? = some (some v)) →
      vs[16]? = some (some (.Vint (Wrd.repr 32 tok.toNat))) →
      vs[18]? = some (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1)))) →
      WpA (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) N E0
        (.State fn_LZ4_decompress_fastloop_noDict sFastNoDictAfterOffset k e m) := by
  intro m ipBefore ipAfterOff tok b0 b1 ll ipAfterLL mid lits vs
    hipBefore htok hdecLL hipOff_eq hipOff6 hb0 hb1 hlits_eq hcur50 hSteps
    hHist hSrc hW hConsts hK hwf hnext hL hsub htok_v hoff_v j hj
  rcases hValid with ⟨hValid0, hsrcPos, houtPos, hsrc23, hout64, hfo_le, hValidRest⟩
  have hValidFull : FastLoopNoDictValid m₀ a := ⟨hValid0, hsrcPos, houtPos, hsrc23, hout64, hfo_le, hValidRest⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, hsrc_hi, _, _, hpre_le, _, hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid0
  have hwf₀ := hL.wf₀
  mem_blocks hwf₀
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (by omega)).2
  have hsrc_end : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  let posCur := a.x.prefixBytes.length + curOut.length
  let opCur := a.x.dstOff + curOut.length
  let lowOff := lowPrefixOff a.x
  let offset := readLE16Nat b0 b1
  have hoff_lt : offset < 65536 := by
    unfold offset readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
  have hpos_lt64 : posCur < 2 ^ 64 := by
    have : curOut.length ≤ outCap a.x := by dsimp only [curOut]; omega
    dsimp only [posCur]; omega
  have hHist' : BytesIn m a.x.bDst lowOff (a.x.prefixBytes ++ curOut) := by
    simpa [curOut, lowOff, List.append_assoc] using hHist
  have hhist_len : (a.x.prefixBytes ++ curOut).length = posCur := by simp [posCur]
  have hpos_v : vs[13]? = some (some (.Vlong (Wrd.repr 64 posCur))) := hsub 13 _ (by omega) rfl
  -- Step 5: `if (unlikely(offset > pos)) return -3;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_off := ev_loc_of_getElem? hL (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v
  have hev_pos := ev_loc_of_getElem? hL (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v
  have hev_oob : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One (.Ebinop .Ogt (.Evalof (.Evar 100100273112 T8) T8) (.Evalof (.Evar 378393 T8) T8) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (posCur < offset))) :=
    ev_binop (ev_binop hev_off hev_pos (semGt_u64 ge.genvCenv (by omega) hpos_lt64 m))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_oob) ?_
  by_cases hoob : posCur < offset
  · refine wp_det (det_val_if (b := true) (by simp [hoob]; rfl)) ?_
    exact fastNoDict_ret_err hk (Or.inr rfl) (by decide) hK hL
  · have hoff_le : offset ≤ posCur := by omega
    have hoff_le_hist : offset ≤ (a.x.prefixBytes ++ mid ++ lits).length := by
      simpa [curOut, List.append_assoc, hhist_len] using hoff_le
    refine wp_det (det_val_if (b := false) (by simp [hoob]; rfl)) (wp_det det_skip_seq ?_)
    -- Step 6: `ml = token & 15;` (slot 19)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_tok := ev_loc_of_getElem? hL (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl htok_v
    have hev_15 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
    have hev_ml0 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oand (.Evalof (.Evar 1463371293 T0) T0)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
        (.Vint (Wrd.repr 32 (tok.toNat % 16))) :=
      ev_binop hev_tok hev_15 (sem_and15_u32 ge.genvCenv tok m)
    have hml0_lt : tok.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
    refine wp_set_loc_at' (C := id) rfl hL (x := 5462) (by decide) rfl rfl rfl rfl
      hev_ml0 (semCast_u32_to_u64 (tok.toNat % 16) (by omega) m) rfl fun m1 hL1 hst1 => ?_
    have hlink1 := local_store_link hst1
    have hwf1 := Mem.wf_store_of_success hwf hst1
    have hK1 := pk_link hK hlink1
    have hnext1 : m₀.nextblock + 28 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
    have hConsts1 := consts_of_local_store hwf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
    have hSrc1 := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
    have hHist1 := hlink1.bytesIn hwf hHist' fun _ _ _ => hbDst_lt
    have hW1 := hlink1.rangePerm hwf hW fun _ _ _ => trivial
    have hsub1 : ∀ i v, i < 16 →
        (frameFastNoDict a (some (a.x.srcOff + ipAfterOff)) (some posCur))[i]? = some (some v) →
        (vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16)))))[i]? = some (some v) := fun i v hi hv => by
      rw [List.getElem?_set_ne (by omega)]; exact hsub i v hi hv
    have hoff_v1 : (vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16)))))[18]? =
        some (some (.Vlong (Wrd.repr 64 offset))) := by
      rw [List.getElem?_set_ne (by decide)]; exact hoff_v
    have hml_v1 : (vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16)))))[19]? =
        some (some (.Vlong (Wrd.repr 64 (tok.toNat % 16)))) :=
      List.getElem?_set_self (by rw [hL.frame.len]; decide)
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Step 7: `if (likely(ml != 15)) { ... } else { ... }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_ml1 := ev_loc_of_getElem? hL1 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v1
    have hev_15_1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
    have hev_ml_ne15 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .One (.Ebinop .One (.Evalof (.Evar 5462 T8) T8)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (tok.toNat % 16 ≠ 15))) :=
      ev_binop (ev_binop hev_ml1 hev_15_1 (sem_u64_ne_u32 ge.genvCenv (a := tok.toNat % 16) (u := 15) (by omega) (by omega) m1))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ml_ne15) ?_
    by_cases hml15 : tok.toNat % 16 = 15
    · -- Branch `else`: `ml == 15`
      refine wp_det (det_val_if (b := false) (by simp [hml15]; rfl)) ?_
      -- `unsigned const s = *ip++;` (slot 23 = id 92)
      refine wp_det det_seq ?_
      have hip_v1 : (vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16)))))[9]? =
          some (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterOff)))) := hsub1 9 _ (by omega) rfl
      refine step_read_byte_noDict (tokVar := 92) rfl hL1 hwf1 hbSrc_lt hSrc1 (by omega) hsrc_end
        hip_v1 (by decide) rfl rfl fun m2 m3 hst2 hst3 hL3 => ?_
      have hlink23 := link_comp (local_store_link hst2) (local_store_link hst3)
      have hwf2 := Mem.wf_store_of_success hwf1 hst2
      have hwf3 := Mem.wf_store_of_success hwf2 hst3
      have hK3 := pk_link hK1 hlink23
      have hnext2 : m₀.nextblock + 28 ≤ m2.nextblock := Nat.le_trans hnext1 (local_store_link hst2).unch.nextblock
      have hnext3 : m₀.nextblock + 28 ≤ m3.nextblock := Nat.le_trans hnext2 (local_store_link hst3).unch.nextblock
      have hConsts2 := consts_of_local_store hwf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
      have hConsts3 := consts_of_local_store hwf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
      have hSrc3 := hlink23.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
      have hHist3 := hlink23.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
      have hW3 := hlink23.rangePerm hwf1 hW1 fun _ _ _ => trivial
      let sByte := a.x.srcBytes[ipAfterOff]'(by omega)
      have hs_lt : sByte.toNat < 256 := sByte.toNat_lt
      refine wp_det det_skip_seq (wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_)))
      -- `ml = 15 + 4 + s;` (slot 19)
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_s3 := ev_loc_of_getElem? hL3 (x := 92) (ty := T0) (by decide) rfl rfl rfl rfl rfl
        (List.getElem?_set_self (by simp [hL.frame.len]; decide))
      have hev_19_s : Cstrategy.EvalSimpleRvalue ge e m3
          (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Evalof (.Evar 92 T0) T0) T0)
          (.Vint (Wrd.repr 32 (19 + sByte.toNat : Nat))) :=
        ev_binop (ev_binop (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
          (.esr_val _ _) rfl) hev_s3 (sem_u32_add_u32 ge.genvCenv m3)
      refine wp_set_loc_at' (C := id) rfl hL3 (x := 5462) (by decide) rfl rfl rfl rfl
        hev_19_s (semCast_u32_to_u64 (19 + sByte.toNat) (by omega) m3) rfl fun m4 hL4 hst4 => ?_
      have hlink4 := local_store_link hst4
      have hwf4 := Mem.wf_store_of_success hwf3 hst4
      have hK4 := pk_link hK3 hlink4
      have hnext4 : m₀.nextblock + 28 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
      have hConsts4 := consts_of_local_store hwf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
      have hSrc4 := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
      have hHist4 := hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
      have hW4 := hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
      let vs4 : List (Option Val) :=
        (((vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16))))).set 9
          (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterOff + 1)))))).set 23
          (some (.Vint (Wrd.repr 32 sByte.toNat)))).set 19
          (some (.Vlong (Wrd.repr 64 (19 + sByte.toNat))))
      have hsub4 : ∀ i v, i < 16 →
          (frameFastNoDict a (some (a.x.srcOff + (ipAfterOff + 1))) (some posCur))[i]? = some (some v) →
          vs4[i]? = some (some v) := fun i v hi hv => by
        dsimp only [vs4]
        by_cases hi9 : i = 9
        · subst hi9
          rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_set_self (by simp [hL.frame.len]; decide)]
          exact hv
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (fun h => hi9 h.symm)]
          exact hsub1 i v hi (by
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 => exact hv
            | 9 => exact absurd rfl hi9
            | _ + 16 => omega)
      have hs_v4 : vs4[23]? = some (some (.Vint (Wrd.repr 32 sByte.toNat))) := by
        dsimp only [vs4]; rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp [hL.frame.len]; decide)]
      have hoff_v4 : vs4[18]? = some (some (.Vlong (Wrd.repr 64 offset))) := by
        dsimp only [vs4]
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
            List.getElem?_set_ne (by decide)]; exact hoff_v1
      have hml_v4 : vs4[19]? = some (some (.Vlong (Wrd.repr 64 (19 + sByte.toNat)))) := by
        dsimp only [vs4]; exact List.getElem?_set_self (by simp [hL.frame.len]; decide)
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- Common continuation after `if (s != 255) ... else ...`:
      -- checks `if ((pos >= fastOendPos) || (ml >= fastOendPos - pos)) { writeOut; return 2; }` then tail!
      have hAfterS : ∀ (m5 : Mem) (ipFinal mlFinal : Nat) (vs5 : List (Option Val)),
          ipFinal < a.x.srcBytes.length →
          4 ≤ mlFinal →
          mlFinal + 12 < 2 ^ 64 →
          DecodeLen a.x.srcBytes (tok.toNat % 16) ipAfterOff (mlFinal - 4) ipFinal →
          BytesIn m5 a.x.bDst lowOff (a.x.prefixBytes ++ curOut) →
          BytesIn m5 a.x.bSrc a.x.srcOff a.x.srcBytes →
          Mem.rangePerm m5 a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true →
          Lz4Consts m5 → PermsGe (fun _ _ => True) m₀ m5 → Mem.Wf m5 → m₀.nextblock + 28 ≤ m5.nextblock →
          Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m5 vs5 →
          (∀ i v, i < 16 →
            (frameFastNoDict a (some (a.x.srcOff + ipFinal)) (some posCur))[i]? = some (some v) →
            vs5[i]? = some (some v)) →
          vs5[18]? = some (some (.Vlong (Wrd.repr 64 offset))) →
          vs5[19]? = some (some (.Vlong (Wrd.repr 64 mlFinal))) →
          Wp (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) j E0
            (.State fn_LZ4_decompress_fastloop_noDict
              (.Sifthenelse
                (.Eseqor
                  (.Ebinop .Oge (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17)
                  (.Ebinop .Oge (.Evalof (.Evar 5462 T8) T8)
                    (.Ebinop .Osub (.Evalof (.Evar 106515537982901305999 T8) T8) (.Evalof (.Evar 378393 T8) T8) T8) T17) T17)
                (.Ssequence
                  (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539346 T37) T37) T3) (.Evalof (.Evar 5714 T3) T3) T3))
                  (.Ssequence
                    (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3)
                      (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3) T3))
                    (.Ssequence
                      (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 25745302303601624 T40) T40) T8) (.Evalof (.Evar 100100273112 T8) T8) T8))
                      (.Ssequence
                        (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539094 T40) T40) T8) (.Evalof (.Evar 5462 T8) T8) T8))
                        (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 2)) T17)))))))
                .Sskip)
              (.Kseq sFastNoDictTail k) e m5) := by
        intro m5 ipFinal mlFinal vs5 hipF hmlF4 hmlF_b hdecML hHist5 hSrc5 hW5 hConsts5 hK5 hwf5 hnext5
          hL5 hsub5 hoff_v5 hml_v5
        have hStepF : Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid ipFinal
            (mid ++ lits ++ applyMatch (a.x.prefixBytes ++ mid ++ lits) offset mlFinal) :=
          ⟨tok, ll, ipAfterLL, b0, b1, mlFinal, ipFinal,
            hipBefore, htok, hdecLL, by omega, hb0, hb1,
            by simpa [hipOff_eq] using hdecML, hmlF4, by omega,
            by simpa [hlits_eq, offset] using hoff_le_hist, rfl, by simp [hlits_eq, offset]⟩
        have hpos_v5 : vs5[13]? = some (some (.Vlong (Wrd.repr 64 posCur))) := hsub5 13 _ (by omega) rfl
        have hfo_v5 : vs5[14]? = some (some (.Vlong (Wrd.repr 64 a.fastOendPos))) := hsub5 14 _ (by omega) rfl
        have hev_pos5 := ev_loc_of_getElem? hL5 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v5
        have hev_fo5 := ev_loc_of_getElem? hL5 (x := 106515537982901305999) (ty := T8) (by decide) rfl rfl rfl rfl rfl hfo_v5
        have hev_ml5 := ev_loc_of_getElem? hL5 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v5
        refine wp_det det_if ?_
        have hev_lhs : Cstrategy.EvalSimpleRvalue ge e m5
            (.Ebinop .Oge (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17)
            (Val.ofBool (decide (a.fastOendPos ≤ posCur))) :=
          ev_binop hev_pos5 hev_fo5 (semGe_u64 ge.genvCenv hpos_lt64 (by omega) m5)
        by_cases hge_fo : a.fastOendPos ≤ posCur
        · refine wp_seqor_at (C := id) rfl hev_lhs (b := true) (by simp [hge_fo]; rfl) ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          exact fastNoDict_ret_safeMatch (by simpa [callCont] using hk) hValidFull hipF (by omega)
            hmlF4 hmlF_b hoff_lt hoff_le_hist hSteps hStepF
            (by simpa [curOut, lowOff, List.append_assoc] using hHist5) hK5 hwf5 hL5
            (hsub5 0 _ (by omega) rfl) (hsub5 1 _ (by omega) rfl)
            (hsub5 7 _ (by omega) rfl) (hsub5 8 _ (by omega) rfl)
            (hsub5 9 _ (by omega) rfl) (hsub5 12 _ (by omega) rfl)
            hpos_v5 hoff_v5 hml_v5
        · refine wp_seqor_at (C := id) rfl hev_lhs (b := false) (by simp [hge_fo]; rfl) ?_
          have hev_rhs : Cstrategy.EvalSimpleRvalue ge e m5
              (.Ebinop .Oge (.Evalof (.Evar 5462 T8) T8)
                (.Ebinop .Osub (.Evalof (.Evar 106515537982901305999 T8) T8) (.Evalof (.Evar 378393 T8) T8) T8) T17)
              (Val.ofBool (decide (a.fastOendPos - posCur ≤ mlFinal))) :=
            ev_binop hev_ml5 (ev_binop hev_fo5 hev_pos5 (sem_u64_sub ge.genvCenv (by omega) m5))
              (semGe_u64 ge.genvCenv (by omega) (by omega) m5)
          by_cases hml_ge : a.fastOendPos - posCur ≤ mlFinal
          · simp only [hml_ge, decide_true] at hev_rhs
            refine wp_paren_at (C := id) rfl hev_rhs rfl ?_
            refine wp_det (det_val_if (b := true) rfl) ?_
            exact fastNoDict_ret_safeMatch (by simpa [callCont] using hk) hValidFull hipF (by omega)
              hmlF4 hmlF_b hoff_lt hoff_le_hist hSteps hStepF
              (by simpa [curOut, lowOff, List.append_assoc] using hHist5) hK5 hwf5 hL5
              (hsub5 0 _ (by omega) rfl) (hsub5 1 _ (by omega) rfl)
              (hsub5 7 _ (by omega) rfl) (hsub5 8 _ (by omega) rfl)
              (hsub5 9 _ (by omega) rfl) (hsub5 12 _ (by omega) rfl)
              hpos_v5 hoff_v5 hml_v5
          · simp only [hml_ge, decide_false] at hev_rhs
            refine wp_paren_at (C := id) rfl hev_rhs rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
            exact fastNoDictTail_ok S hS hC a e m₀ hValidFull k N hk hCont
              hipF hmlF4 (by dsimp only [posCur, curOut] at hge_fo hml_ge ⊢; omega)
              hoff_lt hoff_le_hist hSteps hStepF
              (by simpa [curOut, lowOff, List.append_assoc] using hHist5) hSrc5 hW5
              hConsts5 hK5 hwf5 hnext5 hL5 hsub5 hoff_v5 hml_v5 j hj
      -- Now evaluate `if (likely(s != 255)) { ... } else { ... }`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_s4 := ev_loc_of_getElem? hL4 (x := 92) (ty := T0) (by decide) rfl rfl rfl rfl rfl hs_v4
      have hev_s_ne255 : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .One (.Ebinop .One (.Evalof (.Evar 92 T0) T0) (.Eval (.Vint (Wrd.repr 32 255)) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
          (Val.ofBool (decide (sByte.toNat ≠ 255))) :=
        ev_binop (ev_binop hev_s4 (.esr_val _ _) (sem_u32_ne_i32 ge.genvCenv (u := sByte.toNat) (k := 255) (by omega) (by omega) m4))
          (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m4)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_s_ne255) ?_
      by_cases hs255 : sByte.toNat = 255
      · -- `s == 255`: call `read_variable_length(&ip, iend - 6)`
        refine wp_det (det_val_if (b := false) (by simp [hs255]; rfl)) ?_
        refine wp_det det_seq (wp_det det_do ?_)
        have hip_v4 : vs4[9]? =
            some (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterOff + 1))))) :=
          hsub4 9 _ (by omega) rfl
        obtain ⟨hip_ld4, hip_va4⟩ := ip_cell_of_loc_noDict hL4 hip_v4
        have hiend_v4 : vs4[2]? =
            some (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + a.x.srcBytes.length)))) :=
          hsub4 2 _ (by omega) rfl
        have hev_rvl_fn : Cstrategy.EvalSimpleRvalue ge e m4
            (.Evalof (.Evar 1691798189863696612596647700043441051 T41) T41)
            (.Vptr read_variable_length_blk Ptrofs.zero) :=
          ev_ref (lv_global (hL4.get_none (by decide)) symb_read_variable_length) rfl rfl rfl
        have hev_aip4 : Cstrategy.EvalSimpleRvalue ge e m4 (.Eaddrof (.Evar 5714 T3) T37)
            (.Vptr (m₀.nextblock + 9) Ptrofs.zero) :=
          ev_addrof (lv_local (hL4.get (by decide) rfl rfl))
        have hev_iend4 := ev_loc_of_getElem? hL4 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl hiend_v4
        have hev_ilim4 : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
              (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
            (.Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length - 6 : Nat) : Int))) := by
          refine ev_binop hev_iend4 (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) ?_
          have h := semSub_T3_int ge.genvCenv (b := a.x.bSrc)
            (s := (a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) (d := 6)
            ⟨by omega, by omega⟩ m4
          have heq : ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) - 6 =
              ((a.x.srcOff + a.x.srcBytes.length - 6 : Nat) : Int) := by omega
          rwa [heq] at h
        let rvlLen := a.x.srcBytes.length - 6 - (ipAfterOff + 1)
        let rvlSlice := (a.x.srcBytes.drop (ipAfterOff + 1)).take rvlLen
        have hrvl_len : rvlSlice.length = rvlLen := by simp [rvlSlice, rvlLen]; omega
        have hrvl_in : BytesIn m4 a.x.bSrc ((a.x.srcOff + (ipAfterOff + 1) : Nat) : Int) rvlSlice := by
          have hw := bytesIn_window hSrc4 (ipAfterOff + 1) rvlLen (by dsimp only [rvlLen]; omega)
          have hoff : (a.x.srcOff : Int) + ((ipAfterOff + 1 : Nat) : Int) = ((a.x.srcOff + (ipAfterOff + 1) : Nat) : Int) := by omega
          rwa [hoff] at hw
        have hw_ip4 : Mem.weakValidPointer m4 a.x.bSrc ((a.x.srcOff + (ipAfterOff + 1) : Nat) : Int) = true :=
          weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega)
        have hw_ilim4 : Mem.weakValidPointer m4 a.x.bSrc ((a.x.srcOff + a.x.srcBytes.length - 6 : Nat) : Int) = true :=
          weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega)
        refine wp_call_ok (c := ctx S hS) (fd := fdC_read_variable_length) (sp := readVarLenSpecC)
          (C := fun r => .Eassign (.Evar 4534383727434 T8) r T8) rfl rfl hev_rvl_fn
          (evl_cons hev_aip4 rfl (evl_cons hev_ilim4 rfl evl_nil))
          (findFunct_ptr fptr_read_variable_length) rfl (read_variable_length_ok S hS) ?_
        refine ⟨⟨m₀.nextblock + 9, 0, a.x.bSrc, a.x.srcOff + (ipAfterOff + 1),
          a.x.srcOff + a.x.srcBytes.length - 6, rvlSlice⟩, ?_, ?_⟩
        · dsimp only [readVarLenSpecC]
          have hsrc_lt31 : a.x.srcBytes.length < 2 ^ 31 := by have := (hsrc_valid hsrcPos).1; omega
          exact ⟨rfl, hip_ld4, hip_va4, by bomega, by bomega, hConsts4.rvlErr,
            hrvl_in, by rw [hrvl_len]; dsimp only [rvlLen]; omega,
            hw_ip4, hw_ilim4, by omega, by omega, by omega,
            by rw [hrvl_len]; dsimp only [rvlLen, rvlErrorVal]; omega⟩
        · intro t5 v5 m5 hpost5 _
          apply wp_mem_wf; intro hwf5
          dsimp only [readVarLenSpecC] at hpost5
          rcases hpost5 with ⟨rfl, hmod5, hrvl_res⟩
          cases hsp : readVarLenSpec rvlSlice with
          | none =>
            rw [hsp] at hrvl_res
            rcases hrvl_res with ⟨rfl, _⟩
            have hK5 := pk_link hK4 hmod5
            have hL5 := loc_of_rvl_ip_noDict_none hL4 hmod5
            have hConsts5 : Lz4Consts m5 := by
              refine ⟨fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.inc32 i hi),
                fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.dec64 i hi),
                load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts4.rvlErr⟩
            refine wp_set_loc_at' (C := id) rfl hL5 (x := 4534383727434) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
            have hlink6 := local_store_link hst6
            have hK6 := pk_link hK5 hlink6
            have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hnext4 hmod5.unch.nextblock)) hst6
            refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_if ?_)))
            have haddl_v6 : ((vs4.set 9 none).set 26
                (some (.Vlong (Wrd.repr 64 rvlErrorVal))))[26]? = some (some (.Vlong (Wrd.repr 64 rvlErrorVal))) :=
              List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide)
            have hev_addl6 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl haddl_v6
            have hev_rvl6 : Cstrategy.EvalSimpleRvalue ge e m6
                (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
              ev_load (lv_global (hL6.get_none (by decide)) symb_rvl_error) rfl rfl rfl
                (by dsimp only [Mem.loadv]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
            refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
              (hev := ev_binop hev_addl6 hev_rvl6 rfl) ?_
            refine wp_det (det_val_if (b := true) rfl) ?_
            exact fastNoDict_ret_err (by simpa [callCont] using hk) (Or.inl rfl) (by decide) hK6 hL6
          | some p =>
            rcases p with ⟨addl, consumed⟩
            rw [hsp] at hrvl_res
            rcases hrvl_res with ⟨rfl, hldIp5⟩
            have hrb := readVarLenSpec_bounds hsp
            have hrvl_full : readVarLenSpec (a.x.srcBytes.drop (ipAfterOff + 1)) = some (addl, consumed) :=
              readVarLenSpec_of_take hsp
            have hsrc_lt31 : a.x.srcBytes.length < 2 ^ 31 := by have := (hsrc_valid hsrcPos).1; omega
            have haddl_small : addl ≤ 2 ^ 64 - 1 - 286 := by
              rw [hrvl_len] at hrb; dsimp only [rvlLen] at hrb; omega
            have hK5 := pk_link hK4 hmod5
            have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hmod5.unch.nextblock
            have hldIp5' : Mem.load .Mptr m5 (m₀.nextblock + 9) 0 =
                some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterOff + 1 + consumed)))) := by
              have heq : (a.x.srcOff : Int) + ((ipAfterOff : Int) + 1) + (consumed : Int) =
                  ((a.x.srcOff + (ipAfterOff + 1 + consumed) : Nat) : Int) := by omega
              simpa [heq] using hldIp5
            have hL5 := loc_of_rvl_ip_noDict hL4 hmod5 hldIp5'
            have hConsts5 : Lz4Consts m5 :=
              ⟨fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.inc32 i hi),
                fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.dec64 i hi),
                load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
                  (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts4.rvlErr⟩
            have hSrc5 := hmod5.bytesIn hwf4 hSrc4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
            have hHist5 := hmod5.bytesIn hwf4 hHist4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
            have hW5 := hmod5.rangePerm hwf4 hW4 fun _ _ _ => trivial
            refine wp_set_loc_at' (C := id) rfl hL5 (x := 4534383727434) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
            have hlink6 := local_store_link hst6
            have hwf6 := Mem.wf_store_of_success hwf5 hst6
            have hK6 := pk_link hK5 hlink6
            have hnext6 : m₀.nextblock + 28 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
            have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
            have hSrc6 := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
            have hHist6 := hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
            have hW6 := hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            -- `if (addl == rvl_error)` -> false
            refine wp_det det_seq (wp_det det_if ?_)
            have haddl_v6 : ((vs4.set 9 (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterOff + 1 + consumed)))))).set 26
                (some (.Vlong (Wrd.repr 64 addl))))[26]? = some (some (.Vlong (Wrd.repr 64 addl))) :=
              List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide)
            have hev_addl6 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl haddl_v6
            have hev_rvl6 : Cstrategy.EvalSimpleRvalue ge e m6
                (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 (2 ^ 64 - 1 : Nat))) :=
              ev_load (lv_global (hL6.get_none (by decide)) symb_rvl_error) rfl rfl rfl
                (by dsimp only [Mem.loadv]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
            refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
              (hev := ev_binop hev_addl6 hev_rvl6 (sem_u64_eq ge.genvCenv (by omega) (by omega) m6)) ?_
            refine wp_det (det_val_if (b := false) (by simp [show addl ≠ 2 ^ 64 - 1 by omega]; rfl))
              (wp_det det_skip_seq ?_)
            -- `if (unlikely(addl > (size_t)(-1) - 286))` -> false
            refine wp_det det_seq (wp_det det_if ?_)
            have hev_286 : Cstrategy.EvalSimpleRvalue ge e m6
                (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                  (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd
                    (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
                      (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
                    (.Eval (.Vint (Wrd.repr 32 4)) T17) T0)
                    (.Eval (.Vint (Wrd.repr 32 255)) T17) T0)
                    (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                      (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0) T8)
                (.Vlong (Wrd.repr 64 ((rvlErrorVal - 286 : Nat) : Int))) :=
              ev_binop (ev_cast (ev_unop (.esr_val _ _) rfl) rfl)
                (ev_binop (ev_binop (ev_binop (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl)
                  (.esr_val _ _) rfl) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
                  (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl)
                (sem_u64_sub_neg1_u32 ge.genvCenv (k := 286) (by omega) m6)
            refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
              (hev := ev_binop (ev_binop hev_addl6 hev_286
                (semGt_u64 ge.genvCenv (a := addl) (b := rvlErrorVal - 286) (by omega) (by unfold rvlErrorVal; omega) m6))
                (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m6)) ?_
            refine wp_det (det_val_if (b := false) (by simp [show ¬ (rvlErrorVal - 286 < addl) by unfold rvlErrorVal; omega]; rfl))
              (wp_det det_skip_seq ?_)
            -- `ml += addl;` (slot 19)
            refine wp_det det_do ?_
            have hml_v6 : ((vs4.set 9 (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterOff + 1 + consumed)))))).set 26
                (some (.Vlong (Wrd.repr 64 addl))))[19]? =
                some (some (.Vlong (Wrd.repr 64 (19 + sByte.toNat)))) := by
              rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hml_v4
            refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5462) (by decide) rfl rfl rfl rfl
              hml_v6 hev_addl6 (sem_u64_add ge.genvCenv m6) rfl fun m7 hL7 hst7 => ?_
            have hlink7 := local_store_link hst7
            have hwf7 := Mem.wf_store_of_success hwf6 hst7
            have hK7 := pk_link hK6 hlink7
            have hnext7 : m₀.nextblock + 28 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
            have hConsts7 := consts_of_local_store hwf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
            have hSrc7 := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
            have hHist7 := hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
            have hW7 := hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            have hdecML7 : DecodeLen a.x.srcBytes (tok.toNat % 16) ipAfterOff (19 + sByte.toNat + addl - 4)
                (ipAfterOff + 1 + consumed) := by
              unfold DecodeLen
              rw [ite_eq_right (by omega : ¬ (tok.toNat % 16 < 15))]
              refine ⟨255 + addl, consumed + 1, ?_, by omega, by omega⟩
              have hdrop : a.x.srcBytes.drop ipAfterOff = sByte :: a.x.srcBytes.drop (ipAfterOff + 1) := by
                have hlt : ipAfterOff < a.x.srcBytes.length := by omega
                exact list_drop_cons hlt
              rw [hdrop, readVarLenSpec_cons_255 hs255, hrvl_full]; rfl
            exact hAfterS m7 (ipAfterOff + 1 + consumed) (19 + sByte.toNat + addl) _
              (by rw [hrvl_len] at hrb; dsimp only [rvlLen] at hrb; omega) (by omega) (by omega) hdecML7 hHist7 hSrc7 hW7 hConsts7 hK7 hwf7 hnext7 hL7
              (fun i v hi hv => by
                change (((vs4.set 9 _).set 26 _).set 19 _)[i]? = some (some v)
                by_cases hi9 : i = 9
                · subst hi9
                  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
                      List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide)]
                  exact hv
                · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      List.getElem?_set_ne (fun h => hi9 h.symm)]
                  exact hsub4 i v hi (by
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 => exact hv
                    | 9 => exact absurd rfl hi9
                    | _ + 16 => omega))
              (by change (((vs4.set 9 _).set 26 _).set 19 _)[18]? = _
                  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
                      List.getElem?_set_ne (by decide)]; exact hoff_v4)
              (by change (((vs4.set 9 _).set 26 _).set 19 _)[19]? = _
                  exact List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide))
      · -- `s != 255`: optional 64-byte fast match copy
        refine wp_det (det_val_if (b := true) (by simp [hs255]; rfl)) ?_
        have hdecML4 : DecodeLen a.x.srcBytes (tok.toNat % 16) ipAfterOff (19 + sByte.toNat - 4) (ipAfterOff + 1) := by
          unfold DecodeLen
          rw [ite_eq_right (by omega : ¬ (tok.toNat % 16 < 15))]
          refine ⟨sByte.toNat, 1, ?_, by omega, by omega⟩
          have hdrop : a.x.srcBytes.drop ipAfterOff = sByte :: a.x.srcBytes.drop (ipAfterOff + 1) :=
            list_drop_cons (by omega)
          rw [hdrop, readVarLenSpec_cons_ne hs255]
        have hpos_v4 : vs4[13]? = some (some (.Vlong (Wrd.repr 64 posCur))) := hsub4 13 _ (by omega) rfl
        have hfo_v4 : vs4[14]? = some (some (.Vlong (Wrd.repr 64 a.fastOendPos))) := hsub4 14 _ (by omega) rfl
        have hev_off4 := ev_loc_of_getElem? hL4 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v4
        have hev_pos4 := ev_loc_of_getElem? hL4 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v4
        have hev_fo4 := ev_loc_of_getElem? hL4 (x := 106515537982901305999) (ty := T8) (by decide) rfl rfl rfl rfl rfl hfo_v4
        have hev_ml4 := ev_loc_of_getElem? hL4 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v4
        have hFall4 := fun (_ : True) =>
          hAfterS m4 (ipAfterOff + 1) (19 + sByte.toNat) _ (by omega) (by omega) (by omega)
            hdecML4 hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4 hsub4 hoff_v4 hml_v4
        refine wp_det det_if ?_
        -- Evaluate outer `Eseqand`: LHS is `((s <= 45) && (offset >= 32)) != 0`
        have hev_s_le45 : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .Ole (.Evalof (.Evar 92 T0) T0) (.Eval (.Vint (Wrd.repr 32 45)) T17) T17)
            (Val.ofBool (decide (sByte.toNat ≤ 45))) :=
          ev_binop hev_s4 (.esr_val _ _) (sem_u32_le_i32 ge.genvCenv (u := sByte.toNat) (k := 45) (by omega) (by omega) m4)
        by_cases hs45 : sByte.toNat ≤ 45
        · refine wp_seqand_at (C := fun r => .Eseqand (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) _ T17)
            rfl hev_s_le45 (b := true) (by simp [hs45]; rfl) ?_
          have hev_off32 : Cstrategy.EvalSimpleRvalue ge e m4
              (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 32)) T17) T17)
              (Val.ofBool (decide (32 ≤ offset))) :=
            ev_binop hev_off4 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (a := offset) (k := 32) (by omega) (by omega) m4)
          by_cases hoff32 : 32 ≤ offset
          · simp only [hoff32, decide_true] at hev_off32
            refine wp_paren_at (C := fun r => .Eseqand (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) _ T17)
              rfl hev_off32 rfl ?_
            have hev_lhs1 : Cstrategy.EvalSimpleRvalue ge e m4
                (.Ebinop .One (.Eval (Val.ofBool true) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
                (Val.ofBool true) :=
              ev_binop (.esr_val _ _) (.esr_val _ _) rfl
            refine wp_seqand_at (C := id) rfl hev_lhs1 (b := true) rfl ?_
            have hev_pos_lt : Cstrategy.EvalSimpleRvalue ge e m4
                (.Ebinop .Olt (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17)
                (Val.ofBool (decide (posCur < a.fastOendPos))) :=
              ev_binop hev_pos4 hev_fo4 (semLt_u64 ge.genvCenv hpos_lt64 (by omega) m4)
            by_cases hpos_lt : posCur < a.fastOendPos
            · refine wp_seqand_at (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                rfl hev_pos_lt (b := true) (by simp [hpos_lt]; rfl) ?_
              have hev_ml_lt : Cstrategy.EvalSimpleRvalue ge e m4
                  (.Ebinop .Olt (.Evalof (.Evar 5462 T8) T8)
                    (.Ebinop .Osub (.Evalof (.Evar 106515537982901305999 T8) T8) (.Evalof (.Evar 378393 T8) T8) T8) T17)
                  (Val.ofBool (decide (19 + sByte.toNat < a.fastOendPos - posCur))) :=
                ev_binop hev_ml4 (ev_binop hev_fo4 hev_pos4 (sem_u64_sub ge.genvCenv (by omega) m4))
                  (semLt_u64 ge.genvCenv (a := 19 + sByte.toNat) (b := a.fastOendPos - posCur) (by omega) (by omega) m4)
              by_cases hml_lt : 19 + sByte.toNat < a.fastOendPos - posCur
              · simp only [hml_lt, decide_true] at hev_ml_lt
                refine wp_paren_at (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                  rfl hev_ml_lt rfl ?_
                refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
                -- 2 × 32-byte `memcpy` fast path + `continue`!
                refine wp_det (det_val_if (b := true) rfl) ?_
                have hop64_le : opCur + 64 ≤ a.x.dstOff + outCap a.x := by
                  dsimp only [opCur, posCur] at hpos_lt ⊢; omega
                -- `opLocal = base + pos;` (slot 24 = 1188661484610319960)
                refine wp_det det_seq (wp_det det_do ?_)
                have hbase_v4 := hsub4 12 _ (by omega) rfl
                have hev_base4 := ev_loc_of_getElem? hL4 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl hbase_v4
                have hev_opL4 : Cstrategy.EvalSimpleRvalue ge e m4
                    (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
                    (.Vptr a.x.bDst (Ptrofs.repr opCur)) := by
                  refine ev_binop hev_base4 hev_pos4 ?_
                  have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowOff) (u := posCur) (by omega) m4
                  have heq : (lowOff : Int) + (posCur : Int) = (opCur : Int) := by
                    dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
                  rwa [heq] at h
                refine wp_set_loc_at' (C := id) rfl hL4 (x := 1188661484610319960) (by decide) rfl rfl rfl rfl
                  hev_opL4 rfl rfl fun m5 hL5 hst5 => ?_
                have hlink5 := local_store_link hst5
                have hwf5 := Mem.wf_store_of_success hwf4 hst5
                have hK5 := pk_link hK4 hlink5
                have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
                have hConsts5 := consts_of_local_store hwf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
                have hSrc5 := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
                have hHist5 := hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
                have hW5 := hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `m64 = opLocal - offset;` (slot 25 = 278934)
                refine wp_det det_seq (wp_det det_do ?_)
                have hopL_v5 : (vs4.set 24 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[24]? =
                    some (some (.Vptr a.x.bDst (Ptrofs.repr opCur))) :=
                  List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide)
                have hoff_v5 : (vs4.set 24 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[18]? =
                    some (some (.Vlong (Wrd.repr 64 offset))) := by
                  rw [List.getElem?_set_ne (by decide)]; exact hoff_v4
                have hev_opL5 := ev_loc_of_getElem? hL5 (x := 1188661484610319960) (ty := T3) (by decide) rfl rfl rfl rfl rfl hopL_v5
                have hev_off5 := ev_loc_of_getElem? hL5 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v5
                have hev_m64 : Cstrategy.EvalSimpleRvalue ge e m5
                    (.Ebinop .Osub (.Evalof (.Evar 1188661484610319960 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3)
                    (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset : Nat) : Int))) := by
                  refine ev_binop hev_opL5 hev_off5 ?_
                  have h := semSub_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := offset) (by omega) m5
                  have heq : (opCur : Int) - (offset : Int) = ((opCur - offset : Nat) : Int) := by
                    dsimp only [opCur]; omega
                  rwa [heq] at h
                refine wp_set_loc_at' (C := id) rfl hL5 (x := 278934) (by decide) rfl rfl rfl rfl
                  hev_m64 rfl rfl fun m6 hL6 hst6 => ?_
                have hlink6 := local_store_link hst6
                have hwf6 := Mem.wf_store_of_success hwf5 hst6
                have hK6 := pk_link hK5 hlink6
                have hnext6 : m₀.nextblock + 28 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
                have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
                have hSrc6 := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
                have hHist6 := hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
                have hW6 := hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))))
                -- First `memcpy(opLocal, m64, 32)`
                refine wp_det det_seq (wp_det det_do ?_)
                let prefSlice := (a.x.prefixBytes ++ curOut).drop (posCur - offset)
                let blk1 := prefSlice.take 32
                have hblk1_len : blk1.length = 32 := by simp [blk1, prefSlice, hhist_len]; omega
                have hblk1_in : BytesIn m6 a.x.bDst ((opCur - offset : Nat) : Int) blk1 := by
                  have hw := bytesIn_window hHist6 (posCur - offset) 32 (by rw [hhist_len]; omega)
                  have hoff : (lowOff : Int) + ((posCur - offset : Nat) : Int) = ((opCur - offset : Nat) : Int) := by
                    dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
                  rwa [hoff] at hw
                let vs6 := (vs4.set 24 (some (.Vptr a.x.bDst (Ptrofs.repr opCur)))).set 25
                    (some (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset : Nat) : Int))))
                have hopL_v6 : vs6[24]? =
                    some (some (.Vptr a.x.bDst (Ptrofs.repr opCur))) := by
                  dsimp only [vs6]; rw [List.getElem?_set_ne (by decide)]; exact hopL_v5
                have hm64_v6 : vs6[25]? =
                    some (some (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset : Nat) : Int)))) := by
                  dsimp only [vs6]; exact List.getElem?_set_self (by simp [vs4, hL.frame.len]; decide)
                have hev_mc_fn : Cstrategy.EvalSimpleRvalue ge e m6
                    (.Evalof (.Evar 105649365910 T25) T25) (.Vptr memcpy_blk Ptrofs.zero) :=
                  ev_ref (lv_global (hL6.get_none (by decide)) symb_memcpy) rfl rfl rfl
                have hev_opL6 := ev_loc_of_getElem? hL6 (x := 1188661484610319960) (ty := T3) (by decide) rfl rfl rfl rfl rfl hopL_v6
                have hev_m64_6 := ev_loc_of_getElem? hL6 (x := 278934) (ty := T3) (by decide) rfl rfl rfl rfl rfl hm64_v6
                refine wp_call_ok (c := ctx S hS) (fd := fdC_memcpy) (sp := memcpySpec)
                  (C := id) rfl rfl hev_mc_fn
                  (evl_cons hev_opL6 rfl (evl_cons hev_m64_6 rfl (evl_cons (.esr_val _ _) rfl evl_nil)))
                  (findFunct_ptr fptr_memcpy) rfl (memcpy_ok S hC) ?_
                refine ⟨⟨a.x.bDst, opCur, a.x.bDst, opCur - offset, blk1⟩, ?_, ?_⟩
                · dsimp only [memcpySpec]
                  exact ⟨by simp [hblk1_len]; rfl, hblk1_in,
                    rangePerm_sub hW6 (by dsimp only [opCur]; omega) (by rw [hblk1_len]; omega),
                    weakValid_of_rangePerm_le hW6 (by dsimp only [opCur]; omega) (by omega) (by omega),
                    weakValid_of_bytesIn hHist6 (by dsimp only [lowOff, lowPrefixOff, opCur]; omega)
                      (by rw [hhist_len]; dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega)
                      (by rw [hhist_len]; omega),
                    Or.inr (Or.inl (by rw [hblk1_len]; dsimp only [opCur]; omega)),
                    by rw [hblk1_len]; omega, by rw [hblk1_len]; omega⟩
                · intro t7 v7 m7 hpost7 _
                  apply wp_mem_wf; intro hwf7
                  dsimp only [memcpySpec] at hpost7
                  rcases hpost7 with ⟨rfl, rfl, hblk1_dst7, hmod7⟩
                  rw [hblk1_len] at hmod7
                  have hL7 := loc_modif_outFootprint_noDict hL6 hbDst_lt (by dsimp only [opCur]; omega) (by omega) hmod7
                  have hK7 := pk_link hK6 hmod7
                  have hnext7 : m₀.nextblock + 28 ≤ m7.nextblock := Nat.le_trans hnext6 hmod7.unch.nextblock
                  have hConsts7 := consts_of_modif_dst hwf6 hConsts6 hmod7 hbInc hbDec hbRvl
                  have hSrc7 : BytesIn m7 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                    hmod7.bytesIn hwf6 hSrc6 fun _ _ _ ⟨hEq, h1, h2⟩ => by
                      rcases hdisj hsrcPos houtPos with hne | hle | hge
                      · exact hne hEq
                      · dsimp only [opCur] at h1; omega
                      · rw [hcap_eq] at hop64_le; omega
                  have hW7 := hmod7.rangePerm hwf6 hW6 fun _ _ _ => trivial
                  have hHist_pre7 : BytesIn m7 a.x.bDst lowOff (a.x.prefixBytes ++ curOut) :=
                    hmod7.bytesIn hwf6 hHist6 fun _ _ _ ⟨_, h1, _⟩ => by
                      rw [hhist_len] at *; dsimp only [lowOff, lowPrefixOff, posCur, opCur] at *; omega
                  have hHist7 : BytesIn m7 a.x.bDst lowOff (a.x.prefixBytes ++ (curOut ++ blk1)) :=
                    bytesIn_prefix_extend hpre_le hHist_pre7 hblk1_dst7
                  refine wp_det det_val_do (wp_det det_skip_seq ?_)
                  -- Second `memcpy(opLocal + 32, m64 + 32, 32)`
                  refine wp_det det_seq (wp_det det_do ?_)
                  let blk2 := ((a.x.prefixBytes ++ curOut ++ blk1).drop (posCur - offset + 32)).take 32
                  have hHist7' : BytesIn m7 a.x.bDst lowOff (a.x.prefixBytes ++ curOut ++ blk1) := by
                    simpa [List.append_assoc] using hHist7
                  have hhist7_len : (a.x.prefixBytes ++ curOut ++ blk1).length = posCur + 32 := by
                    rw [List.length_append, hhist_len, hblk1_len]
                  have hblk2_len : blk2.length = 32 := by
                    simp only [blk2, List.length_take, List.length_drop, hhist7_len]; omega
                  have hblk2_in : BytesIn m7 a.x.bDst ((opCur - offset + 32 : Nat) : Int) blk2 := by
                    have hw := bytesIn_window hHist7' (posCur - offset + 32) 32 (by rw [hhist7_len]; omega)
                    have hoff : (lowOff : Int) + ((posCur - offset + 32 : Nat) : Int) = ((opCur - offset + 32 : Nat) : Int) := by
                      dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
                    rwa [hoff] at hw
                  have hev_mc_fn7 : Cstrategy.EvalSimpleRvalue ge e m7
                      (.Evalof (.Evar 105649365910 T25) T25) (.Vptr memcpy_blk Ptrofs.zero) :=
                    ev_ref (lv_global (hL7.get_none (by decide)) symb_memcpy) rfl rfl rfl
                  have hev_opL7 := ev_loc_of_getElem? hL7 (x := 1188661484610319960) (ty := T3) (by decide) rfl rfl rfl rfl rfl hopL_v6
                  have hev_m64_7 := ev_loc_of_getElem? hL7 (x := 278934) (ty := T3) (by decide) rfl rfl rfl rfl rfl hm64_v6
                  have hev_op32 : Cstrategy.EvalSimpleRvalue ge e m7
                      (.Ebinop .Oadd (.Evalof (.Evar 1188661484610319960 T3) T3) (.Eval (.Vint (Wrd.repr 32 32)) T17) T3)
                      (.Vptr a.x.bDst (Ptrofs.repr ((opCur + 32 : Nat) : Int))) := by
                    refine ev_binop hev_opL7 (.esr_val _ _) ?_
                    have h := semAdd_T3_int ge.genvCenv (b := a.x.bDst) (s := opCur) (d := 32) ⟨by omega, by omega⟩ m7
                    rwa [show (opCur : Int) + 32 = ((opCur + 32 : Nat) : Int) by omega] at h
                  have hev_m32 : Cstrategy.EvalSimpleRvalue ge e m7
                      (.Ebinop .Oadd (.Evalof (.Evar 278934 T3) T3) (.Eval (.Vint (Wrd.repr 32 32)) T17) T3)
                      (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset + 32 : Nat) : Int))) := by
                    refine ev_binop hev_m64_7 (.esr_val _ _) ?_
                    have h := semAdd_T3_int ge.genvCenv (b := a.x.bDst) (s := ((opCur - offset : Nat) : Int)) (d := 32) ⟨by omega, by omega⟩ m7
                    rwa [show ((opCur - offset : Nat) : Int) + 32 = ((opCur - offset + 32 : Nat) : Int) by omega] at h
                  refine wp_call_ok (c := ctx S hS) (fd := fdC_memcpy) (sp := memcpySpec)
                    (C := id) rfl rfl hev_mc_fn7
                    (evl_cons hev_op32 rfl (evl_cons hev_m32 rfl (evl_cons (.esr_val _ _) rfl evl_nil)))
                    (findFunct_ptr fptr_memcpy) rfl (memcpy_ok S hC) ?_
                  refine ⟨⟨a.x.bDst, opCur + 32, a.x.bDst, opCur - offset + 32, blk2⟩, ?_, ?_⟩
                  · dsimp only [memcpySpec]
                    exact ⟨by simp [hblk2_len]; rfl, hblk2_in,
                      rangePerm_sub hW7 (by dsimp only [opCur]; omega) (by rw [hblk2_len]; omega),
                      weakValid_of_rangePerm_le hW7 (by dsimp only [opCur]; omega) (by omega) (by omega),
                      weakValid_of_bytesIn hHist7' (by dsimp only [lowOff, lowPrefixOff, opCur]; omega)
                        (by rw [hhist7_len]; dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega)
                        (by rw [hhist7_len]; omega),
                      Or.inr (Or.inl (by rw [hblk2_len]; dsimp only [opCur]; omega)),
                      by rw [hblk2_len]; omega, by rw [hblk2_len]; omega⟩
                  · intro t8 v8 m8 hpost8 _
                    apply wp_mem_wf; intro hwf8
                    dsimp only [memcpySpec] at hpost8
                    rcases hpost8 with ⟨rfl, rfl, hblk2_dst8, hmod8⟩
                    rw [hblk2_len] at hmod8
                    have hL8 := loc_modif_outFootprint_noDict hL7 hbDst_lt (by dsimp only [opCur]; omega) (by omega) hmod8
                    have hK8 := pk_link hK7 hmod8
                    have hnext8 : m₀.nextblock + 28 ≤ m8.nextblock := Nat.le_trans hnext7 hmod8.unch.nextblock
                    have hConsts8 := consts_of_modif_dst hwf7 hConsts7 hmod8 hbInc hbDec hbRvl
                    have hSrc8 : BytesIn m8 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                      hmod8.bytesIn hwf7 hSrc7 fun _ _ _ ⟨hEq, h1, h2⟩ => by
                        rcases hdisj hsrcPos houtPos with hne | hle | hge
                        · exact hne hEq
                        · dsimp only [opCur] at h1; omega
                        · rw [hcap_eq] at hop64_le; omega
                    have hW8 := hmod8.rangePerm hwf7 hW7 fun _ _ _ => trivial
                    have hHist7_m8 : BytesIn m8 a.x.bDst lowOff (a.x.prefixBytes ++ curOut ++ blk1) :=
                      hmod8.bytesIn hwf7 hHist7' fun _ _ _ ⟨_, h1, _⟩ => by
                        rw [hhist7_len] at *; dsimp only [lowOff, lowPrefixOff, posCur, opCur] at *; omega
                    have hHist64 : BytesIn m8 a.x.bDst lowOff (a.x.prefixBytes ++ curOut ++ (blk1 ++ blk2)) := by
                      have h1 : a.x.prefixBytes ++ curOut ++ (blk1 ++ blk2) = (a.x.prefixBytes ++ curOut ++ blk1) ++ blk2 := by
                        simp [List.append_assoc]
                      rw [h1]
                      have hoff : (lowOff : Int) + ((a.x.prefixBytes ++ curOut ++ blk1).length : Int) =
                          ((opCur + 32 : Nat) : Int) := by
                        rw [hhist7_len]; dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
                      rw [← hoff] at hblk2_dst8
                      exact bytesIn_append hHist7_m8 hblk2_dst8
                    -- `blk1 ++ blk2` equals `applyMatch (prefix ++ curOut) offset 64`!
                    have hblk12_eq : blk1 ++ blk2 = applyMatch (a.x.prefixBytes ++ curOut) offset 64 := by
                      have h := copy64_two_memcpy_eq (a.x.prefixBytes ++ curOut) offset hoff32 (by rw [hhist_len]; omega)
                      simpa [blk1, blk2, prefSlice, hhist_len] using h
                    let ml64 := 19 + sByte.toNat
                    have hml64_le : ml64 ≤ 64 := by dsimp only [ml64]; omega
                    let newOut := curOut ++ applyMatch (a.x.prefixBytes ++ curOut) offset ml64
                    have hHist8 : BytesIn m8 a.x.bDst lowOff (a.x.prefixBytes ++ newOut) := by
                      have hw := bytesIn_window hHist64 0 (posCur + ml64) (by
                        simp only [List.length_append, hhist_len, hblk1_len, hblk2_len]; omega)
                      have htake : ((a.x.prefixBytes ++ curOut ++ (blk1 ++ blk2)).drop 0).take (posCur + ml64) =
                          a.x.prefixBytes ++ newOut := by
                        rw [List.drop_zero, List.take_append, List.take_of_length_le (by rw [hhist_len]; omega),
                            hhist_len, Nat.add_sub_cancel_left, hblk12_eq,
                            applyMatch_take (by rw [hhist_len]; omega) hml64_le]
                        simp [newOut, List.append_assoc]
                      have h0 : (lowOff : Int) + ((0 : Nat) : Int) = (lowOff : Int) := by omega
                      rw [htake, h0] at hw
                      exact hw
                    refine wp_det det_val_do (wp_det det_skip_seq ?_)
                    -- `pos += ml;` (slot 13) then `continue;`
                    refine wp_det det_seq (wp_det det_do ?_)
                    have hpos_v8 : vs6[13]? =
                        some (some (.Vlong (Wrd.repr 64 posCur))) := by
                      dsimp only [vs6]; rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hpos_v4
                    have hml_v8 : vs6[19]? =
                        some (some (.Vlong (Wrd.repr 64 ml64))) := by
                      dsimp only [vs6]; rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hml_v4
                    have hev_ml8 := ev_loc_of_getElem? hL8 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v8
                    refine wp_assignop_loc_at' (C := id) rfl hL8 (x := 378393) (by decide) rfl rfl rfl rfl
                      hpos_v8 hev_ml8 (sem_u64_add ge.genvCenv m8) rfl fun m9 hL9 hst9 => ?_
                    have hlink9 := local_store_link hst9
                    have hwf9 := Mem.wf_store_of_success hwf8 hst9
                    have hK9 := pk_link hK8 hlink9
                    have hnext9 : m₀.nextblock + 28 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
                    have hConsts9 := consts_of_local_store hwf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
                    have hSrc9 := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
                    have hHist9 := hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
                    have hW9 := hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
                    refine wp_det det_val_do (wp_det det_skip_seq ?_)
                    have hnewOut_len : newOut.length = curOut.length + ml64 := by
                      have := applyMatch_length (hist := a.x.prefixBytes ++ curOut) (offset := offset) (ml := ml64)
                        (by rw [hhist_len]; omega)
                      simp [newOut, this]
                    have hStep64 : Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid (ipAfterOff + 1) newOut :=
                      ⟨tok, ll, ipAfterLL, b0, b1, ml64, ipAfterOff + 1,
                        hipBefore, htok, hdecLL, by omega, hb0, hb1,
                        by simpa [hipOff_eq, ml64] using hdecML4, by dsimp only [ml64]; omega, by omega,
                        by simpa [hlits_eq, offset] using hoff_le_hist, rfl,
                        by simp [newOut, curOut, hlits_eq, offset, List.append_assoc]⟩
                    have hSteps9 := Lz4Steps.step hSteps hStep64
                    have hL_end : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m9
                        (frameFastNoDict a (some (a.x.srcOff + (ipAfterOff + 1)))
                          (some (a.x.prefixBytes.length + newOut.length))) := by
                      refine loc_frameFastNoDict_drop hL9 fun i v hi hv => ?_
                      change (vs6.set 13 (some (.Vlong (Wrd.repr 64 (posCur + ml64 : Nat)))))[i]? = some (some v)
                      by_cases hi13 : i = 13
                      · subst hi13
                        rw [List.getElem?_set_self (by simp [vs6, vs4, hL.frame.len]; decide)]
                        have hpos_eq : posCur + ml64 = a.x.prefixBytes.length + newOut.length := by
                          dsimp only [posCur]; omega
                        dsimp only [frameFastNoDict] at hv; cases hv
                        simp [hpos_eq]
                      · dsimp only [vs6]
                        rw [List.getElem?_set_ne (fun h => hi13 h.symm),
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                        exact hsub4 i v hi (by
                          match i with
                          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => exact hv
                          | 13 => exact absurd rfl hi13
                          | _ + 16 => omega)
                    refine wp_det det_continue_seq (wp_det det_continue_seq ?_)
                    exact hCont.cont E0 m9
                      ⟨rfl, ipAfterOff + 1, newOut,
                        ⟨by omega, by dsimp only [posCur, curOut] at hml_lt ⊢; omega,
                          hSteps9, hHist9, hSrc9, hW9, hConsts9, hK9, hwf9, hnext9⟩,
                        by omega, hL_end⟩ j hj
              · simp only [hml_lt, decide_false] at hev_ml_lt
                refine wp_paren_at (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                  rfl hev_ml_lt rfl ?_
                refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
                exact hFall4 trivial
            · refine wp_seqand_at (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                rfl hev_pos_lt (b := false) (by simp [hpos_lt]; rfl) ?_
              refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
              refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
              exact hFall4 trivial
          · simp only [hoff32, decide_false] at hev_off32
            refine wp_paren_at (C := fun r => .Eseqand (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) _ T17)
              rfl hev_off32 rfl ?_
            have hev_lhs0 : Cstrategy.EvalSimpleRvalue ge e m4
                (.Ebinop .One (.Eval (Val.ofBool false) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
                (Val.ofBool false) :=
              ev_binop (.esr_val _ _) (.esr_val _ _) rfl
            refine wp_seqand_at (C := id) rfl hev_lhs0 (b := false) rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
            exact hFall4 trivial
        · refine wp_seqand_at (C := fun r => .Eseqand (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) _ T17)
            rfl hev_s_le45 (b := false) (by simp [hs45]; rfl) ?_
          refine wp_seqand_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (b := false) rfl ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          exact hFall4 trivial
    · -- Branch `then`: `ml != 15`
      refine wp_det (det_val_if (b := true) (by simp [hml15]; rfl)) ?_
      -- `ml += 4;` (slot 19)
      refine wp_det det_seq (wp_det det_do ?_)
      let mlShort := tok.toNat % 16 + 4
      have hmlS_le : mlShort ≤ 18 := by dsimp only [mlShort]; omega
      have hadd4 : semBinaryOperation ge.genvCenv .Oadd
          (.Vlong (Wrd.repr 64 (tok.toNat % 16))) T8 (.Vint (Wrd.repr 32 4)) T17 m1 =
          some (.Vlong (Wrd.repr 64 mlShort)) := semAdd_u64_i32 ge.genvCenv (a := tok.toNat % 16) (k := 4) (by omega) (by omega) m1
      refine wp_assignop_loc_at' (C := id) rfl hL1 (x := 5462) (by decide) rfl rfl rfl rfl
        hml_v1 (.esr_val _ _) hadd4 rfl fun m2 hL2 hst2 => ?_
      have hlink2 := local_store_link hst2
      have hwf2 := Mem.wf_store_of_success hwf1 hst2
      have hK2 := pk_link hK1 hlink2
      have hnext2 : m₀.nextblock + 28 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
      have hConsts2 := consts_of_local_store hwf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
      have hSrc2 := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
      have hHist2 := hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
      have hW2 := hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      let vs2 := (vs.set 19 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16))))).set 19
          (some (.Vlong (Wrd.repr 64 mlShort)))
      have hsub2 : ∀ i v, i < 16 →
          (frameFastNoDict a (some (a.x.srcOff + ipAfterOff)) (some posCur))[i]? = some (some v) →
          vs2[i]? = some (some v) := fun i v hi hv => by
        dsimp only [vs2]; rw [List.getElem?_set_ne (by omega)]; exact hsub1 i v hi hv
      have hoff_v2 : vs2[18]? =
          some (some (.Vlong (Wrd.repr 64 offset))) := by
        dsimp only [vs2]; rw [List.getElem?_set_ne (by decide)]; exact hoff_v1
      have hml_v2 : vs2[19]? =
          some (some (.Vlong (Wrd.repr 64 mlShort))) := by
        dsimp only [vs2]; exact List.getElem?_set_self (by simp [hL.frame.len]; decide)
      have hStepShort : Lz4SeqStep a.x.prefixBytes a.x.srcBytes ipBefore mid ipAfterOff
          (mid ++ lits ++ applyMatch (a.x.prefixBytes ++ mid ++ lits) offset mlShort) := by
        refine ⟨tok, ll, ipAfterLL, b0, b1, mlShort, ipAfterOff,
          hipBefore, htok, hdecLL, by omega, hb0, hb1, ?_, by dsimp only [mlShort]; omega, by omega,
          by simpa [hlits_eq, offset] using hoff_le_hist, rfl, by simp [hlits_eq, offset]⟩
        unfold DecodeLen
        rw [ite_eq_left (by omega : tok.toNat % 16 < 15)]
        exact ⟨by dsimp only [mlShort]; omega, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- `if (likely(offset >= 8)) { opLocal = base + pos; LZ4_copy18(...); pos += ml; continue; }`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_off2 := ev_loc_of_getElem? hL2 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v2
      have hev_off8 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .One (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 8)) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
          (Val.ofBool (decide (8 ≤ offset))) :=
        ev_binop (ev_binop hev_off2 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (a := offset) (k := 8) (by omega) (by omega) m2))
          (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m2)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_off8) ?_
      by_cases hoff8 : 8 ≤ offset
      · -- `offset >= 8`: `LZ4_copy18` + `pos += ml` + `continue`!
        refine wp_det (det_val_if (b := true) (by simp [hoff8]; rfl)) ?_
        refine wp_det det_seq (wp_det det_do ?_)
        have hbase_v2 := hsub2 12 _ (by omega) rfl
        have hpos_v2 := hsub2 13 _ (by omega) rfl
        have hev_base2 := ev_loc_of_getElem? hL2 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl hbase_v2
        have hev_pos2 := ev_loc_of_getElem? hL2 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v2
        have hev_opL2 : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
            (.Vptr a.x.bDst (Ptrofs.repr opCur)) := by
          refine ev_binop hev_base2 hev_pos2 ?_
          have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowOff) (u := posCur) (by omega) m2
          have heq : (lowOff : Int) + (posCur : Int) = (opCur : Int) := by
            dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
          rwa [heq] at h
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 5852100752984) (by decide) rfl rfl rfl rfl
          hev_opL2 rfl rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 28 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 := consts_of_local_store hwf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 := hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 := hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))))
        -- `LZ4_copy18(opLocal, opLocal - offset);`
        refine wp_det det_seq (wp_det det_do ?_)
        let prefSlice := (a.x.prefixBytes ++ curOut).drop (posCur - offset)
        have hpref_len : prefSlice.length = offset := by simp [prefSlice, hhist_len]; omega
        have hpref_in : BytesIn m3 a.x.bDst ((opCur - offset : Nat) : Int) prefSlice := by
          have hw := bytesIn_window hHist3 (posCur - offset) offset (by rw [hhist_len]; omega)
          have htake : ((a.x.prefixBytes ++ curOut).drop (posCur - offset)).take offset = prefSlice :=
            List.take_of_length_le (by simp [hhist_len]; omega)
          rw [htake] at hw
          have hoff : (lowOff : Int) + ((posCur - offset : Nat) : Int) = ((opCur - offset : Nat) : Int) := by
            dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega
          rwa [hoff] at hw
        have hopL_v3 : (vs2.set 22 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[22]? =
            some (some (.Vptr a.x.bDst (Ptrofs.repr opCur))) :=
          List.getElem?_set_self (by simp [vs2, hL.frame.len]; decide)
        have hoff_v3 : (vs2.set 22 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[18]? =
            some (some (.Vlong (Wrd.repr 64 offset))) := by
          rw [List.getElem?_set_ne (by decide)]; exact hoff_v2
        have hev_c18_fn : Cstrategy.EvalSimpleRvalue ge e m3
            (.Evalof (.Evar 1297469445215113071 T42) T42) (.Vptr LZ4_copy18_blk Ptrofs.zero) :=
          ev_ref (lv_global (hL3.get_none (by decide)) symb_LZ4_copy18) rfl rfl rfl
        have hev_opL3 := ev_loc_of_getElem? hL3 (x := 5852100752984) (ty := T3) (by decide) rfl rfl rfl rfl rfl hopL_v3
        have hev_off3 := ev_loc_of_getElem? hL3 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl hoff_v3
        have hev_m3 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Osub (.Evalof (.Evar 5852100752984 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3)
            (.Vptr a.x.bDst (Ptrofs.repr ((opCur - offset : Nat) : Int))) := by
          refine ev_binop hev_opL3 hev_off3 ?_
          have h := semSub_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := offset) (by omega) m3
          rwa [show (opCur : Int) - (offset : Int) = ((opCur - offset : Nat) : Int) by dsimp only [opCur]; omega] at h
        refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_copy18) (sp := copy18OverlapSpec)
          (C := id) rfl rfl hev_c18_fn
          (evl_cons hev_opL3 rfl (evl_cons hev_m3 rfl evl_nil))
          (findFunct_ptr fptr_LZ4_copy18) rfl (LZ4_copy18_overlap_ok S hS hC) ?_
        refine ⟨⟨a.x.bDst, opCur, opCur - offset, prefSlice⟩, ?_, ?_⟩
        · dsimp only [copy18OverlapSpec]
          exact ⟨rfl, by dsimp only [opCur]; omega, by rw [hpref_len]; dsimp only [opCur]; omega,
            hpref_in, rangePerm_sub hW3 (by dsimp only [opCur]; omega) (by dsimp only [opCur, curOut] at hcur50 ⊢; omega),
            by dsimp only [opCur, curOut] at hcur50 ⊢; omega⟩
        · intro t4 v4 m4 hpost4 _
          apply wp_mem_wf; intro hwf4
          dsimp only [copy18OverlapSpec] at hpost4
          rcases hpost4 with ⟨rfl, rfl, hcop18, hmod4⟩
          have hL4 := loc_modif_outFootprint_noDict hL3 hbDst_lt (by dsimp only [opCur]; omega)
            (by dsimp only [opCur, curOut] at hcur50 ⊢; omega) hmod4
          have hK4 := pk_link hK3 hmod4
          have hnext4 : m₀.nextblock + 28 ≤ m4.nextblock := Nat.le_trans hnext3 hmod4.unch.nextblock
          have hConsts4 := consts_of_modif_dst hwf3 hConsts3 hmod4 hbInc hbDec hbRvl
          have hSrc4 : BytesIn m4 a.x.bSrc a.x.srcOff a.x.srcBytes :=
            hmod4.bytesIn hwf3 hSrc3 fun _ _ _ ⟨hEq, h1, h2⟩ => by
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact hne hEq
              · dsimp only [opCur] at h1; omega
              · rw [hcap_eq] at hcur50; dsimp only [opCur, curOut] at h2 hcur50; omega
          have hW4 := hmod4.rangePerm hwf3 hW3 fun _ _ _ => trivial
          have hHist_pre4 : BytesIn m4 a.x.bDst lowOff (a.x.prefixBytes ++ curOut) :=
            hmod4.bytesIn hwf3 hHist3 fun _ _ _ ⟨_, h1, _⟩ => by
              rw [hhist_len] at *; dsimp only [lowOff, lowPrefixOff, posCur, opCur] at *; omega
          have hcop_ml : BytesIn m4 a.x.bDst opCur (applyMatch (a.x.prefixBytes ++ curOut) offset mlShort) := by
            have h1 : (copyMatchOut prefSlice 18).take mlShort = applyMatch (a.x.prefixBytes ++ curOut) offset mlShort := by
              have h2 := applyMatch_take (hist := a.x.prefixBytes ++ curOut) (offset := offset)
                (ml := mlShort) (k := 18) (by rw [hhist_len]; omega) hmlS_le
              unfold applyMatch at h2
              rw [ite_eq_right (by omega : offset ≠ 0)] at h2
              simpa [prefSlice, hhist_len, applyMatch, show offset ≠ 0 by omega] using h2
            have hlen18 : (copyMatchOut prefSlice 18).length = 18 := by
              have h := applyMatch_length (hist := a.x.prefixBytes ++ curOut) (offset := offset) (ml := 18)
                (by rw [hhist_len]; omega)
              simpa [applyMatch, show offset ≠ 0 by omega, prefSlice, hhist_len] using h
            have hw := bytesIn_window hcop18 0 mlShort (by rw [hlen18]; omega)
            simpa [h1] using hw
          have hHist4 := bytesIn_prefix_extend hpre_le hHist_pre4 hcop_ml
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `pos += ml; continue;`
          refine wp_det det_seq (wp_det det_do ?_)
          have hpos_v4 : (vs2.set 22 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[13]? =
              some (some (.Vlong (Wrd.repr 64 posCur))) := by
            rw [List.getElem?_set_ne (by decide)]; exact hpos_v2
          have hml_v4 : (vs2.set 22 (some (.Vptr a.x.bDst (Ptrofs.repr opCur))))[19]? =
              some (some (.Vlong (Wrd.repr 64 mlShort))) := by
            rw [List.getElem?_set_ne (by decide)]; exact hml_v2
          have hev_ml4 := ev_loc_of_getElem? hL4 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v4
          refine wp_assignop_loc_at' (C := id) rfl hL4 (x := 378393) (by decide) rfl rfl rfl rfl
            hpos_v4 hev_ml4 (sem_u64_add ge.genvCenv m4) rfl fun m5 hL5 hst5 => ?_
          have hlink5 := local_store_link hst5
          have hwf5 := Mem.wf_store_of_success hwf4 hst5
          have hK5 := pk_link hK4 hlink5
          have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
          have hConsts5 := consts_of_local_store hwf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
          have hSrc5 := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
          have hHist5 := hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
          have hW5 := hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          let newOut := curOut ++ applyMatch (a.x.prefixBytes ++ curOut) offset mlShort
          have hnewOut_len : newOut.length = curOut.length + mlShort := by
            have := applyMatch_length (hist := a.x.prefixBytes ++ curOut) (offset := offset) (ml := mlShort)
              (by rw [hhist_len]; omega)
            simp [newOut, this]
          have hSteps5 : Lz4Steps a.x.prefixBytes a.x.srcBytes 0 [] ipAfterOff newOut := by
            refine Lz4Steps.step hSteps ?_
            simpa [newOut, curOut, List.append_assoc] using hStepShort
          have hL_end : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m5
              (frameFastNoDict a (some (a.x.srcOff + ipAfterOff))
                (some (a.x.prefixBytes.length + newOut.length))) := by
            refine loc_frameFastNoDict_drop hL5 fun i v hi hv => ?_
            change ((vs2.set 22 (some (.Vptr a.x.bDst (Ptrofs.repr opCur)))).set 13
              (some (.Vlong (Wrd.repr 64 (posCur + mlShort : Nat)))))[i]? = some (some v)
            by_cases hi13 : i = 13
            · subst hi13
              rw [List.getElem?_set_self (by simp [vs2, hL.frame.len]; decide)]
              have hpos_eq : posCur + mlShort = a.x.prefixBytes.length + newOut.length := by
                dsimp only [posCur]; omega
              dsimp only [frameFastNoDict] at hv; cases hv
              simp [hpos_eq]
            · rw [List.getElem?_set_ne (fun h => hi13 h.symm), List.getElem?_set_ne (by omega)]
              exact hsub2 i v hi (by
                match i with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => exact hv
                | 13 => exact absurd rfl hi13
                | _ + 16 => omega)
          refine wp_det det_continue_seq (wp_det det_continue_seq ?_)
          exact hCont.cont E0 m5
            ⟨rfl, ipAfterOff, newOut,
              ⟨by omega, by dsimp only [curOut] at hnewOut_len; omega,
                hSteps5, hHist5, hSrc5, hW5, hConsts5, hK5, hwf5, hnext5⟩,
              by omega, hL_end⟩ j hj
      · -- `offset < 8`: check `if (unlikely(pos + ml >= fastOendPos)) { writeOut; return 2; }` else tail!
        refine wp_det (det_val_if (b := false) (by simp [hoff8]; rfl)) (wp_det det_skip_seq ?_)
        refine wp_det det_if ?_
        have hpos_v2 := hsub2 13 _ (by omega) rfl
        have hfo_v2 := hsub2 14 _ (by omega) rfl
        have hev_pos2 := ev_loc_of_getElem? hL2 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl hpos_v2
        have hev_ml2 := ev_loc_of_getElem? hL2 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl hml_v2
        have hev_fo2 := ev_loc_of_getElem? hL2 (x := 106515537982901305999) (ty := T8) (by decide) rfl rfl rfl rfl rfl hfo_v2
        have hev_ge : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .One (.Ebinop .Oge
              (.Ebinop .Oadd (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 5462 T8) T8) T8)
              (.Evalof (.Evar 106515537982901305999 T8) T8) T17)
              (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
            (Val.ofBool (decide (a.fastOendPos ≤ posCur + mlShort))) :=
          ev_binop (ev_binop (ev_binop hev_pos2 hev_ml2 (sem_u64_add ge.genvCenv m2)) hev_fo2
            (semGe_u64 ge.genvCenv (a := posCur + mlShort) (b := a.fastOendPos)
              (by dsimp only [posCur, curOut]; omega) (by omega) m2))
            (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m2)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge) ?_
        by_cases hge : a.fastOendPos ≤ posCur + mlShort
        · refine wp_det (det_val_if (b := true) (by simp [hge]; rfl)) ?_
          exact fastNoDict_ret_safeMatch (by simpa [callCont] using hk) hValidFull (by omega)
            (by omega)
            (by dsimp only [mlShort]; omega) (by omega) hoff_lt hoff_le_hist hSteps hStepShort
            (by simpa [curOut, lowOff, List.append_assoc] using hHist2) hK2 hwf2 hL2
            (hsub2 0 _ (by omega) rfl) (hsub2 1 _ (by omega) rfl)
            (hsub2 7 _ (by omega) rfl) (hsub2 8 _ (by omega) rfl)
            (hsub2 9 _ (by omega) rfl) (hsub2 12 _ (by omega) rfl)
            hpos_v2 hoff_v2 hml_v2
        · refine wp_det (det_val_if (b := false) (by simp [hge]; rfl)) (wp_det det_skip_seq ?_)
          exact fastNoDictTail_ok S hS hC a e m₀ hValidFull k N hk hCont
            (by omega) (by dsimp only [mlShort]; omega)
            (by dsimp only [posCur, curOut] at hge ⊢; omega)
            hoff_lt hoff_le_hist hSteps hStepShort
            (by simpa [curOut, lowOff, List.append_assoc] using hHist2) hSrc2 hW2
            hConsts2 hK2 hwf2 hnext2 hL2 hsub2 hoff_v2 hml_v2 j hj

/-! ## Sub-statement 3: Full body of `sFastNoDictLoopBody` -/

set_option maxHeartbeats 400000 in
theorem fastNoDictLoopBody_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoopNoDictValid m₀ a) :
    TripleG (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_noDict e (fun _ _ _ => False)
      (FastNoDictInv a e m₀) sFastNoDictLoopBody
      (FastNoDictEndInv a e m₀) (FastNoDictExitInv a e m₀) (FastNoDictEndInv a e m₀) := by
  intro k N hk _ hCont t m hPre j hj
  rcases hPre with ⟨rfl, ipRel, out, hMem, hip23, hpos_lt, hL⟩
  rcases hMem with ⟨_, hout_le, hSteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩
  rcases hValidF with ⟨hValid0, hsrcPos, houtPos, hsrc23, hout64, hfo_le, hValidRest⟩
  have hValidFull : FastLoopNoDictValid m₀ a := ⟨hValid0, hsrcPos, houtPos, hsrc23, hout64, hfo_le, hValidRest⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, hsrc_hi, _, _, hpre_le, _, hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid0
  have hwf₀ := hL.wf₀
  mem_blocks hwf₀
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (by omega)).2
  have hsrc_end : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let posCur := a.x.prefixBytes.length + out.length
  let opCur := a.x.dstOff + out.length
  let lowOff := lowPrefixOff a.x
  let tok := a.x.srcBytes[ipRel]'(by omega)
  have htok_get : a.x.srcBytes[ipRel]? = some tok := List.getElem?_eq_getElem (by omega)
  -- Step 0: `unsigned const token = *ip++;`
  refine wp_det det_seq ?_
  refine step_read_byte_noDict (tokVar := 1463371293) rfl hL hwf hbSrc_lt hSrc (by omega) hsrc_end
    rfl (by decide) rfl rfl fun m1 m2 hst1 hst2 hL2 => ?_
  have hlink12 := link_comp (local_store_link hst1) (local_store_link hst2)
  have hwf1 := Mem.wf_store_of_success hwf hst1
  have hwf2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 := pk_link hK hlink12
  have hnext1 : m₀.nextblock + 28 ≤ m1.nextblock := Nat.le_trans hnext (local_store_link hst1).unch.nextblock
  have hnext2 : m₀.nextblock + 28 ≤ m2.nextblock := Nat.le_trans hnext1 (local_store_link hst2).unch.nextblock
  have hConsts1 := consts_of_local_store hwf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hConsts2 := consts_of_local_store hwf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 := hlink12.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist2 := hlink12.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW2 := hlink12.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_skip_seq ?_
  -- Step 1: `size_t ll = token >> 4;` (slot 17)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_tok2 := ev_loc_of_getElem? hL2 (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ll0 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Oshr (.Evalof (.Evar 1463371293 T0) T0) (.Eval (.Vint (Wrd.repr 32 4)) T17) T0)
      (.Vint (Wrd.repr 32 (tok.toNat / 16))) :=
    ev_binop hev_tok2 (.esr_val _ _) (sem_shr4_u32 ge.genvCenv tok m2)
  have hll0_lt : tok.toNat / 16 < 16 := by have := tok.toNat_lt; omega
  refine wp_set_loc_at' (C := id) rfl hL2 (x := 5461) (by decide) rfl rfl rfl rfl
    hev_ll0 (semCast_u32_to_u64 (tok.toNat / 16) (by omega) m2) rfl fun m3 hL3 hst3 => ?_
  have hlink3 := local_store_link hst3
  have hwf3 := Mem.wf_store_of_success hwf2 hst3
  have hK3 := pk_link hK2 hlink3
  have hnext3 : m₀.nextblock + 28 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hConsts3 := consts_of_local_store hwf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hSrc3 := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hHist3 := hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hW3 := hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Steps 2 & 3: two `assert(...)` -> `((void)0)`
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq
    (wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_)))))
  -- Step 4: `if (unlikely(ll == 15)) { ... } else { ... }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ll3 := ev_loc_of_getElem? hL3 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15_3 : Cstrategy.EvalSimpleRvalue ge e m3
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl) (.esr_val _ _) rfl
  have hev_ll_eq15 : Cstrategy.EvalSimpleRvalue ge e m3
      (.Ebinop .One (.Ebinop .Oeq (.Evalof (.Evar 5461 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (tok.toNat / 16 = 15))) :=
    ev_binop (ev_binop hev_ll3 hev_15_3 (sem_u64_eq_u32 ge.genvCenv (a := tok.toNat / 16) (u := 15) (by omega) (by omega) m3))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m3)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ll_eq15) ?_
  by_cases hll15 : tok.toNat / 16 = 15
  · -- Branch `ll == 15`: long literals
    refine wp_det (det_val_if (b := true) (by simp [hll15]; rfl)) ?_
    -- `tokenPos = ip - 1;` (slot 20 = 406324696925725)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_ip3 := ev_loc_of_getElem? hL3 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_tokPos3 : Cstrategy.EvalSimpleRvalue ge e m3
        (.Ebinop .Osub (.Evalof (.Evar 5714 T3) T3) (.Eval (.Vint (Wrd.repr 32 1)) T17) T3)
        (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) := by
      refine ev_binop hev_ip3 (.esr_val _ _) ?_
      have h := semSub_T3_int ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + (ipRel + 1) : Nat) : Int)) (d := 1)
        ⟨by omega, by omega⟩ m3
      rwa [show ((a.x.srcOff + (ipRel + 1) : Nat) : Int) - 1 = ((a.x.srcOff + ipRel : Nat) : Int) by omega] at h
    refine wp_set_loc_at' (C := id) rfl hL3 (x := 406324696925725) (by decide) rfl rfl rfl rfl
      hev_tokPos3 rfl rfl fun m4 hL4 hst4 => ?_
    have hlink4 := local_store_link hst4
    have hwf4 := Mem.wf_store_of_success hwf3 hst4
    have hK4 := pk_link hK3 hlink4
    have hnext4 : m₀.nextblock + 28 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
    have hConsts4 := consts_of_local_store hwf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
    have hSrc4 := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
    have hHist4 := hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
    have hW4 := hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- `addl = read_variable_length(&ip, iend - 15);` (slot 21 = 22336330)
    refine wp_det det_seq (wp_det det_do ?_)
    obtain ⟨hip_ld4, hip_va4⟩ := ip_cell_of_loc_noDict hL4 rfl
    have hev_rvl_fn : Cstrategy.EvalSimpleRvalue ge e m4
        (.Evalof (.Evar 1691798189863696612596647700043441051 T41) T41)
        (.Vptr read_variable_length_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL4.get_none (by decide)) symb_read_variable_length) rfl rfl rfl
    have hev_aip4 : Cstrategy.EvalSimpleRvalue ge e m4 (.Eaddrof (.Evar 5714 T3) T37)
        (.Vptr (m₀.nextblock + 9) Ptrofs.zero) :=
      ev_addrof (lv_local (hL4.get (by decide) rfl rfl))
    have hev_iend4 := ev_loc_of_getElem? hL4 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_15_4 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl) (.esr_val _ _) rfl
    have hev_ilim4 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T3)
        (.Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length - 15 : Nat) : Int))) := by
      refine ev_binop hev_iend4 hev_15_4 ?_
      have h := semSub_T3_uint ge.genvCenv (b := a.x.bSrc) (s := (a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) (u := 15) (by omega) m4
      rwa [show ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) - ((15 : Nat) : Int) =
          ((a.x.srcOff + a.x.srcBytes.length - 15 : Nat) : Int) by omega] at h
    let rvlLen := a.x.srcBytes.length - 15 - (ipRel + 1)
    let rvlSlice := (a.x.srcBytes.drop (ipRel + 1)).take rvlLen
    have hrvl_len : rvlSlice.length = rvlLen := by simp [rvlSlice, rvlLen]; omega
    have hrvl_in : BytesIn m4 a.x.bSrc ((a.x.srcOff + (ipRel + 1) : Nat) : Int) rvlSlice := by
      have hw := bytesIn_window hSrc4 (ipRel + 1) rvlLen (by dsimp only [rvlLen]; omega)
      rwa [show (a.x.srcOff : Int) + ((ipRel + 1 : Nat) : Int) = ((a.x.srcOff + (ipRel + 1) : Nat) : Int) by omega] at hw
    refine wp_call_ok (c := ctx S hS) (fd := fdC_read_variable_length) (sp := readVarLenSpecC)
      (C := fun r => .Eassign (.Evar 22336330 T8) r T8) rfl rfl hev_rvl_fn
      (evl_cons hev_aip4 rfl (evl_cons hev_ilim4 rfl evl_nil))
      (findFunct_ptr fptr_read_variable_length) rfl (read_variable_length_ok S hS) ?_
    refine ⟨⟨m₀.nextblock + 9, 0, a.x.bSrc, a.x.srcOff + (ipRel + 1),
      a.x.srcOff + a.x.srcBytes.length - 15, rvlSlice⟩, ?_, ?_⟩
    · dsimp only [readVarLenSpecC]
      have hsrc_lt31 : a.x.srcBytes.length < 2 ^ 31 := by have := (hsrc_valid hsrcPos).1; omega
      exact ⟨rfl, hip_ld4, hip_va4, by bomega, by bomega, hConsts4.rvlErr,
        hrvl_in, by rw [hrvl_len]; dsimp only [rvlLen]; omega,
        weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega),
        weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega),
        by omega, by omega, by omega,
        by rw [hrvl_len]; dsimp only [rvlLen, rvlErrorVal]; omega⟩
    · intro t5 v5 m5 hpost5 _
      apply wp_mem_wf; intro hwf5
      dsimp only [readVarLenSpecC] at hpost5
      rcases hpost5 with ⟨rfl, hmod5, hrvl_res⟩
      cases hsp : readVarLenSpec rvlSlice with
      | none =>
        rw [hsp] at hrvl_res
        rcases hrvl_res with ⟨rfl, _⟩
        have hK5 := pk_link hK4 hmod5
        have hL5 := loc_of_rvl_ip_noDict_none hL4 hmod5
        have hConsts5 : Lz4Consts m5 :=
          ⟨fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.inc32 i hi),
            fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.dec64 i hi),
            load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts4.rvlErr⟩
        refine wp_set_loc_at' (C := id) rfl hL5 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
        have hK6 := pk_link hK5 (local_store_link hst6)
        have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hnext4 hmod5.unch.nextblock)) hst6
        refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_if ?_)))
        have hev_addl6 := ev_loc_of_getElem? hL6 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl6 : Cstrategy.EvalSimpleRvalue ge e m6
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (lv_global (hL6.get_none (by decide)) symb_rvl_error) rfl rfl rfl
            (by dsimp only [Mem.loadv]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_addl6 hev_rvl6 rfl) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact fastNoDict_ret_err (by simpa [callCont] using hk) (Or.inl rfl) (by decide) hK6 hL6
      | some p =>
        rcases p with ⟨addl, consumed⟩
        rw [hsp] at hrvl_res
        rcases hrvl_res with ⟨rfl, hldIp5⟩
        have hrb := readVarLenSpec_bounds hsp
        have hsrc_lt31 : a.x.srcBytes.length < 2 ^ 31 := by have := (hsrc_valid hsrcPos).1; omega
        have haddl_le : addl < 255 * consumed := hrb.2.2
        have hK5 := pk_link hK4 hmod5
        have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hmod5.unch.nextblock
        let ipAfterLL := ipRel + 1 + consumed
        have hldIp5' : Mem.load .Mptr m5 (m₀.nextblock + 9) 0 =
            some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterLL))) := by
          have heq : (a.x.srcOff : Int) + ((ipRel : Int) + 1) + (consumed : Int) =
              ((a.x.srcOff + ipAfterLL : Nat) : Int) := by dsimp only [ipAfterLL]; omega
          simpa [heq] using hldIp5
        have hL5 := loc_of_rvl_ip_noDict hL4 hmod5 hldIp5'
        have hConsts5 : Lz4Consts m5 :=
          ⟨fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.inc32 i hi),
            fun i hi => load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.dec64 i hi),
            load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts4.rvlErr⟩
        have hSrc5 := hmod5.bytesIn hwf4 hSrc4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hHist5 := hmod5.bytesIn hwf4 hHist4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hW5 := hmod5.rangePerm hwf4 hW4 fun _ _ _ => trivial
        refine wp_set_loc_at' (C := id) rfl hL5 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
        have hlink6 := local_store_link hst6
        have hwf6 := Mem.wf_store_of_success hwf5 hst6
        have hK6 := pk_link hK5 hlink6
        have hnext6 : m₀.nextblock + 28 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
        have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
        have hSrc6 := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
        have hHist6 := hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
        have hW6 := hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl == rvl_error)` -> false
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_addl6 := ev_loc_of_getElem? hL6 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl6 : Cstrategy.EvalSimpleRvalue ge e m6
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 (2 ^ 64 - 1 : Nat))) :=
          ev_load (lv_global (hL6.get_none (by decide)) symb_rvl_error) rfl rfl rfl
            (by dsimp only [Mem.loadv]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_addl6 hev_rvl6 (sem_u64_eq ge.genvCenv (by omega) (by omega) m6)) ?_
        refine wp_det (det_val_if (b := false) (by simp [show addl ≠ 2 ^ 64 - 1 by omega]; rfl))
          (wp_det det_skip_seq ?_)
        -- `ll += addl;` (slot 17)
        refine wp_det det_seq (wp_det det_do ?_)
        let llLong := 15 + addl
        have hadd_ll6 : semBinaryOperation ge.genvCenv .Oadd
            (.Vlong (Wrd.repr 64 (tok.toNat / 16))) T8 (.Vlong (Wrd.repr 64 addl)) T8 m6 =
            some (.Vlong (Wrd.repr 64 llLong)) := by
          have h := sem_u64_add ge.genvCenv (a := tok.toNat / 16) (b := addl) m6
          rwa [show tok.toNat / 16 + addl = llLong by dsimp only [llLong]; omega] at h
        refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5461) (by decide) rfl rfl rfl rfl
          rfl hev_addl6 hadd_ll6 rfl fun m7 hL7 hst7 => ?_
        have hlink7 := local_store_link hst7
        have hwf7 := Mem.wf_store_of_success hwf6 hst7
        have hK7 := pk_link hK6 hlink7
        have hnext7 : m₀.nextblock + 28 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
        have hConsts7 := consts_of_local_store hwf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
        have hSrc7 := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
        have hHist7 := hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
        have hW7 := hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if ((ll + 64 > oendPos - pos) || (ll + 64 > (size_t)(iend - ip))) { ip = tokenPos; break; }`
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_ll7 := ev_loc_of_getElem? hL7 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_oendP7 := ev_loc_of_getElem? hL7 (x := 6348820804504) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_pos7 := ev_loc_of_getElem? hL7 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ll64 : Cstrategy.EvalSimpleRvalue ge e m7
            (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T8)
            (.Vlong (Wrd.repr 64 (llLong + 64 : Nat))) :=
          ev_binop hev_ll7 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := llLong) (k := 64) (by omega) (by omega) m7)
        have hev_remO : Cstrategy.EvalSimpleRvalue ge e m7
            (.Ebinop .Osub (.Evalof (.Evar 6348820804504 T8) T8) (.Evalof (.Evar 378393 T8) T8) T8)
            (.Vlong (Wrd.repr 64 (outCap a.x - out.length : Nat))) := by
          refine ev_binop hev_oendP7 hev_pos7 ?_
          have h := sem_u64_sub ge.genvCenv (a := a.x.prefixBytes.length + outCap a.x) (b := posCur)
            (by dsimp only [posCur]; omega) m7
          rwa [show a.x.prefixBytes.length + outCap a.x - posCur = outCap a.x - out.length by
            dsimp only [posCur]; omega] at h
        have hev_g1 : Cstrategy.EvalSimpleRvalue ge e m7
            (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T8)
              (.Ebinop .Osub (.Evalof (.Evar 6348820804504 T8) T8) (.Evalof (.Evar 378393 T8) T8) T8) T17)
            (Val.ofBool (decide (outCap a.x - out.length < llLong + 64))) :=
          ev_binop hev_ll64 hev_remO (semGt_u64 ge.genvCenv (by omega) (by omega) m7)
        have hBreak7 : Wp (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) j E0
            (.State fn_LZ4_decompress_fastloop_noDict
              (.Ssequence (.Sdo (.Eassign (.Evar 5714 T3) (.Evalof (.Evar 406324696925725 T3) T3) T3)) .Sbreak)
              (.Kseq (dropSeq 5 (match headSeq 4 sFastNoDictLoopBody with | .Sifthenelse _ s _ => s | s => s))
                (.Kseq sFastNoDictAfterOffset k)) e m7) := by
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_tp7 := ev_loc_of_getElem? hL7 (x := 406324696925725) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          refine wp_set_loc_at' (C := id) rfl hL7 (x := 5714) (by decide) rfl rfl rfl rfl
            hev_tp7 rfl rfl fun m8 hL8 hst8 => ?_
          have hlink8 := local_store_link hst8
          have hwf8 := Mem.wf_store_of_success hwf7 hst8
          have hK8 := pk_link hK7 hlink8
          have hnext8 : m₀.nextblock + 28 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
          have hConsts8 := consts_of_local_store hwf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
          have hSrc8 := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
          have hHist8 := hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
          have hW8 := hlink8.rangePerm hwf7 hW7 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_break_seq (wp_det det_break_seq ?_)))
          have hL_brk : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m8
              (frameFastNoDict a (some (a.x.srcOff + ipRel)) (some posCur)) := by
            refine loc_frameFastNoDict_drop hL8 fun i v hi hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => exact hv
            | _ + 16 => omega
          exact hCont.brk E0 m8
            ⟨rfl, ipRel, out,
              ⟨by omega, hout_le, hSteps, hHist8, hSrc8, hW8, hConsts8, hK8, hwf8, hnext8⟩,
              by omega, hL_brk⟩ j hj
        by_cases hg1 : outCap a.x - out.length < llLong + 64
        · refine wp_seqor_at (C := id) rfl hev_g1 (b := true) (by simp [hg1]; rfl) ?_
          refine wp_det (det_val_if (b := true) rfl) hBreak7
        · refine wp_seqor_at (C := id) rfl hev_g1 (b := false) (by simp [hg1]; rfl) ?_
          have hev_iend7 := ev_loc_of_getElem? hL7 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_ip7 := ev_loc_of_getElem? hL7 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_remI : Cstrategy.EvalSimpleRvalue ge e m7
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
              (.Vlong (Wrd.repr 64 (a.x.srcBytes.length - ipAfterLL : Nat))) := by
            have hsub : Cstrategy.EvalSimpleRvalue ge e m7
                (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
                (.Vlong (Wrd.repr 64 (a.x.srcBytes.length - ipAfterLL : Nat))) := by
              refine ev_binop hev_iend7 hev_ip7 ?_
              have h := semSub_T3 ge.genvCenv m7 a.x.bSrc
                ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) ((a.x.srcOff : Int) + (ipAfterLL : Int))
              rwa [show ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int)) - ((a.x.srcOff : Int) + (ipAfterLL : Int)) =
                  ((a.x.srcBytes.length - ipAfterLL : Nat) : Int) by omega] at h
            exact ev_cast hsub rfl
          have hev_g2 : Cstrategy.EvalSimpleRvalue ge e m7
              (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T8)
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
              (Val.ofBool (decide (a.x.srcBytes.length - ipAfterLL < llLong + 64))) :=
            ev_binop hev_ll64 hev_remI (semGt_u64 ge.genvCenv (by omega) (by omega) m7)
          by_cases hg2 : a.x.srcBytes.length - ipAfterLL < llLong + 64
          · simp only [hg2, decide_true] at hev_g2
            refine wp_paren_at (C := id) rfl hev_g2 rfl ?_
            refine wp_det (det_val_if (b := true) rfl) hBreak7
          · simp only [hg2, decide_false] at hev_g2
            refine wp_paren_at (C := id) rfl hev_g2 rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
            -- `LZ4_wildCopy64(base + pos, ip, base + pos + ll);`
            refine wp_det det_seq (wp_det det_do ?_)
            have hwc_b := wildCopyLen_bounds 64 (by omega) opCur llLong
            let wcLen := wildCopyLen 64 opCur (opCur + llLong)
            let wcBytes := (a.x.srcBytes.drop ipAfterLL).take wcLen
            have hwc_len : wcBytes.length = wcLen := by simp [wcBytes]; omega
            have hwc_in : BytesIn m7 a.x.bSrc ((a.x.srcOff + ipAfterLL : Nat) : Int) wcBytes := by
              have hw := bytesIn_window hSrc7 ipAfterLL wcLen (by omega)
              rwa [show (a.x.srcOff : Int) + (ipAfterLL : Int) = ((a.x.srcOff + ipAfterLL : Nat) : Int) by omega] at hw
            have hev_wc_fn : Cstrategy.EvalSimpleRvalue ge e m7
                (.Evalof (.Evar 20582611155677804448206703 T32) T32)
                (.Vptr LZ4_wildCopy64_blk Ptrofs.zero) :=
              ev_ref (lv_global (hL7.get_none (by decide)) symb_LZ4_wildCopy64) rfl rfl rfl
            have hev_base7 := ev_loc_of_getElem? hL7 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_op7 : Cstrategy.EvalSimpleRvalue ge e m7
                (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
                (.Vptr a.x.bDst (Ptrofs.repr opCur)) := by
              refine ev_binop hev_base7 hev_pos7 ?_
              have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowOff) (u := posCur) (by omega) m7
              rwa [show (lowOff : Int) + (posCur : Int) = (opCur : Int) by
                dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega] at h
            have hev_opEnd7 : Cstrategy.EvalSimpleRvalue ge e m7
                (.Ebinop .Oadd (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
                  (.Evalof (.Evar 5461 T8) T8) T3)
                (.Vptr a.x.bDst (Ptrofs.repr ((opCur + llLong : Nat) : Int))) := by
              refine ev_binop hev_op7 hev_ll7 ?_
              have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := llLong) (by omega) m7
              rwa [show (opCur : Int) + (llLong : Int) = ((opCur + llLong : Nat) : Int) by omega] at h
            refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_wildCopy64) (sp := wildCopyDisjointSpec 64)
              (C := id) rfl rfl hev_wc_fn
              (evl_cons hev_op7 rfl (evl_cons hev_ip7 rfl (evl_cons hev_opEnd7 rfl evl_nil)))
              (findFunct_ptr fptr_LZ4_wildCopy64) rfl (LZ4_wildCopy64_disjoint_ok S hS hC) ?_
            refine ⟨⟨a.x.bDst, opCur, a.x.bSrc, a.x.srcOff + ipAfterLL, opCur + llLong, wcBytes⟩, ?_, ?_⟩
            · dsimp only [wildCopyDisjointSpec]
              refine ⟨rfl, hwc_len, hwc_in,
                rangePerm_sub hW7 (by dsimp only [opCur]; omega) (by rw [hwc_len]; dsimp only [opCur]; omega),
                weakValid_of_rangePerm_le hW7 (by dsimp only [opCur]; omega) (by dsimp only [opCur]; omega) (by omega),
                ?_, by rw [hwc_len]; dsimp only [opCur]; omega, by rw [hwc_len]; omega, by dsimp only [opCur]; omega⟩
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact Or.inl hne
              · exact Or.inr (Or.inl (by rw [hwc_len]; dsimp only [opCur]; omega))
              · exact Or.inr (Or.inr (by rw [hwc_len]; rw [hcap_eq] at hg1; dsimp only [opCur]; omega))
            · intro t8 v8 m8 hpost8 _
              apply wp_mem_wf; intro hwf8
              dsimp only [wildCopyDisjointSpec] at hpost8
              rcases hpost8 with ⟨rfl, rfl, hwc_dst8, hmod8⟩
              rw [hwc_len] at hmod8
              have hL8_raw := loc_modif_outFootprint_noDict hL7 hbDst_lt (by dsimp only [opCur]; omega)
                (by dsimp only [opCur]; omega) hmod8
              have hL8 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m8
                  (frameFastNoDict a (some (a.x.srcOff + ipAfterLL)) (some posCur) (some tok) (some llLong)) := by
                refine loc_weaken_vals hL8_raw rfl fun i v hv => ?_
                let baseF := frameFastNoDict a (some (a.x.srcOff + ipRel)) (some posCur)
                have hbaseLen : baseF.length = 28 := rfl
                change (((((((baseF.set 9 (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipRel + 1)))))).set 16
                    (some (.Vint (Wrd.repr 32 tok.toNat)))).set 17
                    (some (.Vlong (Wrd.repr 64 (tok.toNat / 16))))).set 20
                    (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))))).set 9
                    (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterLL))))).set 21
                    (some (.Vlong (Wrd.repr 64 addl)))).set 17
                    (some (.Vlong (Wrd.repr 64 llLong))))[i]? = some (some v)
                match i with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 =>
                  repeat rw [List.getElem?_set_ne (by decide)]
                  exact hv
                | 9 =>
                  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
                      List.getElem?_set_self (by simp [hbaseLen])]
                  exact hv
                | 16 =>
                  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
                      List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
                      List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp [hbaseLen])]
                  exact hv
                | 17 =>
                  rw [List.getElem?_set_self (by simp [hbaseLen])]
                  exact hv
                | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => cases hv
                | _ + 28 => cases hv
              have hK8 := pk_link hK7 hmod8
              have hnext8 : m₀.nextblock + 28 ≤ m8.nextblock := Nat.le_trans hnext7 hmod8.unch.nextblock
              have hConsts8 := consts_of_modif_dst hwf7 hConsts7 hmod8 hbInc hbDec hbRvl
              have hSrc8 : BytesIn m8 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                hmod8.bytesIn hwf7 hSrc7 fun _ _ _ ⟨hEq, h1, h2⟩ => by
                  rcases hdisj hsrcPos houtPos with hne | hle | hge
                  · exact hne hEq
                  · dsimp only [opCur] at h1; omega
                  · rw [← hcap_eq] at hge; dsimp only [opCur] at h2; omega
              have hW8 := hmod8.rangePerm hwf7 hW7 fun _ _ _ => trivial
              have hHist_pre8 : BytesIn m8 a.x.bDst lowOff (a.x.prefixBytes ++ out) :=
                hmod8.bytesIn hwf7 hHist7 fun _ _ _ ⟨_, h1, _⟩ => by
                  simp only [List.length_append] at *; dsimp only [lowOff, lowPrefixOff, opCur] at *; omega
              let lits := (a.x.srcBytes.drop ipAfterLL).take llLong
              have hlits_in8 : BytesIn m8 a.x.bDst opCur lits := by
                have hw := bytesIn_window hwc_dst8 0 llLong (by rw [hwc_len]; dsimp only [wcLen]; have := hwc_b.1; omega)
                have ht : (wcBytes.drop 0).take llLong = lits := by
                  simp only [List.drop_zero, wcBytes, lits, List.take_take]
                  rw [Nat.min_eq_left hwc_b.1]
                have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
                rw [ht, h0] at hw
                exact hw
              have hHist8 := bytesIn_prefix_extend hpre_le hHist_pre8 hlits_in8
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `ip += ll;` (slot 9)
              refine wp_det det_seq (wp_det det_do ?_)
              have hev_ll8 := ev_loc_of_getElem? hL8 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
              have hadd_ip8 : semBinaryOperation ge.genvCenv .Oadd
                  (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterLL))) T3 (.Vlong (Wrd.repr 64 llLong)) T8 m8 =
                  some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + llLong)))) := by
                have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc)
                  (s := (a.x.srcOff : Int) + (ipAfterLL : Int)) (u := llLong) (by omega) m8
                rwa [show ((a.x.srcOff : Int) + (ipAfterLL : Int)) + (llLong : Int) =
                    ((a.x.srcOff + (ipAfterLL + llLong) : Nat) : Int) by omega] at h
              refine wp_assignop_loc_at' (C := id) rfl hL8 (x := 5714) (by decide) rfl rfl rfl rfl
                rfl hev_ll8 hadd_ip8 rfl fun m9 hL9 hst9 => ?_
              have hlink9 := local_store_link hst9
              have hwf9 := Mem.wf_store_of_success hwf8 hst9
              have hK9 := pk_link hK8 hlink9
              have hnext9 : m₀.nextblock + 28 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
              have hConsts9 := consts_of_local_store hwf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
              have hSrc9 := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
              have hHist9 := hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
              have hW9 := hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `pos += ll;` (slot 13)
              refine wp_det det_seq (wp_det det_do ?_)
              have hev_ll9 := ev_loc_of_getElem? hL9 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
              refine wp_assignop_loc_at' (C := id) rfl hL9 (x := 378393) (by decide) rfl rfl rfl rfl
                rfl hev_ll9 (sem_u64_add ge.genvCenv m9) rfl fun m10 hL10 hst10 => ?_
              have hlink10 := local_store_link hst10
              have hwf10 := Mem.wf_store_of_success hwf9 hst10
              have hK10 := pk_link hK9 hlink10
              have hnext10 : m₀.nextblock + 28 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
              have hConsts10 := consts_of_local_store hwf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
              have hSrc10 := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
              have hHist10 := hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
              have hW10 := hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `offset = LZ4_readLE16(ip);` (slot 18)
              refine wp_det det_seq (wp_det det_do ?_)
              let b0 := a.x.srcBytes[ipAfterLL + llLong]'(by omega)
              let b1 := a.x.srcBytes[ipAfterLL + llLong + 1]'(by omega)
              have hb0_get : a.x.srcBytes[ipAfterLL + llLong]? = some b0 := List.getElem?_eq_getElem (by omega)
              have hb1_get : a.x.srcBytes[ipAfterLL + llLong + 1]? = some b1 := List.getElem?_eq_getElem (by omega)
              have h2bytes : BytesIn m10 a.x.bSrc ((a.x.srcOff + (ipAfterLL + llLong) : Nat) : Int) [b0, b1] := by
                have hw := bytesIn_window hSrc10 (ipAfterLL + llLong) 2 (by omega)
                have htake : (a.x.srcBytes.drop (ipAfterLL + llLong)).take 2 = [b0, b1] := by
                  have h1 := list_drop_cons (xs := a.x.srcBytes) (i := ipAfterLL + llLong) (by omega)
                  have h2 := list_drop_cons (xs := a.x.srcBytes) (i := ipAfterLL + llLong + 1) (by omega)
                  rw [h1, h2]; rfl
                rw [htake] at hw
                rwa [show (a.x.srcOff : Int) + ((ipAfterLL + llLong : Nat) : Int) =
                    ((a.x.srcOff + (ipAfterLL + llLong) : Nat) : Int) by omega] at hw
              have hev_le16_fn : Cstrategy.EvalSimpleRvalue ge e m10
                  (.Evalof (.Evar 5166975125284867034991 T27) T27) (.Vptr LZ4_readLE16_blk Ptrofs.zero) :=
                ev_ref (lv_global (hL10.get_none (by decide)) symb_LZ4_readLE16) rfl rfl rfl
              have hev_ip10 := ev_loc_of_getElem? hL10 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
              refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_readLE16) (sp := read16Spec)
                (C := fun r => .Eassign (.Evar 100100273112 T8) r T8) rfl rfl hev_le16_fn
                (evl_cons hev_ip10 rfl evl_nil)
                (findFunct_ptr fptr_LZ4_readLE16) rfl (LZ4_readLE16_ok S hS hC) ?_
              refine ⟨⟨a.x.bSrc, a.x.srcOff + (ipAfterLL + llLong), b0, b1⟩, ?_, ?_⟩
              · dsimp only [read16Spec]; exact ⟨rfl, h2bytes, by omega⟩
              · intro t11 v11 m11 hpost11 _
                apply wp_mem_wf; intro hwf11
                dsimp only [read16Spec] at hpost11
                rcases hpost11 with ⟨rfl, rfl, hpure11⟩
                have hle16_eq : le16 b0 b1 = readLE16Nat b0 b1 := by unfold le16 readLE16Nat; omega
                have hle16_lt : readLE16Nat b0 b1 < 65536 := by
                  unfold readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
                have hL11 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m11 _ :=
                  (loc_modifies (fp := fun _ _ => False) hL10 (Mem.unchangedOn_mono hpure11.unch fun _ _ _ _ => trivial) (fun _ _ _ h => h.elim)).mono fun _ _ h => by
                    rcases h with h | h; exact h; exact h.elim
                have hK11 := pk_link hK10 hpure11
                have hnext11 : m₀.nextblock + 28 ≤ m11.nextblock := Nat.le_trans hnext10 hpure11.unch.nextblock
                have hConsts11 : Lz4Consts m11 :=
                  ⟨fun i hi => load_unchanged hpure11.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts10.inc32 i hi),
                    fun i hi => load_unchanged hpure11.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts10.dec64 i hi),
                    load_unchanged hpure11.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) hConsts10.rvlErr⟩
                have hSrc11 := hpure11.bytesIn hwf10 hSrc10 fun _ _ _ => trivial
                have hHist11 := hpure11.bytesIn hwf10 hHist10 fun _ _ _ => trivial
                have hW11 := hpure11.rangePerm hwf10 hW10 fun _ _ _ => trivial
                rw [hle16_eq]
                refine wp_set_loc_at' (C := id) rfl hL11 (x := 100100273112) (by decide) rfl rfl rfl rfl
                  (.esr_val _ _) (semCast_u16_to_u64 _ hle16_lt m11) rfl fun m12 hL12 hst12 => ?_
                have hlink12' := local_store_link hst12
                have hwf12 := Mem.wf_store_of_success hwf11 hst12
                have hK12 := pk_link hK11 hlink12'
                have hnext12 : m₀.nextblock + 28 ≤ m12.nextblock := Nat.le_trans hnext11 hlink12'.unch.nextblock
                have hConsts12 := consts_of_local_store hwf₀ hConsts0 hConsts11 (Nat.le_trans (Nat.le_add_right _ _) hnext11) hst12
                have hSrc12 := hlink12'.bytesIn hwf11 hSrc11 fun _ _ _ => hbSrc_lt
                have hHist12 := hlink12'.bytesIn hwf11 hHist11 fun _ _ _ => hbDst_lt
                have hW12 := hlink12'.rangePerm hwf11 hW11 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `ip += 2;` (slot 9)
                refine wp_det det_do ?_
                have hadd2 : semBinaryOperation ge.genvCenv .Oadd
                    (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + llLong)))) T3
                    (.Vint (Wrd.repr 32 2)) T17 m12 =
                    some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + llLong + 2)))) := by
                  have h := semAdd_T3_int ge.genvCenv (b := a.x.bSrc)
                    (s := (a.x.srcOff : Int) + ((ipAfterLL : Int) + (llLong : Int))) (d := 2) ⟨by omega, by omega⟩ m12
                  rwa [show ((a.x.srcOff : Int) + ((ipAfterLL : Int) + (llLong : Int))) + 2 =
                      ((a.x.srcOff + (ipAfterLL + llLong + 2) : Nat) : Int) by omega] at h
                refine wp_assignop_loc_at' (C := id) rfl hL12 (x := 5714) (by decide) rfl rfl rfl rfl
                  rfl (.esr_val _ _) hadd2 rfl fun m13 hL13 hst13 => ?_
                have hlink13 := local_store_link hst13
                have hwf13 := Mem.wf_store_of_success hwf12 hst13
                have hK13 := pk_link hK12 hlink13
                have hnext13 : m₀.nextblock + 28 ≤ m13.nextblock := Nat.le_trans hnext12 hlink13.unch.nextblock
                have hConsts13 := consts_of_local_store hwf₀ hConsts0 hConsts12 (Nat.le_trans (Nat.le_add_right _ _) hnext12) hst13
                have hSrc13 := hlink13.bytesIn hwf12 hSrc12 fun _ _ _ => hbSrc_lt
                have hHist13 := hlink13.bytesIn hwf12 hHist12 fun _ _ _ => hbDst_lt
                have hW13 := hlink13.rangePerm hwf12 hW12 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                have hlits_len : lits.length = llLong := by simp [lits]; omega
                have hdecLL : DecodeLen a.x.srcBytes (tok.toNat / 16) (ipRel + 1) llLong ipAfterLL := by
                  unfold DecodeLen
                  rw [ite_eq_right (by omega : ¬ (tok.toNat / 16 < 15))]
                  exact ⟨addl, consumed, readVarLenSpec_of_take hsp, rfl, rfl⟩
                exact fastNoDictAfterOffset_ok S hS hC a e m₀ hValidFull k N hk hCont
                  (by omega) htok_get hdecLL rfl (by omega) hb0_get hb1_get rfl
                  (by rw [List.length_append, hlits_len]; omega) hSteps
                  (by simpa [List.append_assoc] using hHist13) hSrc13 hW13
                  hConsts13 hK13 hwf13 hnext13 hL13
                  (fun i v hi hv => by
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => exact hv
                    | 13 =>
                      have hpos_eq : posCur + llLong = a.x.prefixBytes.length + (out ++ lits).length := by
                        rw [List.length_append, hlits_len]; dsimp only [posCur]; omega
                      dsimp only [frameFastNoDict] at hv
                      cases hv
                      change some (some (Val.Vlong (Wrd.repr 64 ((posCur + llLong : Nat) : Int)))) =
                        some (some (Val.Vlong (Wrd.repr 64 ((a.x.prefixBytes.length + (out ++ lits).length : Nat) : Int))))
                      rw [hpos_eq]
                    | _ + 16 => omega)
                  rfl rfl j hj
  · -- Branch `ll < 15`: short literals via 16-byte `memcpy` + `LZ4_readLE16`
    refine wp_det (det_val_if (b := false) (by simp [hll15]; rfl)) ?_
    let llShort := tok.toNat / 16
    have hllS_le : llShort ≤ 14 := by dsimp only [llShort]; omega
    -- `memcpy(base + pos, ip, 16);`
    refine wp_det det_seq (wp_det det_do ?_)
    let mcBytes := (a.x.srcBytes.drop (ipRel + 1)).take 16
    have hmc_len : mcBytes.length = 16 := by simp [mcBytes]; omega
    have hmc_in : BytesIn m3 a.x.bSrc ((a.x.srcOff + (ipRel + 1) : Nat) : Int) mcBytes := by
      have hw := bytesIn_window hSrc3 (ipRel + 1) 16 (by omega)
      rwa [show (a.x.srcOff : Int) + ((ipRel + 1 : Nat) : Int) = ((a.x.srcOff + (ipRel + 1) : Nat) : Int) by omega] at hw
    have hev_mc_fn : Cstrategy.EvalSimpleRvalue ge e m3
        (.Evalof (.Evar 105649365910 T25) T25) (.Vptr memcpy_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL3.get_none (by decide)) symb_memcpy) rfl rfl rfl
    have hev_base3 := ev_loc_of_getElem? hL3 (x := 20562571) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_pos3 := ev_loc_of_getElem? hL3 (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ip3 := ev_loc_of_getElem? hL3 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op3 : Cstrategy.EvalSimpleRvalue ge e m3
        (.Ebinop .Oadd (.Evalof (.Evar 20562571 T3) T3) (.Evalof (.Evar 378393 T8) T8) T3)
        (.Vptr a.x.bDst (Ptrofs.repr opCur)) := by
      refine ev_binop hev_base3 hev_pos3 ?_
      have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := lowOff) (u := posCur) (by omega) m3
      rwa [show (lowOff : Int) + (posCur : Int) = (opCur : Int) by
        dsimp only [lowOff, lowPrefixOff, posCur, opCur]; omega] at h
    refine wp_call_ok (c := ctx S hS) (fd := fdC_memcpy) (sp := memcpySpec)
      (C := id) rfl rfl hev_mc_fn
      (evl_cons hev_op3 rfl (evl_cons hev_ip3 rfl (evl_cons (.esr_val _ _) rfl evl_nil)))
      (findFunct_ptr fptr_memcpy) rfl (memcpy_ok S hC) ?_
    refine ⟨⟨a.x.bDst, opCur, a.x.bSrc, a.x.srcOff + (ipRel + 1), mcBytes⟩, ?_, ?_⟩
    · dsimp only [memcpySpec]
      refine ⟨by simp [hmc_len]; rfl, hmc_in,
        rangePerm_sub hW3 (by dsimp only [opCur]; omega) (by rw [hmc_len]; dsimp only [opCur, posCur] at hpos_lt ⊢; omega),
        weakValid_of_rangePerm_le hW3 (by dsimp only [opCur]; omega) (by dsimp only [opCur]; omega) (by omega),
        weakValid_of_bytesIn hSrc3 (by omega) (by omega) (by omega),
        ?_, by rw [hmc_len]; dsimp only [opCur, posCur] at hpos_lt ⊢; omega, by rw [hmc_len]; omega⟩
      rcases hdisj hsrcPos houtPos with hne | hle | hge
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by rw [hmc_len]; dsimp only [opCur]; omega))
      · exact Or.inr (Or.inr (by rw [hmc_len]; rw [hcap_eq] at hfo_le; dsimp only [opCur, posCur] at hpos_lt ⊢; omega))
    · intro t4 v4 m4 hpost4 _
      apply wp_mem_wf; intro hwf4
      dsimp only [memcpySpec] at hpost4
      rcases hpost4 with ⟨rfl, rfl, hmc_dst4, hmod4⟩
      rw [hmc_len] at hmod4
      have hL4 := loc_modif_outFootprint_noDict hL3 hbDst_lt (by dsimp only [opCur]; omega)
        (by dsimp only [opCur, posCur] at hpos_lt ⊢; omega) hmod4
      have hK4 := pk_link hK3 hmod4
      have hnext4 : m₀.nextblock + 28 ≤ m4.nextblock := Nat.le_trans hnext3 hmod4.unch.nextblock
      have hConsts4 := consts_of_modif_dst hwf3 hConsts3 hmod4 hbInc hbDec hbRvl
      have hSrc4 : BytesIn m4 a.x.bSrc a.x.srcOff a.x.srcBytes :=
        hmod4.bytesIn hwf3 hSrc3 fun _ _ _ ⟨hEq, h1, h2⟩ => by
          rcases hdisj hsrcPos houtPos with hne | hle | hge
          · exact hne hEq
          · dsimp only [opCur] at h1; omega
          · rw [← hcap_eq] at hge; dsimp only [opCur, posCur] at h2 hpos_lt; omega
      have hW4 := hmod4.rangePerm hwf3 hW3 fun _ _ _ => trivial
      have hHist_pre4 : BytesIn m4 a.x.bDst lowOff (a.x.prefixBytes ++ out) :=
        hmod4.bytesIn hwf3 hHist3 fun _ _ _ ⟨_, h1, _⟩ => by
          simp only [List.length_append] at *; dsimp only [lowOff, lowPrefixOff, opCur] at *; omega
      let lits := (a.x.srcBytes.drop (ipRel + 1)).take llShort
      have hlits_in4 : BytesIn m4 a.x.bDst opCur lits := by
        have hw := bytesIn_window hmc_dst4 0 llShort (by rw [hmc_len]; omega)
        have ht : mcBytes.take llShort = lits := by
          simp [mcBytes, lits, List.take_take, Nat.min_eq_left (by omega : llShort ≤ 16)]
        simpa [ht] using hw
      have hHist4 := bytesIn_prefix_extend hpre_le hHist_pre4 hlits_in4
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- `offset = LZ4_readLE16(ip + ll);` (slot 18)
      refine wp_det det_seq (wp_det det_do ?_)
      let b0 := a.x.srcBytes[ipRel + 1 + llShort]'(by omega)
      let b1 := a.x.srcBytes[ipRel + 1 + llShort + 1]'(by omega)
      have hb0_get : a.x.srcBytes[ipRel + 1 + llShort]? = some b0 := List.getElem?_eq_getElem (by omega)
      have hb1_get : a.x.srcBytes[ipRel + 1 + llShort + 1]? = some b1 := List.getElem?_eq_getElem (by omega)
      have h2bytes : BytesIn m4 a.x.bSrc ((a.x.srcOff + (ipRel + 1 + llShort) : Nat) : Int) [b0, b1] := by
        have hw := bytesIn_window hSrc4 (ipRel + 1 + llShort) 2 (by omega)
        have htake : (a.x.srcBytes.drop (ipRel + 1 + llShort)).take 2 = [b0, b1] := by
          have h1 := list_drop_cons (xs := a.x.srcBytes) (i := ipRel + 1 + llShort) (by omega)
          have h2 := list_drop_cons (xs := a.x.srcBytes) (i := ipRel + 1 + llShort + 1) (by omega)
          rw [h1, h2]; rfl
        rw [htake] at hw
        rwa [show (a.x.srcOff : Int) + ((ipRel + 1 + llShort : Nat) : Int) =
            ((a.x.srcOff + (ipRel + 1 + llShort) : Nat) : Int) by omega] at hw
      have hev_le16_fn : Cstrategy.EvalSimpleRvalue ge e m4
          (.Evalof (.Evar 5166975125284867034991 T27) T27) (.Vptr LZ4_readLE16_blk Ptrofs.zero) :=
        ev_ref (lv_global (hL4.get_none (by decide)) symb_LZ4_readLE16) rfl rfl rfl
      have hev_ip4 := ev_loc_of_getElem? hL4 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ll4 := ev_loc_of_getElem? hL4 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ip_ll : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .Oadd (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 5461 T8) T8) T3)
          (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipRel + 1 + llShort)))) := by
        refine ev_binop hev_ip4 hev_ll4 ?_
        have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc) (s := (a.x.srcOff : Int) + ((ipRel : Int) + 1)) (u := llShort) (by omega) m4
        rwa [show ((a.x.srcOff : Int) + ((ipRel : Int) + 1)) + (llShort : Int) =
            ((a.x.srcOff + (ipRel + 1 + llShort) : Nat) : Int) by omega] at h
      refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_readLE16) (sp := read16Spec)
        (C := fun r => .Eassign (.Evar 100100273112 T8) r T8) rfl rfl hev_le16_fn
        (evl_cons hev_ip_ll rfl evl_nil)
        (findFunct_ptr fptr_LZ4_readLE16) rfl (LZ4_readLE16_ok S hS hC) ?_
      refine ⟨⟨a.x.bSrc, a.x.srcOff + (ipRel + 1 + llShort), b0, b1⟩, ?_, ?_⟩
      · dsimp only [read16Spec]; exact ⟨rfl, h2bytes, by omega⟩
      · intro t5 v5 m5 hpost5 _
        apply wp_mem_wf; intro hwf5
        dsimp only [read16Spec] at hpost5
        rcases hpost5 with ⟨rfl, rfl, hpure5⟩
        have hle16_eq : le16 b0 b1 = readLE16Nat b0 b1 := by unfold le16 readLE16Nat; omega
        have hle16_lt : readLE16Nat b0 b1 < 65536 := by
          unfold readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
        have hL5 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m5 _ :=
          (loc_modifies (fp := fun _ _ => False) hL4 (Mem.unchangedOn_mono hpure5.unch fun _ _ _ _ => trivial) (fun _ _ _ h => h.elim)).mono fun _ _ h => by
            rcases h with h | h; exact h; exact h.elim
        have hK5 := pk_link hK4 hpure5
        have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hpure5.unch.nextblock
        have hConsts5 : Lz4Consts m5 :=
          ⟨fun i hi => load_unchanged hpure5.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts4.inc32 i hi),
            fun i hi => load_unchanged hpure5.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts4.dec64 i hi),
            load_unchanged hpure5.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) hConsts4.rvlErr⟩
        have hSrc5 := hpure5.bytesIn hwf4 hSrc4 fun _ _ _ => trivial
        have hHist5 := hpure5.bytesIn hwf4 hHist4 fun _ _ _ => trivial
        have hW5 := hpure5.rangePerm hwf4 hW4 fun _ _ _ => trivial
        rw [hle16_eq]
        refine wp_set_loc_at' (C := id) rfl hL5 (x := 100100273112) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) (semCast_u16_to_u64 _ hle16_lt m5) rfl fun m6 hL6 hst6 => ?_
        have hlink6 := local_store_link hst6
        have hwf6 := Mem.wf_store_of_success hwf5 hst6
        have hK6 := pk_link hK5 hlink6
        have hnext6 : m₀.nextblock + 28 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
        have hConsts6 := consts_of_local_store hwf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
        have hSrc6 := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
        have hHist6 := hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
        have hW6 := hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `ip += ll + 2;` (slot 9)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ll6 := ev_loc_of_getElem? hL6 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ll2 : Cstrategy.EvalSimpleRvalue ge e m6
            (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 2)) T17) T8)
            (.Vlong (Wrd.repr 64 (llShort + 2 : Nat))) :=
          ev_binop hev_ll6 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := llShort) (k := 2) (by omega) (by omega) m6)
        have hadd_ip6 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipRel + 1)))) T3
            (.Vlong (Wrd.repr 64 (llShort + 2 : Nat))) T8 m6 =
            some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipRel + 1 + llShort + 2)))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc) (s := (a.x.srcOff : Int) + ((ipRel : Int) + 1))
            (u := llShort + 2) (by omega) m6
          rwa [show ((a.x.srcOff : Int) + ((ipRel : Int) + 1)) + ((llShort + 2 : Nat) : Int) =
              ((a.x.srcOff + (ipRel + 1 + llShort + 2) : Nat) : Int) by omega] at h
        refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5714) (by decide) rfl rfl rfl rfl
          rfl hev_ll2 hadd_ip6 rfl fun m7 hL7 hst7 => ?_
        have hlink7 := local_store_link hst7
        have hwf7 := Mem.wf_store_of_success hwf6 hst7
        have hK7 := pk_link hK6 hlink7
        have hnext7 : m₀.nextblock + 28 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
        have hConsts7 := consts_of_local_store hwf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
        have hSrc7 := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
        have hHist7 := hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
        have hW7 := hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `pos += ll;` (slot 13)
        refine wp_det det_do ?_
        have hev_ll7 := ev_loc_of_getElem? hL7 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_assignop_loc_at' (C := id) rfl hL7 (x := 378393) (by decide) rfl rfl rfl rfl
          rfl hev_ll7 (sem_u64_add ge.genvCenv m7) rfl fun m8 hL8 hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 := Mem.wf_store_of_success hwf7 hst8
        have hK8 := pk_link hK7 hlink8
        have hnext8 : m₀.nextblock + 28 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
        have hConsts8 := consts_of_local_store hwf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
        have hSrc8 := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
        have hHist8 := hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
        have hW8 := hlink8.rangePerm hwf7 hW7 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        have hlits_len : lits.length = llShort := by simp [lits]; omega
        have hdecLL : DecodeLen a.x.srcBytes (tok.toNat / 16) (ipRel + 1) llShort (ipRel + 1) := by
          unfold DecodeLen
          rw [ite_eq_left (by omega : tok.toNat / 16 < 15)]
          exact ⟨rfl, rfl⟩
        exact fastNoDictAfterOffset_ok S hS hC a e m₀ hValidFull k N hk hCont
          (by omega) htok_get hdecLL rfl (by omega) hb0_get hb1_get rfl
          (by
            have : out.length + 64 ≤ outCap a.x := by omega
            rw [List.length_append, hlits_len]; omega) hSteps
          (by simpa [List.append_assoc] using hHist8) hSrc8 hW8
          hConsts8 hK8 hwf8 hnext8 hL8
          (fun i v hi hv => by
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => exact hv
            | 13 =>
              have hpos_eq : posCur + llShort = a.x.prefixBytes.length + (out ++ lits).length := by
                rw [List.length_append, hlits_len]; dsimp only [posCur]; omega
              dsimp only [frameFastNoDict] at hv
              cases hv
              change some (some (Val.Vlong (Wrd.repr 64 ((posCur + llShort : Nat) : Int)))) =
                some (some (Val.Vlong (Wrd.repr 64 ((a.x.prefixBytes.length + (out ++ lits).length : Nat) : Int))))
              rw [hpos_eq]
            | _ + 16 => omega)
          rfl rfl j hj

/-! ## Sub-statement 4: `do ... while` loop + full `LZ4_decompress_fastloop_noDict` -/

private theorem eFastNoDictLoopCond_eq :
    eFastNoDictLoopCond =
      .Ebinop .One (.Ebinop .Oand
        (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
        (.Ebinop .Olt (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17 := rfl

theorem fastNoDictDoWhile_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoopNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoopNoDictValid m₀ a) :
    TripleG (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_noDict e (fun _ _ _ => False)
      (FastNoDictInv a e m₀) sFastNoDictDoWhile
      (FastNoDictExitInv a e m₀) (fun _ _ => False) (fun _ _ => False) := by
  rw [sFastNoDictDoWhile_eq]
  refine tripleG_dowhile
    (Qv := fun v t m =>
      ∃ b : Bool, v = Val.ofBool b ∧
        (b = true → FastNoDictInv a e m₀ t m) ∧
        (b = false → FastNoDictExitInv a e m₀ t m))
    (fastNoDictLoopBody_triple S hS hC a e m₀ hValidF) ?_ ?_
  · intro k n hk t m hJ
    rcases hJ with ⟨rfl, ipRel, out, hSeq, hip_lt, hL⟩
    have hSeq' := hSeq
    obtain ⟨hValid, hsrcPos, houtPos, hsrc23, hout64, hfo_le, _⟩ := hValidF
    obtain ⟨_, _, _, _, _, _, _, _, hpre_le, _, hsrc_valid, hout_valid, _⟩ := hValid
    obtain ⟨_, hout_le, _, _, hSrc, _, _, _, _, _⟩ := hSeq
    have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
    have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
    have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
    let fastIend := a.x.srcOff + a.x.srcBytes.length - 23
    let posCur := a.x.prefixBytes.length + out.length
    have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fi := ev_loc_of_getElem? hL (x := 340245907620495) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_pos := ev_loc_of_getElem? hL (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fo := ev_loc_of_getElem? hL (x := 106515537982901305999) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hw_ip : Mem.weakValidPointer m a.x.bSrc ((a.x.srcOff + ipRel : Nat) : Int) = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    have hw_fi : Mem.weakValidPointer m a.x.bSrc ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23) = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    let b1 := decide (((a.x.srcOff + ipRel : Nat) : Int) < ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23))
    let b2 := decide (posCur < a.fastOendPos)
    have hlt_ip : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
        (Val.ofBool b1) :=
      ev_binop hev_ip hev_fi
        (semLt_T3 ge.genvCenv
          (x := ((a.x.srcOff + ipRel : Nat) : Int))
          (y := (a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_ip hw_fi)
    have hlt_pos : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Olt (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17)
        (Val.ofBool b2) :=
      ev_binop hev_pos hev_fo (semLt_u64 ge.genvCenv (by omega) (by omega) m)
    have hev_cond' : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .One (.Ebinop .Oand
          (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
          (.Ebinop .Olt (.Evalof (.Evar 378393 T8) T8) (.Evalof (.Evar 106515537982901305999 T8) T8) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) (Val.ofBool (b1 && b2)) :=
      ev_binop (ev_binop hlt_ip hlt_pos (sem_and_ofBool ge.genvCenv b1 b2 m))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv (b1 && b2) m)
    intro j hj
    rw [eFastNoDictLoopCond_eq]
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_cond') ?_
    refine hk (Val.ofBool (b1 && b2)) E0 m ⟨b1 && b2, rfl, fun ht => ?_, fun _ => ?_⟩ j hj
    · have hb1 : b1 = true := by cases h1b : b1 <;> simp_all
      have hb2 : b2 = true := by cases h2b : b2 <;> simp_all
      have hip23 : ipRel + 23 < a.x.srcBytes.length := by
        have := of_decide_eq_true hb1; omega
      have hpos2 : posCur < a.fastOendPos := of_decide_eq_true hb2
      exact ⟨rfl, ipRel, out, hSeq', hip23, hpos2, hL⟩
    · exact ⟨rfl, ipRel, out, hSeq', hip_lt, hL⟩
  · rintro v t m ⟨b, rfl, ht, hf⟩
    exact ⟨b, by cases b <;> rfl, ht, hf⟩

/-- Standalone body proof of `LZ4_decompress_fastloop_noDict`. -/
theorem LZ4_decompress_fastloop_noDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_fastloop_noDict fastLoopNoDictSpec := by
  intro m₀ args a ⟨hargs, hValidF⟩ hflat n
  subst hargs
  step_entry LZ4_decompress_fastloop_noDict
  have hValidFull : FastLoopNoDictValid m₀ a := hValidF
  rcases hValidF with ⟨hValid0, hsrcPos, houtPos, hsrc23, hout64, hfo_le,
    hneIpOp, hneIpOff, hneIpMl, hneOpOff, hneOpMl, hneOffMl, hdisjPtr,
    hip_ld0, hop_ld0, hvaIp0, hvaOp0, hvaOff0, hvaMl0⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, hpre_le, hpre0, hsrc_valid, hout_valid,
    hw_src0, hw_dst0, hw_low0, _, _, _⟩ := hValid0
  mem_blocks hwf₀
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hcap_pos : 0 < a.x.outputSize.toNat := by omega
  have hsrc_end : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdst_end : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaIp0).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaOp0).2
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (by omega)).2
  have hL0 : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m _ :=
    hL.mono (fun _ _ h => h.elim)
  have hlink0 : Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m₀ m :=
    ⟨Mem.unchangedOn_mono hL.fr (fun _ _ h _ => ⟨h, fun f => f⟩), hK⟩
  have hConsts1 : Lz4Consts m :=
    ⟨fun i hi => hlink0.load hwf₀ (hConsts0.inc32 i hi) (fun _ _ _ => by bomega),
      fun i hi => hlink0.load hwf₀ (hConsts0.dec64 i hi) (fun _ _ _ => by bomega),
      hlink0.load hwf₀ hConsts0.rvlErr (fun _ _ _ => by bomega)⟩
  have hSrc0 : BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes :=
    hlink0.bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (fun _ _ _ => hbSrc_lt)
  have hHist0 : BytesIn m a.x.bDst (lowPrefixOff a.x) (a.x.prefixBytes ++ []) := by
    simpa using hlink0.bytesIn hwf₀ hpre0 (fun _ _ _ => hbDst_lt)
  have hW0 : Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true := by
    rw [hcap_eq]; exact hlink0.rangePerm hwf₀ (hout_valid houtPos).1 (fun _ _ _ => trivial)
  have hip_ld : Mem.load .Mptr m a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff)) :=
    hlink0.load hwf₀ hip_ld0 (fun _ _ _ => hbIp_lt)
  have hop_ld : Mem.load .Mptr m a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff)) :=
    hlink0.load hwf₀ hop_ld0 (fun _ _ _ => hbOp_lt)
  -- Step 0: `ip = *ipPtr;` (slot 9)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr0 := ev_loc_of_getElem? hL0 (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Ederef (.Evalof (.Evar 1534539346 T37) T37) T3) T3)
      (.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff)) :=
    ev_load (lv_deref hev_ipPtr0) rfl rfl rfl
      (by dsimp only [Mem.loadv]; rw [show (Ptrofs.repr 0).unsigned = 0 from rfl]; exact hip_ld)
  refine wp_set_loc_at' (C := id) rfl hL0 (x := 5714) (by decide) rfl rfl rfl rfl
    hev_ip0 rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 := Mem.wf_store_of_success hwf hst1
  have hK1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 28 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hop_ld1 := hlink1.load hwf hop_ld (fun _ _ _ => hbOp_lt)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 1: `dst = *opPtr;` (slot 10)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dst1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Evalof (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3) T3)
      (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff)) :=
    ev_load (lv_deref hev_opPtr1) rfl rfl rfl
      (by dsimp only [Mem.loadv]; rw [show (Ptrofs.repr 0).unsigned = 0 from rfl]; exact hop_ld1)
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 382733) (by decide) rfl rfl rfl rfl
    hev_dst1 rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 28 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 2: `prefixSize = (size_t)((const BYTE*)dst - lowPrefix);` (slot 11)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_dst2 := ev_loc_of_getElem? hL2 (x := 382733) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low2 := ev_loc_of_getElem? hL2 (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ps2 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ecast (.Ebinop .Osub (.Ecast (.Evalof (.Evar 382733 T3) T3) T3)
        (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
      (.Vlong (Wrd.repr 64 a.x.prefixBytes.length)) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Osub (.Ecast (.Evalof (.Evar 382733 T3) T3) T3)
          (.Evalof (.Evar 27383283869156885 T3) T3) T15)
        (.Vlong (Wrd.repr 64 a.x.prefixBytes.length)) := by
      refine ev_binop (ev_cast hev_dst2 rfl) hev_low2 ?_
      have h := semSub_T3 ge.genvCenv m2 a.x.bDst a.x.dstOff (lowPrefixOff a.x)
      rwa [show (a.x.dstOff : Int) - (lowPrefixOff a.x : Int) = (a.x.prefixBytes.length : Int) by
        dsimp only [lowPrefixOff]; omega] at h
    exact ev_cast hsub rfl
  refine wp_set_loc_at' (C := id) rfl hL2 (x := 1415057619352872665) (by decide) rfl rfl rfl rfl
    hev_ps2 rfl rfl fun m3 hL3 hst3 => ?_
  have hlink3 := local_store_link hst3
  have hwf3 := Mem.wf_store_of_success hwf2 hst3
  have hK3 := pk_link hK2 hlink3
  have hnext3 : m₀.nextblock + 28 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 3: `base = dst - prefixSize;` (slot 12)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_dst3 := ev_loc_of_getElem? hL3 (x := 382733) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ps3 := ev_loc_of_getElem? hL3 (x := 1415057619352872665) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_base3 : Cstrategy.EvalSimpleRvalue ge e m3
      (.Ebinop .Osub (.Evalof (.Evar 382733 T3) T3) (.Evalof (.Evar 1415057619352872665 T8) T8) T3)
      (.Vptr a.x.bDst (Ptrofs.repr (lowPrefixOff a.x))) := by
    refine ev_binop hev_dst3 hev_ps3 ?_
    have h := semSub_T3_u64 ge.genvCenv (b := a.x.bDst) (s := a.x.dstOff) (u := a.x.prefixBytes.length) (by omega) m3
    rwa [show (a.x.dstOff : Int) - (a.x.prefixBytes.length : Int) = (lowPrefixOff a.x : Int) by
      dsimp only [lowPrefixOff]; omega] at h
  refine wp_set_loc_at' (C := id) rfl hL3 (x := 20562571) (by decide) rfl rfl rfl rfl
    hev_base3 rfl rfl fun m4 hL4 hst4 => ?_
  have hlink4 := local_store_link hst4
  have hwf4 := Mem.wf_store_of_success hwf3 hst4
  have hK4 := pk_link hK3 hlink4
  have hnext4 : m₀.nextblock + 28 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 4: `pos = prefixSize;` (slot 13)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ps4 := ev_loc_of_getElem? hL4 (x := 1415057619352872665) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL4 (x := 378393) (by decide) rfl rfl rfl rfl
    hev_ps4 rfl rfl fun m5 hL5 hst5 => ?_
  have hlink5 := local_store_link hst5
  have hwf5 := Mem.wf_store_of_success hwf4 hst5
  have hK5 := pk_link hK4 hlink5
  have hnext5 : m₀.nextblock + 28 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 5: `fastOendPos = (size_t)(fastOend - lowPrefix);` (slot 14)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_fo5 := ev_loc_of_getElem? hL5 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low5 := ev_loc_of_getElem? hL5 (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_fop5 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3)
        (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
      (.Vlong (Wrd.repr 64 a.fastOendPos)) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3)
          (.Evalof (.Evar 27383283869156885 T3) T3) T15)
        (.Vlong (Wrd.repr 64 a.fastOendPos)) := by
      refine ev_binop hev_fo5 hev_low5 ?_
      have h := semSub_T3 ge.genvCenv m5 a.x.bDst ((lowPrefixOff a.x : Int) + (a.fastOendPos : Int)) (lowPrefixOff a.x)
      rwa [show ((lowPrefixOff a.x : Int) + (a.fastOendPos : Int)) - (lowPrefixOff a.x : Int) =
          (a.fastOendPos : Int) by omega] at h
    exact ev_cast hsub rfl
  refine wp_set_loc_at' (C := id) rfl hL5 (x := 106515537982901305999) (by decide) rfl rfl rfl rfl
    hev_fop5 rfl rfl fun m6 hL6 hst6 => ?_
  have hlink6 := local_store_link hst6
  have hwf6 := Mem.wf_store_of_success hwf5 hst6
  have hK6 := pk_link hK5 hlink6
  have hnext6 : m₀.nextblock + 28 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 6: `oendPos = (size_t)(oend - lowPrefix);` (slot 15)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_oend6 := ev_loc_of_getElem? hL6 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low6 := ev_loc_of_getElem? hL6 (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_oep6 : Cstrategy.EvalSimpleRvalue ge e m6
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3)
        (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
      (.Vlong (Wrd.repr 64 (a.x.prefixBytes.length + outCap a.x))) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m6
        (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3)
          (.Evalof (.Evar 27383283869156885 T3) T3) T15)
        (.Vlong (Wrd.repr 64 (a.x.prefixBytes.length + outCap a.x))) := by
      refine ev_binop hev_oend6 hev_low6 ?_
      have h := semSub_T3 ge.genvCenv m6 a.x.bDst ((a.x.dstOff : Int) + (outCap a.x : Int)) (lowPrefixOff a.x)
      rwa [show ((a.x.dstOff : Int) + (outCap a.x : Int)) - (lowPrefixOff a.x : Int) =
          ((a.x.prefixBytes.length + outCap a.x : Nat) : Int) by dsimp only [lowPrefixOff]; omega] at h
    exact ev_cast hsub rfl
  refine wp_set_loc_at' (C := id) rfl hL6 (x := 6348820804504) (by decide) rfl rfl rfl rfl
    hev_oep6 rfl rfl fun m7 hL7 hst7 => ?_
  have hlink17 : Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m m7 :=
    link_comp hlink1 (link_comp hlink2 (link_comp hlink3 (link_comp hlink4
      (link_comp hlink5 (link_comp hlink6 (local_store_link hst7))))))
  have hwf7 := Mem.wf_store_of_success hwf6 hst7
  have hK7 := pk_link hK6 (local_store_link hst7)
  have hnext7 : m₀.nextblock + 28 ≤ m7.nextblock := Nat.le_trans hnext6 (local_store_link hst7).unch.nextblock
  have hConsts7 : Lz4Consts m7 :=
    ⟨fun i hi => hlink17.load hwf (hConsts1.inc32 i hi) (fun _ _ _ => by bomega),
      fun i hi => hlink17.load hwf (hConsts1.dec64 i hi) (fun _ _ _ => by bomega),
      hlink17.load hwf hConsts1.rvlErr (fun _ _ _ => by bomega)⟩
  have hSrc7 := hlink17.bytesIn hwf hSrc0 (fun _ _ _ => hbSrc_lt)
  have hHist7 := hlink17.bytesIn hwf hHist0 (fun _ _ _ => hbDst_lt)
  have hW7 := hlink17.rangePerm hwf hW0 (fun _ _ _ => trivial)
  have hL7_clean : Loc ge fn_LZ4_decompress_fastloop_noDict e m₀ (outFootprint a.x) m7
      (frameFastNoDict a (some (a.x.srcOff + 0)) (some (a.x.prefixBytes.length + ([] : List UInt8).length))) := by
    refine loc_frameFastNoDict_drop hL7 fun i v hi hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 14 | 15 => exact hv
    | 9 =>
      dsimp only [frameFastNoDict] at hv; cases hv
      change some (some (Val.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff))) =
        some (some (Val.Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + 0 : Nat) : Int))))
      simp [Nat.add_zero]
    | 13 =>
      dsimp only [frameFastNoDict] at hv; cases hv
      change some (some (Val.Vlong (Wrd.repr 64 a.x.prefixBytes.length))) =
        some (some (Val.Vlong (Wrd.repr 64 ((a.x.prefixBytes.length + ([] : List UInt8).length : Nat) : Int))))
      simp
    | _ + 16 => omega
  have hMem7 : FastNoDictMemInv a m₀ m7 0 [] :=
    ⟨by omega, by simp, .refl 0 [], hHist7, hSrc7, hW7, hConsts7, hK7, hwf7, hnext7⟩
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 7: `if (likely(ip < fastIend) && likely(pos < fastOendPos)) do { ... } while (...);`
  refine wp_det det_seq ?_
  have hExitCont : ∀ t' m', FastNoDictExitInv a e m₀ t' m' →
      WpA (ctx S hS) (fun t v m' => FastLoopNoDictPost a m₀ m' t v) n t'
        (.State fn_LZ4_decompress_fastloop_noDict .Sskip
          (.Kseq (dropSeq 8 fn_LZ4_decompress_fastloop_noDict.fnBody) .Kstop) e m') := by
    rintro _ m' ⟨rfl, ipRel', out', hMem', hip_lt', hL'⟩ j' _
    exact wp_det det_skip_seq (fastNoDict_ret_ok hValidFull hMem' hip_lt' hL')
  refine wp_det det_if ?_
  let fastIend := a.x.srcOff + a.x.srcBytes.length - 23
  have hev_ip7 := ev_loc_of_getElem? hL7_clean (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_fi7 := ev_loc_of_getElem? hL7_clean (x := 340245907620495) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hw_ip7 : Mem.weakValidPointer m7 a.x.bSrc ((a.x.srcOff + 0 : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc7 (by omega) (by omega) (by omega)
  have hw_fi7 : Mem.weakValidPointer m7 a.x.bSrc ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23) = true :=
    weakValid_of_bytesIn hSrc7 (by omega) (by omega) (by omega)
  have hev_lhs7 : Cstrategy.EvalSimpleRvalue ge e m7
      (.Ebinop .One (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (((a.x.srcOff + 0 : Nat) : Int) < ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23)))) :=
    ev_binop (ev_binop hev_ip7 hev_fi7
      (semLt_T3 ge.genvCenv
        (x := ((a.x.srcOff + 0 : Nat) : Int))
        (y := (a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_ip7 hw_fi7))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m7)
  by_cases h1 : ((a.x.srcOff + 0 : Nat) : Int) < ((a.x.srcOff : Int) + (a.x.srcBytes.length : Int) - 23)
  · simp only [h1, decide_true] at hev_lhs7
    refine wp_seqand_at (C := id) rfl hev_lhs7 (b := true) rfl ?_
    have hev_pos7 := ev_loc_of_getElem? hL7_clean (x := 378393) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fo7 := ev_loc_of_getElem? hL7_clean (x := 106515537982901305999) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_rhs7 : Cstrategy.EvalSimpleRvalue ge e m7
        (.Ebinop .One (.Ebinop .Olt (.Evalof (.Evar 378393 T8) T8)
          (.Evalof (.Evar 106515537982901305999 T8) T8) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (a.x.prefixBytes.length + ([] : List UInt8).length < a.fastOendPos))) :=
      ev_binop (ev_binop hev_pos7 hev_fo7
        (semLt_u64 ge.genvCenv (by simp; omega) (by omega) m7))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m7)
    by_cases h2 : a.x.prefixBytes.length + ([] : List UInt8).length < a.fastOendPos
    · simp only [h2, decide_true] at hev_rhs7
      refine wp_paren_at (C := id) rfl hev_rhs7 rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      exact fastNoDictDoWhile_triple S hS hC a e m₀ hValidFull
        (.Kseq (dropSeq 8 fn_LZ4_decompress_fastloop_noDict.fnBody) .Kstop) n rfl
        (fun _ _ _ _ _ _ _ _ h => h.elim)
        { normal := hExitCont, brk := fun _ _ h => h.elim, cont := fun _ _ h => h.elim }
        E0 m7 ⟨rfl, 0, [], hMem7, by omega, h2, hL7_clean⟩ n (Nat.le_refl _)
    · simp only [h2, decide_false] at hev_rhs7
      refine wp_paren_at (C := id) rfl hev_rhs7 rfl ?_
      refine wp_det (det_val_if (b := false) rfl) ?_
      exact hExitCont E0 m7 ⟨rfl, 0, [], hMem7, by omega, hL7_clean⟩ n (Nat.le_refl _)
  · simp only [h1, decide_false] at hev_lhs7
    refine wp_seqand_at (C := id) rfl hev_lhs7 (b := false) rfl ?_
    refine wp_det (det_val_if (b := false) rfl) ?_
    exact hExitCont E0 m7 ⟨rfl, 0, [], hMem7, by omega, hL7_clean⟩ n (Nat.le_refl _)

/-- Standalone `Transport.SpecOK` theorem for `LZ4_decompress_fastloop_noDict`. -/
theorem LZ4_decompress_fastloop_noDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_fastloop_noDict
      (fastLoopNoDictSpec.full ge fdC_LZ4_decompress_fastloop_noDict) :=
  (LZ4_decompress_fastloop_noDict_body S hS hC).ok

end DecompressNoDict
end Lz4Proof
