import Lz4Proof.Decompress64k.SafeDecode

/-!
# Fast decode loop (`sFastDoWhile`) verification for `LZ4_decompress_generic` (`withPrefix64k`)

Verifies the `LZ4_FAST_DEC_LOOP=1` hot loop (`sFastLoopBody`, `do ... while ((ip < fastIend) & (op < fastOend))`)
on **all inputs** including malicious ones (`offset = 0`, huge lengths, truncated input, etc.):
- `fastMatchCopy_triple`: steps 11..17 (`LZ4_memcpy_using_offset` for both `offset = 0` and
  `1 ≤ offset < 16`, `LZ4_wildCopy64_overlap` for `offset ≥ 64`, `LZ4_wildCopy32_overlap` for
  `16 ≤ offset < 64`).
- `fastAfterOffset_triple`: steps 8..17 (`ml = token & 15`, `if (likely(ml != 15))` with inline
  `LZ4_copy18` shortcut, `else` with 1-byte extension fast path `2 × LZ4_memcpy(..., 32)` for
  `s ≤ 45 && offset ≥ 32` and `read_variable_length(&ip, iend - 6)` for `s == 255`,
  `goto safe_match_copy`, delegation to `fastMatchCopy_triple`).
- `fastLoopBody_triple` & `fastDoWhile_triple`: full fast-loop `do ... while` transitioning cleanly
  to `SafeEntryInv` on loop exit / `break`, `SafeMatchCopyInv` on `goto safe_match_copy`, or
  `ErrInv` on `goto _output_error`.
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Auxiliary arithmetic and match-copy lemmas for the streamlined fast loop -/

private theorem sem_u32_ne_i32 (ce : CompositeEnv) {a k : Nat}
    (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .One (.Vint (Wrd.repr 32 a)) T0 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (a ≠ k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T0 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T17 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vint (Wrd.repr 32 a)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 k)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cne (Wrd.repr 32 a) (Wrd.repr 32 k)) = Val.ofBool (decide (a ≠ k))
  congr 1
  simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
  by_cases h : a = k
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofInt] at ht
    omega

private theorem sem_u32_le_i32 (ce : CompositeEnv) {a k : Nat}
    (ha : a < 2 ^ 32) (hk : k < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Ole (.Vint (Wrd.repr 32 a)) T0 (.Vint (Wrd.repr 32 k)) T17 m =
      some (Val.ofBool (decide (a ≤ k))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T0 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T17 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vint (Wrd.repr 32 a)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T17 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 k)) := rfl
  rw [hc1, hc2]; dsimp only
  congr 1
  show Val.ofBool (Wrd.cmpu .Cle (Wrd.repr 32 a) (Wrd.repr 32 k)) = Val.ofBool (decide (a ≤ k))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu, Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
  have ha' : ((a : Int) % (2 ^ 32 : Int)).toNat = a := by omega
  have hk' : ((k : Int) % (2 ^ 32 : Int)).toNat = k := by omega
  change (!decide ((((k : Int) % (2 ^ 32 : Int)).toNat : Int) < (((a : Int) % (2 ^ 32 : Int)).toNat : Int))) =
    decide (a ≤ k)
  rw [ha', hk']
  by_cases h : a ≤ k <;> simp [h] <;> omega

private theorem sem_u64_lt (ce : CompositeEnv) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (m : Mem) :
    semBinaryOperation ce .Olt (.Vlong (Wrd.repr 64 a)) T8 (.Vlong (Wrd.repr 64 b)) T8 m =
      some (Val.ofBool (decide (a < b))) := by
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
  show Val.ofBool (Wrd.cmpu .Clt (Wrd.repr 64 a) (Wrd.repr 64 b)) = Val.ofBool (decide (a < b))
  congr 1
  simp only [Wrd.cmpu, Wrd.ltu,
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ a) (by omega : (a : Int) < 2 ^ 64),
    LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ b) (by omega : (b : Int) < 2 ^ 64)]
  by_cases h : a < b <;> simp [h] <;> omega

private theorem sem_u64_sub_neg1_u32 (ce : CompositeEnv) {k : Nat} (hk : k < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Osub (.Vlong (Wrd.repr 64 (-1))) T8 (.Vint (Wrd.repr 32 k)) T0 m =
      some (.Vlong (Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T8 T0 = SubCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T8 T0 = BinarithCase.l .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vlong (Wrd.repr 64 (-1))) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 (-1))) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 k)) T0 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 k)) := semCast_u32_to_u64 k hk m
  rw [hc1, hc2]; dsimp only
  apply congrArg (fun w => some (Val.Vlong w))
  show Wrd.sub (Wrd.repr 64 (-1)) (Wrd.repr 64 k) = Wrd.repr 64 ((rvlErrorVal - k : Nat) : Int)
  rw [sub_repr]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  unfold rvlErrorVal
  omega

private theorem sem_u32_add_u32 (ce : CompositeEnv) {a b : Nat} (m : Mem) :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 a)) T0 (.Vint (Wrd.repr 32 b)) T0 m =
      some (.Vint (Wrd.repr 32 (a + b))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T0 T0 = AddCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T0 T0 = BinarithCase.i .Unsigned from rfl]
  dsimp only [binarithType]
  have hc1 : semCast (.Vint (Wrd.repr 32 a)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 b)) T0 (.Tint .I32 .Unsigned noattr) m =
      some (.Vint (Wrd.repr 32 b)) := rfl
  rw [hc1, hc2]; dsimp only
  apply congrArg (fun w => some (Val.Vint w))
  show Wrd.add (Wrd.repr 32 a) (Wrd.repr 32 b) = Wrd.repr 32 (a + b)
  rw [add_repr]

private theorem readVarLenSpec_cons_255_local {b : UInt8} {rest : List UInt8}
    (hb : b.toNat = 255) :
    readVarLenSpec (b :: rest) = (readVarLenSpec rest).map fun (v, c) => (v + 255, c + 1) := by
  rw [readVarLenSpec.eq_def]
  simp only [hb, ite_true]
  cases readVarLenSpec rest with
  | none => rfl
  | some p => simp [Nat.add_comm]

/-- Two consecutive non-overlapping 32-byte copies (`LZ4_memcpy(op, match, 32)` followed by
    `LZ4_memcpy(op + 32, match + 32, 32)`) produce the exact 64-byte match output whenever
    `32 ≤ offset ≤ hist.length`, including overlapping matches (`32 ≤ offset < 64`). -/
private theorem memcpy32_twice_eq_applyMatch (hist : List UInt8) {offset ml : Nat}
    (hoff32 : 32 ≤ offset) (hoff_le : offset ≤ hist.length) (hml64 : ml ≤ 64) :
    let blk1 := (hist.drop (hist.length - offset)).take 32
    let blk2 := ((hist ++ blk1).drop (hist.length - offset + 32)).take 32
    (blk1 ++ blk2).take ml = applyMatch hist offset ml := by
  intro blk1 blk2
  have hblk1_len : blk1.length = 32 := by simp [blk1]; omega
  have hblk2_len : blk2.length = 32 := by simp [blk2, hblk1_len]; omega
  have hp_len : (hist.drop (hist.length - offset)).length = offset := by simp; omega
  have h64 : blk1 ++ blk2 = applyMatch hist offset 64 := by
    unfold applyMatch
    rw [ite_eq_right (by omega : offset ≠ 0)]
    let p := hist.drop (hist.length - offset)
    have hp_pos : 0 < p.length := by simp [p]; omega
    have hcm_eq : copyMatchOut p 64 = (periodicList p (p.length + 64)).drop p.length := by
      unfold copyMatchOut; rw [copyMatchAcc_eq_periodic p hp_pos 64]
    rw [hcm_eq]
    apply List.ext_getElem
    · rw [List.length_append, hblk1_len, hblk2_len, List.length_drop, periodicList_length]; omega
    · intro i hi1 hi2
      have hi64 : i < 64 := by rw [List.length_append, hblk1_len, hblk2_len] at hi1; omega
      have hget_rhs : ((periodicList p (p.length + 64)).drop p.length)[i]'hi2 =
          p[i % p.length]'(Nat.mod_lt _ hp_pos) := by
        simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range]
        rw [show (p.length + i) % p.length = i % p.length by rw [Nat.add_mod_left]]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hp_pos)]
        rfl
      rw [hget_rhs]
      by_cases hi32 : i < 32
      · rw [List.getElem_append_left (by omega)]
        simp only [blk1, List.getElem_take, List.getElem_drop, p]
        congr 1
        have hmod : i % offset = i := Nat.mod_eq_of_lt (by omega)
        simp [hp_len, hmod]
      · rw [List.getElem_append_right (by omega)]
        simp only [blk2, List.getElem_take, List.getElem_drop, hblk1_len]
        by_cases hioff : i < offset
        · have hlt : hist.length - offset + 32 + (i - 32) < hist.length := by omega
          rw [List.getElem_append_left hlt]
          simp only [p, List.getElem_drop]
          congr 1
          have hmod : i % offset = i := Nat.mod_eq_of_lt hioff
          simp [hp_len, hmod]; omega
        · have hge : hist.length ≤ hist.length - offset + 32 + (i - 32) := by omega
          rw [List.getElem_append_right hge]
          simp only [blk1, List.getElem_take, List.getElem_drop, p]
          congr 1
          have hmod : i % offset = i - offset := by
            have := Nat.mod_eq_sub_mod (by omega : offset ≤ i)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          simp [hp_len, hmod]; omega
  rw [h64, applyMatch_take hoff_le hml64]

/-! ## Specification and proof of `LZ4_copyMatchFast` -/

/-- Exact number of bytes written by `LZ4_copyMatchFast(op, match, op + ml, offset)`. -/
def copyMatchFastWritten (op ml offset : Nat) : Nat :=
  if offset < 16 then
    if offset = 0 then baseWrittenLen op (op + ml)
    else memcpyUsingOffsetLen offset op (op + ml)
  else if 64 ≤ offset then
    wildCopyLen 64 op (op + ml)
  else
    wildCopyLen 32 op (op + ml)

theorem copyMatchFastWritten_bounds (op ml offset : Nat) :
    ml ≤ copyMatchFastWritten op ml offset ∧ copyMatchFastWritten op ml offset ≤ ml + 64 := by
  unfold copyMatchFastWritten
  by_cases h16 : offset < 16
  · simp only [h16, ↓reduceIte]
    by_cases h0 : offset = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨h1, h2⟩ := baseWrittenLen_bounds op ml; omega
    · simp only [h0, ↓reduceIte]
      have hcov := memcpyUsingOffsetLen_covers offset op (op + ml)
      have hle := memcpyUsingOffsetLen_le_base offset op (op + ml)
      obtain ⟨_, h2⟩ := baseWrittenLen_bounds op ml; omega
  · simp only [h16, ↓reduceIte]
    by_cases h64 : 64 ≤ offset
    · simp only [h64, ↓reduceIte]
      obtain ⟨h1, h2⟩ := wildCopyLen_bounds 64 (by decide) op ml; omega
    · simp only [h64, ↓reduceIte]
      obtain ⟨h1, h2⟩ := wildCopyLen_bounds 32 (by decide) op ml; omega

/-- Arguments for `LZ4_copyMatchFast(op, match, cpy, offset)`. -/
structure CopyMatchFastArgs where
  b : Block
  op : Nat
  ml : Nat
  offset : Nat
  pref : List UInt8

private theorem copyMatchOut_length' {pref : List UInt8} (hp : 0 < pref.length) (n : Nat) :
    (copyMatchOut pref n).length = n := by
  have h : copyMatchOut pref n = applyMatch pref pref.length n := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  rw [h]; exact applyMatch_length (by omega)

private theorem copyMatchOut_take' {pref : List UInt8} (hp : 0 < pref.length) {m n : Nat} (hmn : m ≤ n) :
    (copyMatchOut pref n).take m = copyMatchOut pref m := by
  have h1 : copyMatchOut pref n = applyMatch pref pref.length n := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  have h2 : copyMatchOut pref m = applyMatch pref pref.length m := by
    unfold applyMatch; simp [Nat.ne_of_gt hp]
  rw [h1, h2]; exact applyMatch_take (by omega) hmn

/-- Specification of `LZ4_copyMatchFast(op, op - offset, op + ml, offset)`.
    Handles all `0 ≤ offset < 2^16` (including malicious `offset = 0`) and `ml ≥ 1`
    with at least 64 bytes of writable slack past `op + ml`. -/
def copyMatchFastSpec : WP.Spec where
  X := CopyMatchFastArgs
  Pre := fun m args a =>
    args = [
      .Vptr a.b (Ptrofs.repr a.op),
      .Vptr a.b (Ptrofs.repr ((a.op - a.offset : Nat) : Int)),
      .Vptr a.b (Ptrofs.repr ((a.op + a.ml : Nat) : Int)),
      .Vlong (Wrd.repr 64 a.offset)
    ] ∧
    Lz4Consts m ∧
    a.b ≠ inc32table_blk ∧ a.b ≠ dec64table_blk ∧ a.b ≠ rvl_error_blk ∧
    a.offset ≤ a.op ∧ a.offset < 2 ^ 16 ∧ 1 ≤ a.ml ∧
    a.pref.length = a.offset ∧
    (0 < a.offset → BytesIn m a.b ((a.op - a.offset : Nat) : Int) a.pref) ∧
    Mem.rangePerm m a.b a.op (a.op + a.ml + 64) .Cur .Writable = true ∧
    Mem.weakValidPointer m a.b (a.op + a.ml + 64) = true ∧
    a.op + a.ml + 64 < 2 ^ 64
  Post := fun a _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' a.b a.op (if a.offset = 0 then List.replicate a.ml 0 else copyMatchOut a.pref a.ml) ∧
    Modif (rng a.b a.op (a.op + copyMatchFastWritten a.op a.ml a.offset)) m m'

theorem LZ4_copyMatchFast_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_copyMatchFast copyMatchFastSpec := by
  rintro m₀ args a ⟨rfl, hConsts, hbInc, hbDec, hbRvl, hoff_le, hoff_lt, hml1, hpref_len, hpref_in, hW, hwv, hbound⟩ hflat n
  step_entry LZ4_copyMatchFast
  obtain ⟨hml_le_w, hw_le_64⟩ := copyMatchFastWritten_bounds a.op a.ml a.offset
  have hConsts_m : Lz4Consts m := by
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts.blocks hL.wf₀
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega) (fun _ _ _ => ⟨by bomega, not_false⟩) (hConsts.inc32 i hi)
    · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega) (fun _ _ _ => ⟨by bomega, not_false⟩) (hConsts.dec64 i hi)
    · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega) (fun _ _ _ => ⟨by bomega, not_false⟩) hConsts.rvlErr
  have hb_lt : a.b < m₀.nextblock := (block_of_rangePerm hL.wf₀ hW (by omega)).2
  have hb_pos : 1 ≤ a.b := (block_of_rangePerm hL.wf₀ hW (by omega)).1
  have hW_m : Mem.rangePerm m a.b a.op (a.op + a.ml + 64) .Cur .Writable = true := by mem_fact
  -- Shared epilogue for all 4 branches of `LZ4_copyMatchFast`
  have hret : ∀ (m1 : Mem) (w : Nat),
      w = copyMatchFastWritten a.op a.ml a.offset →
      Modif (rng a.b a.op (a.op + w)) m m1 →
      BytesIn m1 a.b a.op (if a.offset = 0 then List.replicate a.ml 0 else copyMatchOut a.pref a.ml) →
      Mem.Wf m1 →
      Wp (ctx S hS) (fun t v m' =>
        t = E0 ∧ v = .Vundef ∧
        BytesIn m' a.b a.op (if a.offset = 0 then List.replicate a.ml 0 else copyMatchOut a.pref a.ml) ∧
        Modif (rng a.b a.op (a.op + copyMatchFastWritten a.op a.ml a.offset)) m₀ m') n E0
        (.ExprState fn_LZ4_copyMatchFast (.Eval .Vundef T12) (.Kdo .Kstop) e m1) := by
    intro m1 w hw_eq hmod1 hcop1 hwf1
    have hL1 : Loc ge fn_LZ4_copyMatchFast e m₀
        (rng a.b a.op (a.op + copyMatchFastWritten a.op a.ml a.offset)) m1 _ :=
      (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
        fun b o h => by
          rcases h with h | ⟨hEq, h1, h2⟩
          · exact absurd h not_false
          · rw [hw_eq] at h2; exact ⟨hEq, h1, h2⟩
    have hK1 := pk_link hK hmod1
    refine wp_det det_val_do (wp_skip_ret_loc' hL1 fun m' hu' hu'' => ?_)
    have hmod' := ret_modif hL1 hK1 hu' hu''
    have hlink' := ret_link hwf1 hu''
    exact ⟨rfl, rfl, hlink'.bytesIn hwf1 hcop1 (fun _ _ _ => Or.inl hb_lt), hmod'⟩
  -- `if (unlikely(offset < 16))`
  refine wp_det det_if ?_
  have hev_off := ev_loc_of_getElem? hL (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt16 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One (.Ebinop .Olt (.Evalof (.Evar 100100273112 T8) T8)
        (.Eval (.Vint (Wrd.repr 32 16)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (a.offset < 16))) :=
    ev_binop (ev_binop hev_off (.esr_val _ _) (sem_u64_lt_i32 ge.genvCenv (by omega) (by decide) m))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt16) ?_
  by_cases hoff16 : a.offset < 16
  · rw [show decide (a.offset < 16) = true by simp [hoff16]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
    obtain ⟨hb_ge, hb_le⟩ := baseWrittenLen_bounds a.op a.ml
    by_cases hoff0 : a.offset = 0
    · csp_call (LZ4_memcpy_using_offset_zero_ok S hS hC)
      refine ⟨⟨a.b, a.op, a.op + a.ml⟩, ?_, ?_⟩
      · spec_open
        exact ⟨by simp [hoff0], hConsts_m, hbInc, hbDec, hbRvl,
          rangePerm_sub hW_m (by omega) (by omega),
          weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
          by omega, by omega⟩
      · intro t1 v1 m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [memcpyUsingOffsetZeroSpec] at hpost1
        rcases hpost1 with ⟨rfl, rfl, hcop1, hmod1⟩
        have hcop_ml : BytesIn m1 a.b a.op (List.replicate a.ml 0) := by
          have htk := bytesIn_window hcop1 0 a.ml (by simp; omega)
          rw [List.drop_zero, List.take_replicate, Nat.min_eq_left hb_ge] at htk
          have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
          rwa [h0] at htk
        exact hret m1 _ (by simp [copyMatchFastWritten, hoff0]) hmod1
          (by simp only [hoff0, ↓reduceIte]; exact hcop_ml) hwf1
    · have hpref_0 := hpref_in (by omega)
      have hpref_m : BytesIn m a.b ((a.op - a.offset : Nat) : Int) a.pref := by mem_fact
      have hmu_le := memcpyUsingOffsetLen_le_base a.offset a.op (a.op + a.ml)
      have hmu_cov := memcpyUsingOffsetLen_covers a.offset a.op (a.op + a.ml)
      csp_call (LZ4_memcpy_using_offset_ok S hS hC)
      refine ⟨⟨a.b, a.op, a.op - a.offset, a.op + a.ml, a.offset, a.pref⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, hConsts_m, hbInc, hbDec, hbRvl, by omega, by omega, hpref_len, hpref_m,
          rangePerm_sub hW_m (by omega) (by omega),
          weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
          by omega, by omega⟩
      · intro t1 v1 m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [memcpyUsingOffsetSpec] at hpost1
        rcases hpost1 with ⟨rfl, rfl, hcop1, hmod1⟩
        have hcop_ml : BytesIn m1 a.b a.op (copyMatchOut a.pref a.ml) := by
          have htk := bytesIn_window hcop1 0 a.ml (by rw [copyMatchOut_length' (by omega)]; omega)
          rw [List.drop_zero, copyMatchOut_take' (by omega) (by omega)] at htk
          have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
          rwa [h0] at htk
        exact hret m1 _ (by simp [copyMatchFastWritten, hoff16, hoff0]) hmod1
          (by simp only [hoff0, ↓reduceIte]; exact hcop_ml) hwf1
  · rw [show decide (a.offset < 16) = false by simp [hoff16]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
    have hev_ge64 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
        (Val.ofBool (decide (64 ≤ a.offset))) :=
      ev_binop hev_off (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
    have hpref_0 := hpref_in (by omega)
    have hpref_m : BytesIn m a.b ((a.op - a.offset : Nat) : Int) a.pref := by mem_fact
    have hoff0 : a.offset ≠ 0 := by omega
    by_cases hoff64 : 64 ≤ a.offset
    · rw [show decide (64 ≤ a.offset) = true by simp [hoff64]]
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
      obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 64 (by decide) a.op a.ml
      csp_call (LZ4_wildCopy64_overlap_ok S hS hC)
      refine ⟨⟨a.b, a.op, a.op - a.offset, a.op + a.ml, a.pref⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, by omega, by omega, hpref_m,
          rangePerm_sub hW_m (by omega) (by omega),
          weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
          by omega, by omega⟩
      · intro t1 v1 m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [wildCopyOverlapSpec] at hpost1
        rcases hpost1 with ⟨rfl, rfl, hcop1, hmod1⟩
        have hcop_ml : BytesIn m1 a.b a.op (copyMatchOut a.pref a.ml) := by
          have htk := bytesIn_window hcop1 0 a.ml (by rw [copyMatchOut_length' (by omega)]; omega)
          rw [List.drop_zero, copyMatchOut_take' (by omega) hwc_ge] at htk
          have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
          rwa [h0] at htk
        exact hret m1 _ (by simp [copyMatchFastWritten, hoff16, hoff64]) hmod1
          (by simp only [hoff0, ↓reduceIte]; exact hcop_ml) hwf1
    · rw [show decide (64 ≤ a.offset) = false by simp [hoff64]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_do ?_)
      obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 32 (by decide) a.op a.ml
      csp_call (LZ4_wildCopy32_overlap_ok S hS hC)
      refine ⟨⟨a.b, a.op, a.op - a.offset, a.op + a.ml, a.pref⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, by omega, by omega, hpref_m,
          rangePerm_sub hW_m (by omega) (by omega),
          weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
          by omega, by omega⟩
      · intro t1 v1 m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [wildCopyOverlapSpec] at hpost1
        rcases hpost1 with ⟨rfl, rfl, hcop1, hmod1⟩
        have hcop_ml : BytesIn m1 a.b a.op (copyMatchOut a.pref a.ml) := by
          have htk := bytesIn_window hcop1 0 a.ml (by rw [copyMatchOut_length' (by omega)]; omega)
          rw [List.drop_zero, copyMatchOut_take' (by omega) hwc_ge] at htk
          have h0 : (a.op : Int) + ((0 : Nat) : Int) = (a.op : Int) := by omega
          rwa [h0] at htk
        exact hret m1 _ (by simp [copyMatchFastWritten, hoff16, hoff64]) hmod1
          (by simp only [hoff0, ↓reduceIte]; exact hcop_ml) hwf1

theorem LZ4_copyMatchFast_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_copyMatchFast (copyMatchFastSpec.full ge fdC_LZ4_copyMatchFast) :=
  (LZ4_copyMatchFast_body S hS hC).ok

/-! ## Standalone specification & frame helpers for `LZ4_decompress_fastloop_generic` (`withPrefix64k`) -/

/-- Arguments for `LZ4_decompress_fastloop_generic` in `withPrefix64k` (`dict = 1`, `incompleteInput = 0`). -/
structure FastLoop64kArgs where
  x : Decompress64kArgs
  bIpPtr : Block
  bOpPtr : Block
  bSeqIpPtr : Block
  bSeqOpPtr : Block
  bMatchPtr : Block
  bOffsetPtr : Block
  bMlPtr : Block

/-- Output footprint modified by `LZ4_decompress_fastloop_generic` (`withPrefix64k`, `complete_input`):
    the 5 output pointer cells (`ipPtr`, `opPtr`, `matchPtr`, `offsetPtr`, `mlPtr`) plus `outFootprint a.x`. -/
def fastLoop64kModif (a : FastLoop64kArgs) : Mem.LocPred :=
  fun b o =>
    rng a.bIpPtr 0 8 b o ∨
    rng a.bOpPtr 0 8 b o ∨
    rng a.bMatchPtr 0 8 b o ∨
    rng a.bOffsetPtr 0 8 b o ∨
    rng a.bMlPtr 0 8 b o ∨
    outFootprint a.x b o

/-- All validity / disjointness preconditions for `LZ4_decompress_fastloop_generic` (`withPrefix64k`). -/
def FastLoop64kValid (m : Mem) (a : FastLoop64kArgs) : Prop :=
  Decompress64kValid m a.x ∧
  0 < a.x.srcSize ∧ 0 < a.x.outputSize ∧
  23 ≤ a.x.srcBytes.length ∧ 64 ≤ outCap a.x ∧
  a.bIpPtr ≠ a.bOpPtr ∧ a.bIpPtr ≠ a.bMatchPtr ∧ a.bIpPtr ≠ a.bOffsetPtr ∧ a.bIpPtr ≠ a.bMlPtr ∧
  a.bOpPtr ≠ a.bMatchPtr ∧ a.bOpPtr ≠ a.bOffsetPtr ∧ a.bOpPtr ≠ a.bMlPtr ∧
  a.bMatchPtr ≠ a.bOffsetPtr ∧ a.bMatchPtr ≠ a.bMlPtr ∧
  a.bOffsetPtr ≠ a.bMlPtr ∧
  (∀ b ∈ [a.bIpPtr, a.bOpPtr, a.bMatchPtr, a.bOffsetPtr, a.bMlPtr],
    b ≠ a.x.bSrc ∧ b ≠ a.x.bDst ∧ b ≠ inc32table_blk ∧ b ≠ dec64table_blk ∧ b ≠ rvl_error_blk) ∧
  Mem.load .Mptr m a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff)) ∧
  Mem.load .Mptr m a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff)) ∧
  Mem.load .Mptr m a.bSeqIpPtr 0 = some (.Vlong (Wrd.repr 64 0)) ∧
  Mem.load .Mptr m a.bSeqOpPtr 0 = some (.Vlong (Wrd.repr 64 0)) ∧
  Mem.validAccess m .Mptr a.bIpPtr 0 .Writable = true ∧
  Mem.validAccess m .Mptr a.bOpPtr 0 .Writable = true ∧
  Mem.validAccess m .Mptr a.bMatchPtr 0 .Writable = true ∧
  Mem.validAccess m .Mint64 a.bOffsetPtr 0 .Writable = true ∧
  Mem.validAccess m .Mint64 a.bMlPtr 0 .Writable = true

/-- Postcondition of `LZ4_decompress_fastloop_generic` (`withPrefix64k`, `complete_input`):
    returns `-1` (`outputError`), `0` (`ok` → `safe_decode`), or `2` (`safeMatch` → `safe_match_copy`). -/
def FastLoop64kPost (a : FastLoop64kArgs) (m₀ m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  Modif (fastLoop64kModif a) m₀ m' ∧
  (v = .Vint (Wrd.repr 32 (-1)) ∨
   (v = .Vint (Wrd.repr 32 0) ∧
    ∃ ipRel out,
      ipRel < a.x.srcBytes.length ∧
      out.length ≤ outCap a.x ∧
      Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipRel out ∧
      BytesIn m' a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ out) ∧
      Mem.load .Mptr m' a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) ∧
      Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + out.length)))) ∨
   (v = .Vint (Wrd.repr 32 2) ∧
    ∃ ipBefore ipAfter mid lits offset ml,
      ipAfter < a.x.srcBytes.length ∧
      (mid ++ lits).length ≤ outCap a.x ∧
      4 ≤ ml ∧ ml + 12 < 2 ^ 64 ∧ offset < 65536 ∧
      Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipBefore mid ∧
      Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipAfter
        (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset ml) ∧
      BytesIn m' a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) ∧
      Mem.load .Mptr m' a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfter))) ∧
      Mem.load .Mptr m' a.bOpPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + (mid ++ lits).length))) ∧
      Mem.load .Mptr m' a.bMatchPtr 0 = some (.Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + (mid ++ lits).length - offset : Nat) : Int))) ∧
      Mem.load .Mint64 m' a.bOffsetPtr 0 = some (.Vlong (Wrd.repr 64 offset)) ∧
      Mem.load .Mint64 m' a.bMlPtr 0 = some (.Vlong (Wrd.repr 64 ml))))

/-- Specification of `LZ4_decompress_fastloop_generic` (`withPrefix64k`, `complete_input`). -/
def fastLoop64kSpec : WP.Spec where
  X := FastLoop64kArgs
  Pre := fun m args a =>
    args = [
      .Vptr a.bIpPtr Ptrofs.zero,
      .Vptr a.bOpPtr Ptrofs.zero,
      .Vptr a.bSeqIpPtr Ptrofs.zero,
      .Vptr a.bSeqOpPtr Ptrofs.zero,
      .Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length : Nat) : Int)),
      .Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + outCap a.x : Nat) : Int)),
      .Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int)),
      .Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + outCap a.x - 64 : Nat) : Int)),
      .Vint (Wrd.repr 32 1),
      .Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff - 65535 : Nat) : Int)),
      .Vlong (Wrd.repr 64 0),
      .Vlong (Wrd.repr 64 0),
      .Vint (Wrd.repr 32 0),
      .Vint (Wrd.repr 32 0),
      .Vptr a.bMatchPtr Ptrofs.zero,
      .Vptr a.bOffsetPtr Ptrofs.zero,
      .Vptr a.bMlPtr Ptrofs.zero
    ] ∧
    FastLoop64kValid m a
  Post := fun a _ m t v m' => FastLoop64kPost a m m' t v

/-- Compact 35-slot local frame builder for `fn_LZ4_decompress_fastloop_generic` (`withPrefix64k`). -/
def frameFast64k (a : FastLoop64kArgs)
    (ip op : Option Nat)
    (matchOff offset ml : Option Nat) : List (Option Val) :=
  [ some (.Vptr a.bIpPtr Ptrofs.zero)                                                 -- [0]  ipPtr
  , some (.Vptr a.bOpPtr Ptrofs.zero)                                                 -- [1]  opPtr
  , some (.Vptr a.bSeqIpPtr Ptrofs.zero)                                              -- [2]  seqIpPtr
  , some (.Vptr a.bSeqOpPtr Ptrofs.zero)                                              -- [3]  seqOpPtr
  , some (.Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length : Nat) : Int)))            -- [4]  iend
  , some (.Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + outCap a.x : Nat) : Int)))                     -- [5]  oend
  , some (.Vptr a.x.bSrc (Ptrofs.repr ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int)))       -- [6]  fastIend
  , some (.Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + outCap a.x - 64 : Nat) : Int)))                -- [7]  fastOend
  , some (.Vint (Wrd.repr 32 1))                                                      -- [8]  dict (withPrefix64k)
  , some (.Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff - 65535 : Nat) : Int)))            -- [9]  lowPrefix
  , some (.Vlong (Wrd.repr 64 0))                                                     -- [10] dictEnd (NULL)
  , some (.Vlong (Wrd.repr 64 0))                                                     -- [11] dictSize
  , some (.Vint (Wrd.repr 32 0))                                                      -- [12] checkOffset
  , some (.Vint (Wrd.repr 32 0))                                                      -- [13] incompleteInput
  , some (.Vptr a.bMatchPtr Ptrofs.zero)                                              -- [14] matchPtr
  , some (.Vptr a.bOffsetPtr Ptrofs.zero)                                             -- [15] offsetPtr
  , some (.Vptr a.bMlPtr Ptrofs.zero)                                                 -- [16] mlPtr
  , ip.map fun v => .Vptr a.x.bSrc (Ptrofs.repr v)                                    -- [17] ip
  , op.map fun v => .Vptr a.x.bDst (Ptrofs.repr v)                                    -- [18] op
  , none                                                                              -- [19] seqIp
  , none                                                                              -- [20] seqOp
  , none                                                                              -- [21] dictFloor
  , none                                                                              -- [22] token
  , none                                                                              -- [23] ll
  , offset.map fun v => .Vlong (Wrd.repr 64 v)                                        -- [24] offset
  , ml.map fun v => .Vlong (Wrd.repr 64 v)                                            -- [25] ml
  , matchOff.map fun v => .Vptr a.x.bDst (Ptrofs.repr v)                              -- [26] match
  , none, none, none, none, none, none, none, none                                    -- [27..34]
  ]

theorem frameFast64k_length (a : FastLoop64kArgs) (ip op mo off ml : Option Nat) :
    (frameFast64k a ip op mo off ml).length = 35 := rfl

/-- Common memory/history invariant inside `fn_LZ4_decompress_fastloop_generic`. -/
def FastSeqMemInv (a : FastLoop64kArgs) (m₀ m : Mem) (ipRel : Nat) (out : List UInt8) : Prop :=
  ipRel ≤ a.x.srcBytes.length ∧
  out.length ≤ outCap a.x ∧
  Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipRel out ∧
  BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ out) ∧
  BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes ∧
  Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true ∧
  Lz4Consts m ∧
  PermsGe (fun _ _ => True) m₀ m ∧
  Mem.Wf m ∧
  m₀.nextblock + 35 ≤ m.nextblock

/-- Loop invariant at the start of each `do ... while` iteration of `fn_LZ4_decompress_fastloop_generic`. -/
def FastLoop64kInv (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ ipRel out,
      FastSeqMemInv a m₀ m ipRel out ∧
      ipRel + 23 < a.x.srcBytes.length ∧
      out.length + 64 < outCap a.x ∧
      Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
        (frameFast64k a (some (a.x.srcOff + ipRel)) (some (a.x.dstOff + out.length)) none none none)

/-- Loop invariant at the end of a `do ... while` iteration (before testing `while`). -/
def FastLoop64kEndInv (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ ipRel out,
      FastSeqMemInv a m₀ m ipRel out ∧
      ipRel < a.x.srcBytes.length ∧
      Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
        (frameFast64k a (some (a.x.srcOff + ipRel)) (some (a.x.dstOff + out.length)) none none none)

/-- Exit invariant after `sFastDoWhile` (normal exit or `break`), before writing `*ipPtr`/`*opPtr` and returning `0`. -/
def FastLoop64kExitInv (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  FastLoop64kEndInv a e m₀

private theorem ip_cell_of_loc_fast {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {ipOff : Nat}
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ W m vs)
    (hip : vs[17]? = some (some (.Vptr bSrc (Ptrofs.repr ipOff)))) :
    Mem.load .Mptr m (m₀.nextblock + 17) 0 = some (.Vptr bSrc (Ptrofs.repr ipOff)) ∧
    Mem.validAccess m .Mptr (m₀.nextblock + 17) 0 .Writable = true := by
  obtain ⟨hbk, hslot⟩ := hL.frame.blk 17 (by decide)
  obtain ⟨ch, hcm, hld⟩ := hslot _ hip
  have hch : ch = .Mptr := by
    dsimp only [declChunk, decls, fn_LZ4_decompress_fastloop_generic, T3, accessMode] at hcm
    cases hcm; rfl
  subst hch
  refine ⟨hld, Bool.and_eq_true_iff.2 ⟨?_, by decide⟩⟩
  refine (rangePerm_iff m (m₀.nextblock + 17) .Cur .Writable 0 8).2 fun o h1 h2 => ?_
  exact perm_of_freeable (hbk.perm o h1 (by change o < sizeof ge.genvCenv T3; exact h2))

private theorem loc_of_rvl_ip_fast {e : CEnv} {m₀ m m' : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {newIp : Nat}
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ W m vs)
    (hmod : Modif (rng (m₀.nextblock + 17) 0 8) m m')
    (hload : Mem.load .Mptr m' (m₀.nextblock + 17) 0 = some (.Vptr bSrc (Ptrofs.repr newIp))) :
    Loc ge fn_LZ4_decompress_fastloop_generic e m₀ W m'
      (vs.set 17 (some (.Vptr bSrc (Ptrofs.repr newIp)))) :=
  loc_cell hL (j := 17) (by decide) (by rfl) hmod.unch
    (fun b _ hb ⟨hEq, _, _⟩ => hb hEq)
    (fun o k p hp => hmod.perm (m₀.nextblock + 17) o k p trivial hp)
    hload

private theorem step_read_token_fast {c : Ctx} {Q : Trace → Val → Mem → Prop} {e : CEnv} {k : Cont} {n : Nat}
    {m₀ m : Mem} {W : Mem.LocPred} {vs : List (Option Val)}
    {bSrc : Block} {srcOff ipRel : Nat} {srcBytes : List UInt8}
    {tokVar : Ident}
    (hcge : c.ge = ge)
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ W m vs)
    (hwf : Mem.Wf m)
    (hbSrc_lt : bSrc < m₀.nextblock)
    (hSrc : BytesIn m bSrc srcOff srcBytes)
    (hip_lt : ipRel < srcBytes.length)
    (hsrc_bound : srcOff + srcBytes.length < 2 ^ 64)
    (hip_slot : vs[17]? = some (some (.Vptr bSrc (Ptrofs.repr (srcOff + ipRel)))))
    (htok_j : idx fn_LZ4_decompress_fastloop_generic tokVar < (decls fn_LZ4_decompress_fastloop_generic).length)
    (htok_x : (decls fn_LZ4_decompress_fastloop_generic)[idx fn_LZ4_decompress_fastloop_generic tokVar].1 = tokVar)
    (htok_ty : (decls fn_LZ4_decompress_fastloop_generic)[idx fn_LZ4_decompress_fastloop_generic tokVar].2 = T0)
    (hcont : ∀ m1 m2,
      Mem.store .Mptr m (m₀.nextblock + 17) 0 (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))) = some m1 →
      Mem.store .Mint32 m1 (m₀.nextblock + idx fn_LZ4_decompress_fastloop_generic tokVar) 0
        (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)) = some m2 →
      Loc ge fn_LZ4_decompress_fastloop_generic e m₀ W m2
        ((vs.set 17 (some (.Vptr bSrc (Ptrofs.repr (srcOff + (ipRel + 1)))))).set
          (idx fn_LZ4_decompress_fastloop_generic tokVar)
          (some (.Vint (Wrd.repr 32 (srcBytes[ipRel]'hip_lt).toNat)))) →
      Wp c Q n E0 (.State fn_LZ4_decompress_fastloop_generic .Sskip k e m2)) :
    Wp c Q n E0
      (.State fn_LZ4_decompress_fastloop_generic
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
  have hip_idx : vs[idx fn_LZ4_decompress_fastloop_generic 5714]? =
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

private theorem fast_ret_outputError {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoop64kArgs} {e : CEnv} {m₀ m : Mem} {k : Cont} {n : Nat}
    {vs : List (Option Val)}
    (hk : callCont k = .Kstop)
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m vs)
    (hinc : vs[13]? = some (some (.Vint (Wrd.repr 32 0))))
    (hK : PermsGe (fun _ _ => True) m₀ m) :
    Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_generic
        (.Ssequence
          (.Sifthenelse (.Evalof (.Evar 1808068370485178052319954386 T17) T17)
            (.Ssequence
              (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 402270289240988 T37) T37) T3) (.Evalof (.Evar 1504813980 T3) T3) T3))
              (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 402270290813852 T37) T37) T3) (.Evalof (.Evar 1506386844 T3) T3) T3)))
            .Sskip)
          (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 4294967295)) T17))))
        k e m) := by
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl hinc
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
  apply wp_ret_loc' hL hk rfl
  intro m' hu' hu''
  have hmod : Modif (fastLoop64kModif a) m₀ m' :=
    (ret_modif hL hK hu' hu'').mono (fun _ _ h h' => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))) (fun _ _ _ => trivial)
  exact ⟨rfl, hmod, Or.inl rfl⟩

private theorem fast_ret_ok {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoop64kArgs} {e : CEnv} {m₀ m : Mem} {n : Nat}
    (hValid : FastLoop64kValid m₀ a)
    (hExit : FastLoop64kExitInv a e m₀ E0 m) :
    Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_generic
        (dropSeq 7 fn_LZ4_decompress_fastloop_generic.fnBody) .Kstop e m) := by
  rcases hExit with ⟨_, ipRel, out, ⟨_, hout_le, hsteps, hHist, _, _, _, hK, hwf, _⟩, hip_lt, hL⟩
  rcases hValid with ⟨hValid0, _, _, _, _, hneIpOp, _, _, _, _, _, _, _, _, _, hdisjPtr,
    _, _, _, _, hvaIp0, hvaOp0, _, _, _⟩
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaIp0).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaOp0).2
  have hbDst_lt : a.x.bDst < m₀.nextblock := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hpre_len, hpre0, _⟩ := hValid0
    exact (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hneIpDst : a.bIpPtr ≠ a.x.bDst := (hdisjPtr a.bIpPtr (by simp)).2.1
  have hneOpDst : a.bOpPtr ≠ a.x.bDst := (hdisjPtr a.bOpPtr (by simp)).2.1
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr := ev_loc_of_getElem? hL (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m1, hst1, hmod1, hldIp1, hwf1⟩ :=
    store_ptr_cell (v := .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) hwf (validAccess_of_pk hK hvaIp0)
  have hK1 := pk_link hK hmod1
  have hL1 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m1 _ :=
    (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))); exact Or.inl h
  have hHist1 := hmod1.bytesIn hwf hHist (fun _ _ _ ⟨hEq, _, _⟩ => hneIpDst hEq.symm)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bIpPtr Ptrofs.zero hev_ipPtr) hev_ip rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst1)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m2, hst2, hmod2, hldOp2, hwf2⟩ :=
    store_ptr_cell (v := .Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + out.length))) hwf1 (validAccess_of_pk hK1 hvaOp0)
  have hK2 := pk_link hK1 hmod2
  have hL2 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m2 _ :=
    (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact h; exact Or.inr (Or.inl h)
  have hHist2 := hmod2.bytesIn hwf1 hHist1 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
  have hldIp2 : Mem.load .Mptr m2 a.bIpPtr 0 = some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) := by
    have h := hmod2.load hwf1 hldIp1 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOp hEq)
    simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using h
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr1) hev_op1 rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst2)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_inc2 := ev_loc_of_getElem? hL2 (x := 1808068370485178052319954386) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc2) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
  apply wp_ret_loc' hL2 rfl rfl
  intro m' hu' hu''
  have hmod' := ret_modif hL2 hK2 hu' hu''
  have hlink' := ret_link hwf2 hu''
  refine ⟨rfl, hmod', Or.inr (Or.inl ⟨rfl, ipRel, out, hip_lt, hout_le, hsteps,
    hlink'.bytesIn hwf2 hHist2 (fun _ _ _ => Or.inl hbDst_lt),
    hlink'.load hwf2 hldIp2 (fun _ _ _ => Or.inl hbIp_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using
      hlink'.load hwf2 hldOp2 (fun _ _ _ => Or.inl hbOp_lt)⟩)⟩

private theorem fast_ret_safeMatch {S : ExtSpec} {hS : LocalStore.ExtHides S}
    {a : FastLoop64kArgs} {e : CEnv} {m₀ m : Mem} {k : Cont} {n : Nat}
    {ipBefore ipAfter : Nat} {mid lits : List UInt8} {offset ml : Nat}
    (hk : callCont k = .Kstop)
    (hValid : FastLoop64kValid m₀ a)
    (hip_lt : ipAfter < a.x.srcBytes.length)
    (hcur_le : (mid ++ lits).length ≤ outCap a.x)
    (hml4 : 4 ≤ ml) (hml_bound : ml + 12 < 2 ^ 64) (hoff_lt : offset < 65536)
    (hSteps : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipBefore mid)
    (hStep : Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipAfter
      (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset ml))
    (hHist : BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits))
    (hK : PermsGe (fun _ _ => True) m₀ m) (hwf : Mem.Wf m)
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
      (frameFast64k a (some (a.x.srcOff + ipAfter)) (some (a.x.dstOff + (mid ++ lits).length))
        (some (a.x.dstOff + (mid ++ lits).length - offset)) (some offset) (some ml))) :
    Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_generic
        (.Ssequence
          (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539346 T37) T37) T3) (.Evalof (.Evar 5714 T3) T3) T3))
          (.Ssequence
            (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3) (.Evalof (.Evar 5720 T3) T3) T3))
            (.Ssequence
              (.Sifthenelse (.Evalof (.Evar 1808068370485178052319954386 T17) T17)
                (.Ssequence
                  (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 402270289240988 T37) T37) T3) (.Evalof (.Evar 1504813980 T3) T3) T3))
                  (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 402270290813852 T37) T37) T3) (.Evalof (.Evar 1506386844 T3) T3) T3)))
                .Sskip)
              (.Ssequence
                (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 402270146646678 T37) T37) T3) (.Evalof (.Evar 1362219670 T3) T3) T3))
                (.Ssequence
                  (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 25745302303601624 T40) T40) T8) (.Evalof (.Evar 100100273112 T8) T8) T8))
                  (.Ssequence
                    (.Sdo (.Eassign (.Ederef (.Evalof (.Evar 1534539094 T40) T40) T8) (.Evalof (.Evar 5462 T8) T8) T8))
                    (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 2)) T17)))))))))
        k e m) := by
  rcases hValid with ⟨hValid0, _, _, _, _,
    hneIpOp, hneIpM, hneIpOff, hneIpMl, hneOpM, hneOpOff, hneOpMl, hneMOff, hneMMl, hneOffMl,
    hdisjPtr, _, _, _, _, hvaIp0, hvaOp0, hvaM0, hvaOff0, hvaMl0⟩
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaIp0).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaOp0).2
  have hbM_lt : a.bMatchPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaM0).2
  have hbOff_lt : a.bOffsetPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaOff0).2
  have hbMl_lt : a.bMlPtr < m₀.nextblock := (block_of_validAccess hL.wf₀ hvaMl0).2
  have hbDst_lt : a.x.bDst < m₀.nextblock := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hpre_len, hpre0, _⟩ := hValid0
    exact (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hneIpDst : a.bIpPtr ≠ a.x.bDst := (hdisjPtr a.bIpPtr (by simp)).2.1
  have hneOpDst : a.bOpPtr ≠ a.x.bDst := (hdisjPtr a.bOpPtr (by simp)).2.1
  have hneMDst : a.bMatchPtr ≠ a.x.bDst := (hdisjPtr a.bMatchPtr (by simp)).2.1
  have hneOffDst : a.bOffsetPtr ≠ a.x.bDst := (hdisjPtr a.bOffsetPtr (by simp)).2.1
  have hneMlDst : a.bMlPtr ≠ a.x.bDst := (hdisjPtr a.bMlPtr (by simp)).2.1
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr := ev_loc_of_getElem? hL (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m1, hst1, hmod1, hldIp1, hwf1⟩ :=
    store_ptr_cell (v := .Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfter))) hwf (validAccess_of_pk hK hvaIp0)
  have hK1 := pk_link hK hmod1
  have hL1 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m1 _ :=
    (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))); exact Or.inl h
  have hHist1 := hmod1.bytesIn hwf hHist (fun _ _ _ ⟨hEq, _, _⟩ => hneIpDst hEq.symm)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bIpPtr Ptrofs.zero hev_ipPtr) hev_ip rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst1)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m2, hst2, hmod2, hldOp2, hwf2⟩ :=
    store_ptr_cell (v := .Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + (mid ++ lits).length))) hwf1 (validAccess_of_pk hK1 hvaOp0)
  have hK2 := pk_link hK1 hmod2
  have hL2 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m2 _ :=
    (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact h; exact Or.inr (Or.inl h)
  have hHist2 := hmod2.bytesIn hwf1 hHist1 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpDst hEq.symm)
  have hldIp2 := hmod2.load hwf1 hldIp1 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOp hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr1) hev_op1 rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst2)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_inc2 := ev_loc_of_getElem? hL2 (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc2) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_mPtr2 := ev_loc_of_getElem? hL2 (x := 402270146646678) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_m2 := ev_loc_of_getElem? hL2 (x := 1362219670) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m3, hst3, hmod3, hldM3, hwf3⟩ :=
    store_ptr_cell (v := .Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + (mid ++ lits).length - offset : Nat) : Int))) hwf2 (validAccess_of_pk hK2 hvaM0)
  have hK3 := pk_link hK2 hmod3
  have hL3 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m3 _ :=
    (loc_modifies hL2 hmod3.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact h; exact Or.inr (Or.inr (Or.inl h))
  have hHist3 := hmod3.bytesIn hwf2 hHist2 (fun _ _ _ ⟨hEq, _, _⟩ => hneMDst hEq.symm)
  have hldIp3 := hmod3.load hwf2 hldIp2 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpM hEq)
  have hldOp3 := hmod3.load hwf2 hldOp2 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpM hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T3 a.bMatchPtr Ptrofs.zero hev_mPtr2) hev_m2 rfl
    (AssignLoc.assign_loc_value _ .Mptr _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst3)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_offPtr3 := ev_loc_of_getElem? hL3 (x := 25745302303601624) (ty := T40) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_off3 := ev_loc_of_getElem? hL3 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m4, hst4, hmod4, hldOff4, hwf4⟩ :=
    store_ptr_cell (ch := .Mint64) (v := .Vlong (Wrd.repr 64 offset)) hwf3 (validAccess_of_pk hK3 hvaOff0)
  have hK4 := pk_link hK3 hmod4
  have hL4 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m4 _ :=
    (loc_modifies hL3 hmod4.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hHist4 := hmod4.bytesIn hwf3 hHist3 (fun _ _ _ ⟨hEq, _, _⟩ => hneOffDst hEq.symm)
  have hldIp4 := hmod4.load hwf3 hldIp3 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpOff hEq)
  have hldOp4 := hmod4.load hwf3 hldOp3 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpOff hEq)
  have hldM4 := hmod4.load hwf3 hldM3 (fun _ _ _ ⟨hEq, _, _⟩ => hneMOff hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T8 a.bOffsetPtr Ptrofs.zero hev_offPtr3) hev_off3 rfl
    (AssignLoc.assign_loc_value _ .Mint64 _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst4)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_mlPtr4 := ev_loc_of_getElem? hL4 (x := 1534539094) (ty := T40) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ml4 := ev_loc_of_getElem? hL4 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  obtain ⟨m5, hst5, hmod5, hldMl5, hwf5⟩ :=
    store_ptr_cell (ch := .Mint64) (v := .Vlong (Wrd.repr 64 ml)) hwf4 (validAccess_of_pk hK4 hvaMl0)
  have hK5 := pk_link hK4 hmod5
  have hL5 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (fastLoop64kModif a) m5 _ :=
    (loc_modifies hL4 hmod5.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
      fun b o h => by rcases h with h | h; exact h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hHist5 := hmod5.bytesIn hwf4 hHist4 (fun _ _ _ ⟨hEq, _, _⟩ => hneMlDst hEq.symm)
  have hldIp5 := hmod5.load hwf4 hldIp4 (fun _ _ _ ⟨hEq, _, _⟩ => hneIpMl hEq)
  have hldOp5 := hmod5.load hwf4 hldOp4 (fun _ _ _ ⟨hEq, _, _⟩ => hneOpMl hEq)
  have hldM5 := hmod5.load hwf4 hldM4 (fun _ _ _ ⟨hEq, _, _⟩ => hneMMl hEq)
  have hldOff5 := hmod5.load hwf4 hldOff4 (fun _ _ _ ⟨hEq, _, _⟩ => hneOffMl hEq)
  refine wp_assign_at (C := id) rfl (.esl_deref _ T8 a.bMlPtr Ptrofs.zero hev_mlPtr4) hev_ml4 rfl
    (AssignLoc.assign_loc_value _ .Mint64 _ rfl rfl
      (by dsimp only [Mem.storev]; rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hst5)) rfl rfl ?_
  refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
  apply wp_ret_loc' hL5 hk rfl
  intro m' hu' hu''
  have hmod' := ret_modif hL5 hK5 hu' hu''
  have hlink' := ret_link hwf5 hu''
  refine ⟨rfl, hmod', Or.inr (Or.inr ⟨rfl, ipBefore, ipAfter, mid, lits, offset, ml,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hSteps, hStep,
    hlink'.bytesIn hwf5 hHist5 (fun _ _ _ => Or.inl hbDst_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using hlink'.load hwf5 hldIp5 (fun _ _ _ => Or.inl hbIp_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using hlink'.load hwf5 hldOp5 (fun _ _ _ => Or.inl hbOp_lt),
    by simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using hlink'.load hwf5 hldM5 (fun _ _ _ => Or.inl hbM_lt),
    by simpa [Val.loadResult] using hlink'.load hwf5 hldOff5 (fun _ _ _ => Or.inl hbOff_lt),
    by simpa [Val.loadResult] using hlink'.load hwf5 hldMl5 (fun _ _ _ => Or.inl hbMl_lt)⟩)⟩


/-! ## Steps 11..17 of `sFastLoopBody`: match copy far from `oend` (`op + ml < fastOend`) -/

/-! ## Steps 11..17 of `sFastLoopBody`: match copy far from `oend` (`op + ml < fastOend`) -/

set_option maxHeartbeats 600000 in
/-- Steps 11..17 of `sFastLoopBody` (`op + ml < oend - 64`), handling
    `LZ4_memcpy_using_offset` (`offset = 0` and `1 ≤ offset < 16`), `LZ4_wildCopy64` (`offset ≥ 64`),
    and `LZ4_wildCopy32` (`16 ≤ offset < 64`), ending in `FastLoopEndInv`. -/
theorem fastMatchCopy_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoop64kValid m₀ a) (hsrcPos : 0 < a.x.srcSize) (houtPos : 0 < a.x.outputSize)
    (hsrc23 : 23 ≤ a.x.srcBytes.length) (hout64 : 64 ≤ outCap a.x)
    {ipBefore ipAfter : Nat} {mid lits : List UInt8} {offset ml : Nat}
    (hip_lt : ipAfter < a.x.srcBytes.length)
    (hml4 : 4 ≤ ml)
    (hfast_end : (mid ++ lits).length + ml + 64 < outCap a.x)
    (hoff_lt : offset < 65536)
    (hSteps : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipBefore mid)
    (hStep : Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipAfter
      (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset ml))
    {k : Cont} {N : Nat}
    (hC_k : Conts (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_generic e k N
      (FastLoop64kEndInv a e m₀) (FastLoop64kExitInv a e m₀) (FastLoop64kEndInv a e m₀))
    {m : Mem}
    (hHist : BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits))
    (hSrc : BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes)
    (hW : Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true)
    (hConsts : Lz4Consts m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hwf : Mem.Wf m)
    (hnext : m₀.nextblock + 35 ≤ m.nextblock)
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
      (frameFast64k a (some (a.x.srcOff + ipAfter)) (some (a.x.dstOff + (mid ++ lits).length)) (some (a.x.dstOff + (mid ++ lits).length - offset)) (some offset) (some ml))) :
    WpA (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) N E0
      (.State fn_LZ4_decompress_fastloop_generic (dropSeq 11 sFastLoopBody) k e m) := by
  have hValid := hValidF.1
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hValid
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  let opCur := a.x.dstOff + curOut.length
  let iendCur := a.x.srcOff + a.x.srcBytes.length
  let oendCur := a.x.dstOff + outCap a.x
  let fastIend := iendCur - 23
  let fastOend := oendCur - 64
  let matchCur := opCur - offset
  have hfast_op : opCur + ml + 64 < oendCur := by dsimp [opCur, curOut, oendCur]; omega
  have hcur_le : curOut.length + ml + 64 < outCap a.x := hfast_end
  have hoend_lt : oendCur < 2 ^ 64 := hdstBound
  have hop_ge64 : 65535 ≤ opCur := by dsimp [opCur]; omega
  have hHist' : BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ curOut) := by
    simpa [curOut, List.append_assoc] using hHist
  have hhist_len : (a.x.prefix64k ++ curOut).length = 65535 + curOut.length := by simp [hpre_len]
  let newOut := curOut ++ applyMatch (a.x.prefix64k ++ curOut) offset ml
  have hnewOut_len : newOut.length = curOut.length + ml := by
    dsimp only [newOut]
    rw [List.length_append, applyMatch_length (by rw [hhist_len]; omega)]
  have hnewOp_eq : opCur + ml = a.x.dstOff + newOut.length := by rw [hnewOut_len]; omega
  have hsteps_new : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipAfter newOut := by
    refine .step hSteps ?_
    simpa [newOut, curOut, List.append_assoc] using hStep
  intro n hn
  -- Step 11: `(void)0` (`assert(op + ml < oend - 64)`)
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 12: `if ((dict == 2) ? ... : (checkOffset && ...)) goto _offset_error;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_dict := ev_loc_of_getElem? hL (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dict_ne2 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
      (.Vint (Wrd.repr 32 0)) :=
    ev_binop hev_dict (.esr_val _ _) rfl
  refine wp_condition_at (C := id) rfl hev_dict_ne2 (b := false) rfl ?_
  have hev_chk := ev_loc_of_getElem? hL (x := 107481849862433072204) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_seqand_at (C := fun r => .Eparen r T17 T17) rfl hev_chk (b := false) rfl ?_
  refine wp_paren_at (C := id) rfl (.esr_val _ _) rfl ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
  -- Step 13: `if ((dict == 2) && (match < lowPrefix)) { ... }` -> `dict == 1 ≠ 2`, false!
  refine wp_det det_seq (wp_det det_if ?_)
  refine wp_seqand_at (C := id) rfl hev_dict_ne2 (b := false) rfl ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
  -- Step 14: `cpy = op + ml;` (slot 31, `403020`)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_op0 := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ml0 := ev_loc_of_getElem? hL (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hadd_cpy : semBinaryOperation ge.genvCenv .Oadd
      (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ml)) T8 m =
      some (.Vptr a.x.bDst (Ptrofs.repr (opCur + ml))) := by
    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := ml) (by omega) m
    have heq : (opCur : Int) + (ml : Int) = ((opCur + ml : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL (x := 403020) (by decide) rfl rfl rfl rfl
    (ev_binop hev_op0 hev_ml0 hadd_cpy) rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 35 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ curOut) :=
    hlink1.bytesIn hwf hHist' fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 15: `(void)0` (`assert(op <= oend && oend - op >= 64)`)
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Shared epilogue after step 16 (match copy wrote `written` bytes covering `ml` bytes of `applyMatch`):
  -- executes step 17 `op = cpy;` and returns via `hC_k.normal` with `FastLoopEndInv`!
  have hafter_copy :
      ∀ (m2 : Mem) (written : Nat),
        ml ≤ written →
        opCur + written ≤ oendCur →
        Modif (rng a.x.bDst opCur (opCur + written)) m1 m2 →
        BytesIn m2 a.x.bDst opCur (applyMatch (a.x.prefix64k ++ curOut) offset ml) →
        Mem.Wf m2 →
        Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
          (.State fn_LZ4_decompress_fastloop_generic .Sskip
            (.Kseq (dropSeq 17 sFastLoopBody) k) e m2) := by
    intro m2 written hml_le_w hw_le_oend hmod2 hmatch_in2 hwf2
    have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
    have hnext2 : m₀.nextblock + 35 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
    have hL2 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m2 _ :=
      (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
        fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
    have hConsts2 : Lz4Consts m2 := consts_of_modif_dst hwf1 hConsts1 hmod2 hbInc hbDec hbRvl
    have hSrc2 : BytesIn m2 a.x.bSrc a.x.srcOff a.x.srcBytes :=
      hmod2.bytesIn hwf1 hSrc1 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
        rcases hdisj hsrcPos houtPos with hne | hle | hge
        · exact hne hb
        · omega
        · omega
    have hHistPrev2 : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ curOut) :=
      hmod2.bytesIn hwf1 hHist1 fun i h1 h2 ⟨_, hlo, _⟩ => by
        simp only [List.length_append, hpre_len] at h2; omega
    have hHist2 : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) :=
      bytesIn_prefix_extend h64 hpre_len hHistPrev2 hmatch_in2
    have hW2 : Mem.rangePerm m2 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    refine wp_det det_skip_seq (wp_det det_do ?_)
    -- Step 17: `op = cpy;`
    have hev_cpy2 := ev_loc_of_getElem? hL2 (x := 403020) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL2 (x := 5720) (by decide) rfl rfl rfl rfl
      hev_cpy2 rfl rfl fun m3 hL3 hst3 => ?_
    have hlink3 := local_store_link hst3
    have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
    have hnext3 : m₀.nextblock + 35 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
    have hConsts3 : Lz4Consts m3 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
    have hSrc3 : BytesIn m3 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
    have hHist3 : BytesIn m3 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) :=
      hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
    have hW3 : Mem.rangePerm m3 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
    refine wp_det det_val_do ?_
    have hL_fast : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m3
        (frameFast64k a (some (a.x.srcOff + ipAfter)) (some (a.x.dstOff + newOut.length)) none none none) := by
      refine loc_weaken_vals hL3 rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => exact hv
      | 18 =>
        have hv' : v = .Vptr a.x.bDst (Ptrofs.repr (opCur + ml)) := by
          have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
        subst hv'; rfl
      | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
      | _ + 35 => cases hv
    exact hC_k.normal E0 m3 ⟨rfl, ipAfter, newOut,
      ⟨by omega, by omega, hsteps_new, hHist3, hSrc3, hW3, hConsts3, hK3, hwf3, hnext3⟩,
      hip_lt, hL_fast⟩ n hn
  -- Step 16: `LZ4_copyMatchFast(op, match, cpy, offset);`
  refine wp_det det_seq (wp_det det_do ?_)
  let prefSlice := (a.x.prefix64k ++ curOut).drop ((a.x.prefix64k ++ curOut).length - offset)
  have hpref_len : prefSlice.length = offset := by
    simp only [prefSlice, List.length_drop, hhist_len]; omega
  have hpref_in : 0 < offset → BytesIn m1 a.x.bDst matchCur prefSlice := fun hoff_pos => by
    have hw := bytesIn_window hHist1 (65535 + curOut.length - offset) offset (by
      rw [hhist_len]; omega)
    have htake : ((a.x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
        prefSlice := by
      simp only [prefSlice, hhist_len]
      exact List.take_of_length_le (by simp [hhist_len]; omega)
    rw [htake] at hw
    have hoff_m : ((a.x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
        (matchCur : Int) := by omega
    rwa [hoff_m] at hw
  obtain ⟨hcmf_ge, hcmf_le⟩ := copyMatchFastWritten_bounds opCur ml offset
  csp_call (LZ4_copyMatchFast_ok S hS hC)
  refine ⟨⟨a.x.bDst, opCur, ml, offset, prefSlice⟩, ?_, ?_⟩
  · spec_open
    exact ⟨rfl, hConsts1, hbInc, hbDec, hbRvl, by omega, by omega, by omega, hpref_len, hpref_in,
      rangePerm_sub hW1 (by omega) (by omega),
      weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
      by omega⟩
  · intro t2 v2 m2 hpost2 _
    apply wp_mem_wf; intro hwf2
    dsimp only [copyMatchFastSpec] at hpost2
    rcases hpost2 with ⟨rfl, -, hcop2, hmod2⟩
    refine wp_det det_val_do ?_
    have hmatch2 : BytesIn m2 a.x.bDst opCur (applyMatch (a.x.prefix64k ++ curOut) offset ml) := by
      by_cases hoff0 : offset = 0
      · simp only [hoff0, ↓reduceIte] at hcop2
        unfold applyMatch; simp [hoff0]; exact hcop2
      · simp only [hoff0, ↓reduceIte] at hcop2
        unfold applyMatch; simp only [hoff0, ↓reduceIte]; exact hcop2
    exact hafter_copy m2 (copyMatchFastWritten opCur ml offset) hcmf_ge (by omega) hmod2 hmatch2 hwf2

/-! ## Steps 8..17 of `sFastLoopBody`: match length decoding, `LZ4_copy18` / `2×memcpy32` shortcuts, and `safe_match_copy` handoff -/

set_option maxHeartbeats 1200000 in
/-- Steps 8..17 of `sFastLoopBody` (`(void)0`, `ml = token & 15`, `if (likely(ml != 15)) ... else ...`,
    and delegation to `fastMatchCopy_triple`, `continue`, `goto safe_match_copy`, or `goto _output_error`). -/
theorem fastAfterOffset_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoop64kValid m₀ a) (hsrcPos : 0 < a.x.srcSize) (houtPos : 0 < a.x.outputSize)
    (hsrc23 : 23 ≤ a.x.srcBytes.length) (hout64 : 64 ≤ outCap a.x)
    {ipBefore ipAfterLL : Nat} {mid : List UInt8} {tok b0 b1 : UInt8} {ll : Nat}
    (hip_lt : ipBefore < a.x.srcBytes.length)
    (htok_eq : a.x.srcBytes[ipBefore]? = some tok)
    (hdecLL : DecodeLen a.x.srcBytes (tok.toNat / 16) (ipBefore + 1) ll ipAfterLL)
    (hipOff_margin : ipAfterLL + ll + 2 + 7 ≤ a.x.srcBytes.length)
    (hb0_eq : a.x.srcBytes[ipAfterLL + ll]? = some b0)
    (hb1_eq : a.x.srcBytes[ipAfterLL + ll + 1]? = some b1)
    (hcur_margin : (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length + 50 ≤ outCap a.x)
    (hSteps : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipBefore mid)
    {k : Cont} {N : Nat}
    (hk : callCont k = .Kstop)
    (hC_k : Conts (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_generic e k N
      (FastLoop64kEndInv a e m₀) (FastLoop64kExitInv a e m₀) (FastLoop64kEndInv a e m₀))
    {m : Mem}
    (hHist : BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int)
      (a.x.prefix64k ++ mid ++ (a.x.srcBytes.drop ipAfterLL).take ll))
    (hSrc : BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes)
    (hW : Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true)
    (hConsts : Lz4Consts m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hwf : Mem.Wf m)
    (hnext : m₀.nextblock + 35 ≤ m.nextblock)
    (hL : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
      ((frameFast64k a (some (a.x.srcOff + (ipAfterLL + ll + 2))) (some (a.x.dstOff + (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length)) (some (a.x.dstOff + (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length - readLE16Nat b0 b1)) (some (readLE16Nat b0 b1)) none).set
        22 (some (.Vint (Wrd.repr 32 tok.toNat))))) :
    WpA (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) N E0
      (.State fn_LZ4_decompress_fastloop_generic (dropSeq 8 sFastLoopBody) k e m) := by
  have hValid := hValidF.1
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hValid
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let lits := (a.x.srcBytes.drop ipAfterLL).take ll
  let curOut := mid ++ lits
  let ipAfterOff := ipAfterLL + ll + 2
  let offset := readLE16Nat b0 b1
  let ml0 := tok.toNat % 16
  have hoff_lt : offset < 65536 := by
    unfold offset readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
  have hml0_lt16 : ml0 < 16 := Nat.mod_lt _ (by decide)
  have hml0_lt32 : ml0 < 2 ^ 32 := Nat.lt_trans hml0_lt16 (by decide)
  let opCur := a.x.dstOff + curOut.length
  let iendCur := a.x.srcOff + a.x.srcBytes.length
  let oendCur := a.x.dstOff + outCap a.x
  let fastIend := iendCur - 23
  let fastOend := oendCur - 64
  let matchCur := opCur - offset
  have hcur50 : curOut.length + 50 ≤ outCap a.x := hcur_margin
  have hcur50' : (mid ++ lits).length + 50 ≤ outCap a.x := hcur_margin
  have hop50 : opCur + 50 ≤ oendCur := by dsimp [opCur, oendCur]; omega
  have hoend_lt : oendCur < 2 ^ 64 := hdstBound
  have hfo_add : fastOend + 64 = oendCur := by dsimp [fastOend, oendCur]; omega
  have hcur_op : opCur = a.x.dstOff + (mid ++ lits).length := rfl
  have hhist_len : (a.x.prefix64k ++ curOut).length = 65535 + curOut.length := by simp [hpre_len]
  intro n hn
  -- Step 8: `(void)0` (`assert(match <= op)`)
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 9: `ml = token & 15;` (slot 23)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_tok0 := ev_loc_of_getElem? hL (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mask15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  have hev_ml0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oand (.Evalof (.Evar 1463371293 T0) T0)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
      (.Vint (Wrd.repr 32 ml0)) :=
    ev_binop hev_tok0 hev_mask15 (sem_and15_u32 ge.genvCenv tok m)
  refine wp_set_loc_at' (C := id) rfl hL (x := 5462) (by decide) rfl rfl rfl rfl
    hev_ml0 (semCast_u32_to_u64 _ hml0_lt32 m) rfl fun m1 hL1_raw hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 35 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  have hL1 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m1
      (frameFast64k a (some (a.x.srcOff + ipAfterOff)) (some opCur) (some matchCur) (some offset) (some ml0)) := by
    refine loc_weaken_vals hL1_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 24 | 25 | 26 => exact hv
    | 19 | 20 | 21 | 22 | 23 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
    | _ + 35 => cases hv
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 10: `if (likely(ml != ML_MASK)) { ... } else { ... }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ml1 := ev_loc_of_getElem? hL1 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mask15_1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  have hev_ml_ne15 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .One (.Ebinop .One (.Evalof (.Evar 5462 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (ml0 ≠ 15))) :=
    ev_binop (ev_binop hev_ml1 hev_mask15_1
        (sem_u64_ne_u32 ge.genvCenv (a := ml0) (u := 15) (by omega) (by decide) m1))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m1)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ml_ne15) ?_
  cases hml_case : decide (ml0 ≠ 15) with
  | true =>
    -- Short match (`ml != ML_MASK`, so `4 ≤ ml ≤ 18`)
    have hml_lt15 : ml0 < 15 := by have : ml0 ≠ 15 := of_decide_eq_true hml_case; omega
    refine wp_det (det_val_if (b := true) rfl) ?_
    -- `ml += 4;` (slot 23)
    let mlFull := ml0 + 4
    have hml_le18 : mlFull ≤ 18 := by dsimp [mlFull]; omega
    refine wp_det det_seq (wp_det det_do ?_)
    have hml_add4 : semBinaryOperation ge.genvCenv .Oadd
        (.Vlong (Wrd.repr 64 ml0)) T8 (.Vint (Wrd.repr 32 4)) T17 m1 =
        some (.Vlong (Wrd.repr 64 mlFull)) :=
      semAdd_u64_i32 ge.genvCenv (a := ml0) (k := 4) (by omega) (by omega) m1
    refine wp_assignop_loc_at' (C := id) rfl hL1 (x := 5462) (by decide) rfl rfl rfl rfl rfl
      (.esr_val _ _) hml_add4 rfl fun m2 hL2_raw hst2 => ?_
    have hlink2 := local_store_link hst2
    have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
    have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
    have hnext2 : m₀.nextblock + 35 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
    have hConsts2 : Lz4Consts m2 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
    have hSrc2 : BytesIn m2 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
    have hHist2 : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
      hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
    have hW2 : Mem.rangePerm m2 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    have hL2 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m2
        (frameFast64k a (some (a.x.srcOff + ipAfterOff)) (some opCur) (some matchCur) (some offset) (some mlFull)) := by
      refine loc_weaken_vals hL2_raw rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 24 | 25 | 26 => exact hv
      | 19 | 20 | 21 | 22 | 23 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
      | _ + 35 => cases hv
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    have hdecML : DecodeLen a.x.srcBytes ml0 ipAfterOff (mlFull - 4) ipAfterOff := by
      unfold DecodeLen; simp [mlFull, hml_lt15]
    have hStep2 : Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipAfterOff
        (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset mlFull) :=
      ⟨tok, ll, ipAfterLL, b0, b1, mlFull, ipAfterOff,
        hip_lt, htok_eq, hdecLL, by omega, hb0_eq, hb1_eq, hdecML, by omega, by omega,
        by simp only [List.length_append, hpre_len]; omega, rfl, rfl⟩
    -- `if (likely(offset >= 8)) { if (dict == 1 || ...) { LZ4_copy18; op += ml; continue; } ... }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_off2 := ev_loc_of_getElem? hL2 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ge8 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .One (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8)
          (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (8 ≤ offset))) :=
      ev_binop (ev_binop hev_off2 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m2))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m2)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge8) ?_
    by_cases hoff8 : 8 ≤ offset
    · -- Fast `LZ4_copy18` path!
      rw [show decide (8 ≤ offset) = true by simp [hoff8]]
      refine wp_det (det_val_if (b := true) rfl) ?_
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_dict2 := ev_loc_of_getElem? hL2 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_dict_eq1 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
          (.Vint (Wrd.repr 32 1)) :=
        ev_binop hev_dict2 (.esr_val _ _) rfl
      refine wp_seqor_at (C := id) rfl hev_dict_eq1 (b := true) rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      -- Three `(void)0` asserts
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      -- `LZ4_copy18(op, match);`
      have hHist2' : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ curOut) := by
        simpa [curOut, List.append_assoc] using hHist2
      let prefSlice := (a.x.prefix64k ++ curOut).drop ((a.x.prefix64k ++ curOut).length - offset)
      have hpref_len : prefSlice.length = offset := by
        simp only [prefSlice, List.length_drop, hhist_len]; omega
      have hpref_in : BytesIn m2 a.x.bDst matchCur prefSlice := by
        have hw := bytesIn_window hHist2' (65535 + curOut.length - offset) offset (by
          rw [hhist_len]; omega)
        have htake : ((a.x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
            prefSlice := by
          simp only [prefSlice, hhist_len]
          exact List.take_of_length_le (by simp [hhist_len]; omega)
        rw [htake] at hw
        have hoff_m : ((a.x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
            (matchCur : Int) := by dsimp [matchCur, opCur]; omega
        rwa [hoff_m] at hw
      refine wp_det det_seq (wp_det det_do ?_)
      csp_call (LZ4_copy18_overlap_ok S hS hC)
      refine ⟨⟨a.x.bDst, opCur, matchCur, prefSlice⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, by omega, by omega, hpref_in,
          rangePerm_sub hW2 (by omega) (by omega), by omega⟩
      · intro t3 v3 m3 hpost3 _
        apply wp_mem_wf; intro hwf3
        dsimp only [copy18OverlapSpec] at hpost3
        rcases hpost3 with ⟨rfl, -, hcop18, hmod3⟩
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hmod3
        have hnext3 : m₀.nextblock + 35 ≤ m3.nextblock := Nat.le_trans hnext2 hmod3.unch.nextblock
        have hL3 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m3 _ :=
          (loc_modifies hL2 hmod3.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
            fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
        have hConsts3 : Lz4Consts m3 := consts_of_modif_dst hwf2 hConsts2 hmod3 hbInc hbDec hbRvl
        have hSrc3 : BytesIn m3 a.x.bSrc a.x.srcOff a.x.srcBytes :=
          hmod3.bytesIn hwf2 hSrc2 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
            rcases hdisj hsrcPos houtPos with hne | hle | hge
            · exact hne hb
            · omega
            · omega
        have hHistPrev3 : BytesIn m3 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ curOut) :=
          hmod3.bytesIn hwf2 hHist2' fun i h1 h2 ⟨_, hlo, _⟩ => by
            simp only [List.length_append, hpre_len] at h2; omega
        let newOut := curOut ++ applyMatch (a.x.prefix64k ++ curOut) offset mlFull
        have hnewOut_len : newOut.length = curOut.length + mlFull := by
          dsimp only [newOut]
          rw [List.length_append, applyMatch_length (by rw [hhist_len]; omega)]
        have hnewOp_eq : opCur + mlFull = a.x.dstOff + newOut.length := by rw [hnewOut_len]; omega
        have hsteps_new : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipAfterOff newOut := by
          refine .step hSteps ?_
          simpa [newOut, curOut, List.append_assoc] using hStep2
        have hmatch3 : BytesIn m3 a.x.bDst opCur (applyMatch (a.x.prefix64k ++ curOut) offset mlFull) := by
          have hcop_am : BytesIn m3 a.x.bDst opCur (applyMatch (a.x.prefix64k ++ curOut) offset 18) := by
            have hcm : copyMatchOut prefSlice 18 = applyMatch (a.x.prefix64k ++ curOut) offset 18 := by
              unfold applyMatch; simp [show offset ≠ 0 by omega, prefSlice]
            rw [← hcm]; exact hcop18
          have htk := bytesIn_window hcop_am 0 mlFull (by
            rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
          rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) hml_le18] at htk
          have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
          rwa [h0] at htk
        have hHist3 : BytesIn m3 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) :=
          bytesIn_prefix_extend h64 hpre_len hHistPrev3 hmatch3
        have hW3 : Mem.rangePerm m3 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hmod3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `op += ml;`
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ml3 := ev_loc_of_getElem? hL3 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_op3 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 mlFull)) T8 m3 =
            some (.Vptr a.x.bDst (Ptrofs.repr (opCur + mlFull))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := mlFull) (by omega) m3
          have heq : (opCur : Int) + (mlFull : Int) = ((opCur + mlFull : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL3 (x := 5720) (by decide) rfl rfl rfl rfl rfl
          hev_ml3 hadd_op3 rfl fun m4 hL4 hst4 => ?_
        have hlink4 := local_store_link hst4
        have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
        have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
        have hnext4 : m₀.nextblock + 35 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
        have hConsts4 : Lz4Consts m4 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
        have hSrc4 : BytesIn m4 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
        have hHist4 : BytesIn m4 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) :=
          hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
        have hW4 : Mem.rangePerm m4 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `continue;` propagates out of the 3 enclosing `Kseq` frames into `hC_k.cont`!
        refine wp_det det_continue_seq (wp_det det_continue_seq (wp_det det_continue_seq ?_))
        have hL_fast : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m4
            (frameFast64k a (some (a.x.srcOff + ipAfterOff)) (some (a.x.dstOff + newOut.length)) none none none) := by
          refine loc_weaken_vals hL4 rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => exact hv
          | 18 =>
            have hv' : v = .Vptr a.x.bDst (Ptrofs.repr (opCur + mlFull)) := by
              have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
            subst hv'; rfl
          | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
          | _ + 35 => cases hv
        exact hC_k.cont E0 m4 ⟨rfl, ipAfterOff, newOut,
          ⟨by omega, by omega, hsteps_new, hHist4, hSrc4, hW4, hConsts4, hK4, hwf4, hnext4⟩,
          by omega, hL_fast⟩ n hn
    · -- `offset < 8`: check `if (unlikely(op + ml >= fastOend)) goto safe_match_copy;`
      rw [show decide (8 ≤ offset) = false by simp [hoff8]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      refine wp_det det_if ?_
      have hev_op2 := ev_loc_of_getElem? hL2 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ml2 := ev_loc_of_getElem? hL2 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_fo2 := ev_loc_of_getElem? hL2 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hadd_opml : semBinaryOperation ge.genvCenv .Oadd
          (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 mlFull)) T8 m2 =
          some (.Vptr a.x.bDst (Ptrofs.repr (opCur + mlFull))) := by
        have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := mlFull) (by omega) m2
        have heq : (opCur : Int) + (mlFull : Int) = ((opCur + mlFull : Nat) : Int) := by omega
        rwa [heq] at h
      have hw_opml : Mem.weakValidPointer m2 a.x.bDst (opCur + mlFull) = true :=
        weakValid_of_rangePerm_le hW2 (by omega) (by omega) (by omega)
      have hw_fo2 : Mem.weakValidPointer m2 a.x.bDst fastOend = true :=
        weakValid_of_rangePerm_le hW2 (by omega) (by omega) (by omega)
      have hev_ge_fo : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .One (.Ebinop .Oge (.Ebinop .Oadd (.Evalof (.Evar 5720 T3) T3)
            (.Evalof (.Evar 5462 T8) T8) T3) (.Evalof (.Evar 340246008283791 T3) T3) T17)
            (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
          (Val.ofBool (decide ((fastOend : Int) ≤ ((opCur + mlFull : Nat) : Int)))) :=
        ev_binop (ev_binop (ev_binop hev_op2 hev_ml2 hadd_opml) hev_fo2
            (semGe_T3 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_opml hw_fo2))
          (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m2)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge_fo) ?_
      by_cases hge : fastOend ≤ opCur + mlFull
      · rw [show decide ((fastOend : Int) ≤ ((opCur + mlFull : Nat) : Int)) = true by simp; omega]
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact fast_ret_safeMatch (by simpa [callCont] using hk) hValidF
          (by omega) (by omega) (by omega) (by omega) hoff_lt hSteps hStep2 hHist2 hK2 hwf2 hL2
      · rw [show decide ((fastOend : Int) ≤ ((opCur + mlFull : Nat) : Int)) = false by simp; omega]
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        exact fastMatchCopy_triple S hS hC a e m₀ hValidF hsrcPos houtPos hsrc23 hout64
          (by omega) (by omega) (by omega) hoff_lt hSteps hStep2 hC_k
          hHist2 hSrc2 hW2 hConsts2 hK2 hwf2 hnext2 hL2 n hn
  | false =>
    -- Long match (`ml == ML_MASK == 15`): inline 1-byte extension fast path!
    have hml15 : ml0 = 15 := by have : ¬ (ml0 ≠ 15) := of_decide_eq_false hml_case; omega
    refine wp_det (det_val_if (b := false) rfl) ?_
    -- 1. `unsigned const s = *ip++;` (slot 36, `92`)
    have hipS_lt : ipAfterOff < a.x.srcBytes.length := by omega
    let sByte := a.x.srcBytes[ipAfterOff]'hipS_lt
    let ipAfterS := ipAfterOff + 1
    refine wp_det det_seq ?_
    refine step_read_token_fast rfl hL1 hwf1 hbSrc_lt hSrc1 hipS_lt hsrcBound rfl
      (tokVar := 92) (by decide) rfl rfl fun m2 m3 hst2 hst3 hL3 => ?_
    have hlink2 := local_store_link hst2
    have hlink3 := local_store_link hst3
    have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
    have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
    have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
    have hnext2 : m₀.nextblock + 35 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
    have hnext3 : m₀.nextblock + 35 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
    have hConsts2 : Lz4Consts m2 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
    have hConsts3 : Lz4Consts m3 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
    have hSrc2 : BytesIn m2 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
    have hSrc3 : BytesIn m3 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
    have hHist2 : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
      hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
    have hHist3 : BytesIn m3 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
      hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
    have hW2 : Mem.rangePerm m2 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    have hW3 : Mem.rangePerm m3 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
    refine wp_det det_skip_seq ?_
    -- 2. `(void)0` (`assert(ip <= iend - (1 + LASTLITERALS))`)
    refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
    -- 3. `ml = ML_MASK + MINMATCH + s;` (`15 + 4 + sByte.toNat`, slot 23)
    let ml1 := 19 + sByte.toNat
    have hs_lt256 : sByte.toNat < 256 := sByte.toNat_lt
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_s3 := ev_loc_of_getElem? hL3 (x := 92) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_19 : Cstrategy.EvalSimpleRvalue ge e m3
        (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0)
        (.Vint (Wrd.repr 32 19)) :=
      ev_binop (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
        (.esr_val _ _) rfl
    have hev_ml1 : Cstrategy.EvalSimpleRvalue ge e m3
        (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Evalof (.Evar 92 T0) T0) T0)
        (.Vint (Wrd.repr 32 ml1)) :=
      ev_binop hev_19 hev_s3 (sem_u32_add_u32 ge.genvCenv (a := 19) (b := sByte.toNat) m3)
    refine wp_set_loc_at' (C := id) rfl hL3 (x := 5462) (by decide) rfl rfl rfl rfl
      hev_ml1 (semCast_u32_to_u64 ml1 (by dsimp [ml1]; omega) m3) rfl fun m4 hL4_raw hst4 => ?_
    have hlink4 := local_store_link hst4
    have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
    have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
    have hnext4 : m₀.nextblock + 35 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
    have hConsts4 : Lz4Consts m4 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
    have hSrc4 : BytesIn m4 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
    have hHist4 : BytesIn m4 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
      hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
    have hW4 : Mem.rangePerm m4 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
    have hL4 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m4
        ((frameFast64k a (some (a.x.srcOff + ipAfterS)) (some opCur) (some matchCur) (some offset) (some ml1)).set
          32 (some (.Vint (Wrd.repr 32 sByte.toNat)))) := by
      refine loc_weaken_vals hL4_raw rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 24 | 25 | 26 | 32 => exact hv
      | 19 | 20 | 21 | 22 | 23 | 27 | 28 | 29 | 30 | 31 | 33 | 34 => cases hv
      | _ + 35 => cases hv
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Shared continuation after `if (likely(s != 255)) { ... } else { ... }`:
    -- executes `if ((op >= fastOend) || (ml >= (size_t)(fastOend - op))) goto safe_match_copy;`
    -- then delegates to `fastMatchCopy_triple`!
    have hcheck_long :
        ∀ (m5 : Mem) (ipML mlFull : Nat),
          ipML < a.x.srcBytes.length →
          4 ≤ mlFull →
          mlFull + 12 < 2 ^ 64 →
          Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipML
            (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset mlFull) →
          BytesIn m5 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) →
          BytesIn m5 a.x.bSrc a.x.srcOff a.x.srcBytes →
          Mem.rangePerm m5 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true →
          Lz4Consts m5 →
          PermsGe (fun _ _ => True) m₀ m5 →
          Mem.Wf m5 →
          m₀.nextblock + 35 ≤ m5.nextblock →
          Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m5
            (frameFast64k a (some (a.x.srcOff + ipML)) (some opCur) (some matchCur) (some offset) (some mlFull)) →
          Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
            (.State fn_LZ4_decompress_fastloop_generic
              (dropSeq 1 (dropSeq 3 (match headSeq 10 sFastLoopBody with
                | .Sifthenelse _ _ sElse => sElse | s => s)))
              (.Kseq (dropSeq 11 sFastLoopBody) k) e m5) := by
      intro m5 ipML mlFull hipML_lt hml4' hml_bound hStep5 hHist5 hSrc5 hW5 hConsts5 hK5 hwf5 hnext5 hL5
      have hgoto_smc :=
        fast_ret_safeMatch (S := S) (hS := hS) (a := a) (e := e) (m₀ := m₀) (m := m5)
          (k := .Kseq (dropSeq 11 sFastLoopBody) k) (n := n)
          (by simpa [callCont] using hk) hValidF
          hipML_lt (by omega) hml4' hml_bound hoff_lt hSteps hStep5 hHist5 hK5 hwf5 hL5
      refine wp_det det_if ?_
      have hev_op5 := ev_loc_of_getElem? hL5 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_fo5 := ev_loc_of_getElem? hL5 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hw_op5 : Mem.weakValidPointer m5 a.x.bDst opCur = true :=
        weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega)
      have hw_fo5 : Mem.weakValidPointer m5 a.x.bDst fastOend = true :=
        weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega)
      have hev_ge_fo : Cstrategy.EvalSimpleRvalue ge e m5
          (.Ebinop .Oge (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 340246008283791 T3) T3) T17)
          (Val.ofBool (decide ((fastOend : Int) ≤ (opCur : Int)))) :=
        ev_binop hev_op5 hev_fo5 (semGe_T3 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_op5 hw_fo5)
      by_cases hop_ge_fo : fastOend ≤ opCur
      · rw [show decide ((fastOend : Int) ≤ (opCur : Int)) = true by simp; omega] at hev_ge_fo
        refine wp_seqor_at (C := id) rfl hev_ge_fo (b := true) rfl ?_
        refine wp_det (det_val_if (b := true) rfl) hgoto_smc
      · rw [show decide ((fastOend : Int) ≤ (opCur : Int)) = false by simp; omega] at hev_ge_fo
        refine wp_seqor_at (C := id) rfl hev_ge_fo (b := false) rfl ?_
        have hev_ml5 := ev_loc_of_getElem? hL5 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        let remFO := fastOend - opCur
        have hremFO_eq : (fastOend : Int) - (opCur : Int) = (remFO : Int) := by omega
        have hev_remFO : Cstrategy.EvalSimpleRvalue ge e m5
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
            (.Vlong (Wrd.repr 64 remFO)) := by
          have hsub := semSub_T3 ge.genvCenv m5 a.x.bDst fastOend opCur
          rw [hremFO_eq] at hsub
          exact ev_cast (ev_binop hev_fo5 hev_op5 hsub) rfl
        have hev_ml_ge : Cstrategy.EvalSimpleRvalue ge e m5
            (.Ebinop .Oge (.Evalof (.Evar 5462 T8) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (remFO ≤ mlFull))) := by
          refine ev_binop hev_ml5 hev_remFO ?_
          change semBinaryOperation ge.genvCenv .Oge
            (.Vlong (Wrd.repr 64 mlFull)) T8 (.Vlong (Wrd.repr 64 remFO)) T8 m5 = _
          unfold semBinaryOperation semCmp
          rw [show classifyCmp T8 T8 = CmpCase.default from rfl]
          unfold semBinarith
          rw [show classifyBinarith T8 T8 = BinarithCase.l .Unsigned from rfl]
          dsimp only [binarithType]
          have hc1 : semCast (.Vlong (Wrd.repr 64 mlFull)) T8 (.Tlong .Unsigned noattr) m5 =
              some (.Vlong (Wrd.repr 64 mlFull)) := rfl
          have hc2 : semCast (.Vlong (Wrd.repr 64 remFO)) T8 (.Tlong .Unsigned noattr) m5 =
              some (.Vlong (Wrd.repr 64 remFO)) := rfl
          rw [hc1, hc2]; dsimp only
          congr 1
          show Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 64 mlFull) (Wrd.repr 64 remFO)) =
            Val.ofBool (decide (remFO ≤ mlFull))
          congr 1
          simp only [Wrd.cmpu, Wrd.ltu,
            LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ mlFull) (by omega : (mlFull : Int) < 2 ^ 64),
            LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ remFO) (by omega : (remFO : Int) < 2 ^ 64)]
          by_cases h : remFO ≤ mlFull
          · simp [h, show ¬ ((mlFull : Int) < (remFO : Int)) by omega]
          · simp [h, show (mlFull : Int) < (remFO : Int) by omega]
        by_cases hml_ge : remFO ≤ mlFull
        · rw [show decide (remFO ≤ mlFull) = true by simp [hml_ge]] at hev_ml_ge
          refine wp_paren_at (C := id) rfl hev_ml_ge rfl ?_
          refine wp_det (det_val_if (b := true) rfl) hgoto_smc
        · rw [show decide (remFO ≤ mlFull) = false by simp [hml_ge]] at hev_ml_ge
          refine wp_paren_at (C := id) rfl hev_ml_ge rfl ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          exact fastMatchCopy_triple S hS hC a e m₀ hValidF hsrcPos houtPos hsrc23 hout64
            hipML_lt hml4' (by omega) hoff_lt hSteps hStep5 hC_k
            hHist5 hSrc5 hW5 hConsts5 hK5 hwf5 hnext5 hL5 n hn
    -- 4. `if (likely(s != 255)) { ... } else { read_variable_length ... }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_s4 := ev_loc_of_getElem? hL4 (x := 92) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_s_ne255 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .One (.Ebinop .One (.Evalof (.Evar 92 T0) T0) (.Eval (.Vint (Wrd.repr 32 255)) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (sByte.toNat ≠ 255))) :=
      ev_binop (ev_binop hev_s4 (.esr_val _ _) (sem_u32_ne_i32 ge.genvCenv (by omega) (by decide) m4))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m4)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_s_ne255) ?_
    by_cases hs255 : sByte.toNat = 255
    · -- `s == 255`: call `read_variable_length(&ip, iend - 6)`!
      rw [show decide (sByte.toNat ≠ 255) = false by simp [hs255]]
      refine wp_det (det_val_if (b := false) rfl) ?_
      -- `size_t const addl = read_variable_length(&ip, iend - (1 + 5));` (slot 37, `4534383727434`)
      refine wp_det det_seq (wp_det det_do ?_)
      obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc_fast hL4 rfl
      let ilim := iendCur - 6
      let rvlSlice := (a.x.srcBytes.drop ipAfterS).take (ilim - (a.x.srcOff + ipAfterS))
      have hrvl_len : rvlSlice.length = ilim - (a.x.srcOff + ipAfterS) := by
        simp only [rvlSlice, List.length_take, List.length_drop]; omega
      have hrvl_in : BytesIn m4 a.x.bSrc ((a.x.srcOff + ipAfterS : Nat) : Int) rvlSlice := by
        have hw := bytesIn_window hSrc4 ipAfterS (ilim - (a.x.srcOff + ipAfterS)) (by omega)
        have hoff : (a.x.srcOff : Int) + (ipAfterS : Int) = ((a.x.srcOff + ipAfterS : Nat) : Int) := by omega
        rwa [hoff] at hw
      have hw_ip : Mem.weakValidPointer m4 a.x.bSrc (a.x.srcOff + ipAfterS) = true :=
        weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega)
      have hw_ilim : Mem.weakValidPointer m4 a.x.bSrc ilim = true :=
        weakValid_of_bytesIn hSrc4 (by omega) (by omega) (by omega)
      have hrvl_blk_ne : m₀.nextblock + 17 ≠ rvl_error_blk := by
        obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
      have hrvl_src_ne : m₀.nextblock + 17 ≠ a.x.bSrc := by bomega
      have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
        rw [hrvl_len]; have hsz := (hsrc_valid hsrcPos).1; unfold rvlErrorVal; omega
      have hev_iend4 := ev_loc_of_getElem? hL4 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_6 : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17)
          (.Vint (Wrd.repr 32 6)) :=
        ev_binop (.esr_val _ _) (.esr_val _ _) rfl
      have hev_ilim : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
            (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
          (.Vptr a.x.bSrc (Ptrofs.repr ilim)) := by
        refine ev_binop hev_iend4 hev_6 ?_
        have h := semSub_T3_int ge.genvCenv (b := a.x.bSrc) (s := iendCur) (d := 6) ⟨by omega, by omega⟩ m4
        have heq : (iendCur : Int) - 6 = (ilim : Int) := by dsimp [ilim]; omega
        rwa [heq] at h
      csp_call (read_variable_length_ok S hS)
      refine ⟨⟨m₀.nextblock + 17, 0, a.x.bSrc, a.x.srcOff + ipAfterS, ilim, rvlSlice⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts4.rvlErr, hrvl_in, hrvl_len,
          hw_ip, hw_ilim, by omega, by omega, by omega, hrvl_bound⟩
      · intro t5 v5 m5 hpost5 _
        apply wp_mem_wf; intro hwf5
        dsimp only [readVarLenSpecC] at hpost5
        rcases hpost5 with ⟨rfl, hmod5, hres5⟩
        have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hmod5
        have hnext5 : m₀.nextblock + 35 ≤ m5.nextblock := Nat.le_trans hnext4 hmod5.unch.nextblock
        have hConsts5 : Lz4Consts m5 := by
          obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
          refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
          · exact load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.inc32 i hi)
          · exact load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts4.dec64 i hi)
          · exact load_unchanged hmod5.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts4.rvlErr
        have hSrc5 : BytesIn m5 a.x.bSrc a.x.srcOff a.x.srcBytes :=
          hmod5.bytesIn hwf4 hSrc4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hHist5 : BytesIn m5 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
          hmod5.bytesIn hwf4 hHist4 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hW5 : Mem.rangePerm m5 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hmod5.rangePerm hwf4 hW4 fun _ _ _ => trivial
        cases hrvl_spec : readVarLenSpec rvlSlice with
        | none =>
          rw [hrvl_spec] at hres5
          rcases hres5 with ⟨rfl, hip_ld5⟩
          have hip_ld5' : Mem.load .Mptr m5 (m₀.nextblock + 17) 0 =
              some (.Vptr a.x.bSrc (Ptrofs.repr ((max (a.x.srcOff + ipAfterS) ilim : Nat) : Int))) := by
            have h0 : ((0 : Nat) : Int) = 0 := rfl
            rw [h0] at hip_ld5
            have hm : max ((a.x.srcOff : Int) + (ipAfterS : Int)) (ilim : Int) =
                ((max (a.x.srcOff + ipAfterS) ilim : Nat) : Int) := by omega
            rw [← hm]; exact hip_ld5
          have hL5 := loc_of_rvl_ip_fast hL4 hmod5 hip_ld5'
          refine wp_set_loc_at' (C := id) rfl hL5 (x := 4534383727434) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
          have hlink6 := local_store_link hst6
          have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
          have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
          have hnext6 : m₀.nextblock + 35 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
          have hConsts6 : Lz4Consts m6 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          refine wp_det det_seq (wp_det det_if ?_)
          have hev_a1 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m6
              (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
            ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
              (Loc.get_none hL6 (by decide)) symb_rvl_error) rfl rfl rfl (by
                show Mem.load .Mint64 m6 rvl_error_blk Ptrofs.zero.unsigned = _
                rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
          have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .Oeq (.Evalof (.Evar 4534383727434 T8) T8)
                (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool true) := by
            have h := sem_u64_eq ge.genvCenv (a := rvlErrorVal) (b := rvlErrorVal)
              (by unfold rvlErrorVal; omega) (by unfold rvlErrorVal; omega) m6
            simpa using ev_binop hev_a1 hev_rvl_g h
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          exact fast_ret_outputError (by simpa [callCont] using hk) hL6 rfl hK6
        | some p =>
          rcases p with ⟨addl, consumed⟩
          rw [hrvl_spec] at hres5
          rcases hres5 with ⟨rfl, hip_ld5⟩
          obtain ⟨hc1, hcle, haddl_lt⟩ := readVarLenSpec_bounds hrvl_spec
          have hipML_lt : ipAfterS + consumed < a.x.srcBytes.length := by rw [hrvl_len] at hcle; omega
          have haddl_bound : addl < rvlErrorVal := by rw [hrvl_len] at hcle; omega
          have hip_ld5' : Mem.load .Mptr m5 (m₀.nextblock + 17) 0 =
              some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterS + consumed)))) := by
            have h0 : ((0 : Nat) : Int) = 0 := rfl
            rw [h0] at hip_ld5
            simpa [Int.add_assoc] using hip_ld5
          have hL5 := loc_of_rvl_ip_fast hL4 hmod5 hip_ld5'
          refine wp_set_loc_at' (C := id) rfl hL5 (x := 4534383727434) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
          have hlink6 := local_store_link hst6
          have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
          have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
          have hnext6 : m₀.nextblock + 35 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
          have hConsts6 : Lz4Consts m6 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
          have hSrc6 : BytesIn m6 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
          have hHist6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
            hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
          have hW6 : Mem.rangePerm m6 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
            hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `if (addl == rvl_error)` -> false
          refine wp_det det_seq (wp_det det_if ?_)
          have hev_a1 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m6
              (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
            ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
              (Loc.get_none hL6 (by decide)) symb_rvl_error) rfl rfl rfl (by
                show Mem.load .Mint64 m6 rvl_error_blk Ptrofs.zero.unsigned = _
                rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts6.rvlErr)
          have hev_ne_err : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .Oeq (.Evalof (.Evar 4534383727434 T8) T8)
                (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool false) := by
            have h := sem_u64_eq ge.genvCenv (a := addl) (b := rvlErrorVal)
              (by unfold rvlErrorVal at haddl_bound; omega) (by unfold rvlErrorVal; omega) m6
            have hne : decide (addl = rvlErrorVal) = false := by simp; omega
            rw [hne] at h
            exact ev_binop hev_a1 hev_rvl_g h
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ne_err) ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          -- `if (unlikely(addl > (size_t)(-1) - (15 + 4 + 255 + 12)))` -> false!
          have haddl_small : addl < rvlErrorVal - 286 := by
            have hsz := (hsrc_valid hsrcPos).1
            rw [hrvl_len] at hcle
            unfold rvlErrorVal; omega
          refine wp_det det_seq (wp_det det_if ?_)
          have hev_a1_2 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_286 : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
                (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
                (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 255)) T17) T0)
                (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                  (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
              (.Vint (Wrd.repr 32 286)) :=
            ev_binop (ev_binop (ev_binop (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl)
              (.esr_val _ _) rfl) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
              (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl
          have hev_max286 : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
                  (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
                  (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 255)) T17) T0)
                  (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                    (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0) T8)
              (.Vlong (Wrd.repr 64 ((rvlErrorVal - 286 : Nat) : Int))) :=
            ev_binop (ev_cast (ev_unop (.esr_val _ _) rfl) rfl) hev_286
              (sem_u64_sub_neg1_u32 ge.genvCenv (k := 286) (by decide) m6)
          have hev_ovf : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .One (.Ebinop .Ogt (.Evalof (.Evar 4534383727434 T8) T8)
                (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                  (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
                    (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
                    (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 255)) T17) T0)
                    (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                      (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0) T8) T17)
                (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
              (.Vint (Wrd.repr 32 0)) := by
            have hgt := semGt_u64 ge.genvCenv (a := addl) (b := rvlErrorVal - 286)
              (by unfold rvlErrorVal at haddl_small; omega)
              (by unfold rvlErrorVal; omega) m6
            have hf : decide (rvlErrorVal - 286 < addl) = false := by simp; omega
            rw [hf] at hgt
            exact ev_binop (ev_binop hev_a1_2 hev_max286 hgt) (.esr_val _ _) rfl
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ovf) ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          -- `ml += addl;` (slot 23)
          let mlFull := ml1 + addl
          have hmlFull_bound : mlFull + 12 < 2 ^ 64 := by unfold rvlErrorVal at haddl_small; omega
          refine wp_det det_do ?_
          have hev_a1_3 := ev_loc_of_getElem? hL6 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5462) (by decide) rfl rfl rfl rfl rfl
            hev_a1_3 (sem_u64_add ge.genvCenv m6) rfl fun m7 hL7_raw hst7 => ?_
          have hlink7 := local_store_link hst7
          have hwf7 : Mem.Wf m7 := Mem.wf_store_of_success hwf6 hst7
          have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hlink7
          have hnext7 : m₀.nextblock + 35 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
          have hConsts7 : Lz4Consts m7 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
          have hSrc7 : BytesIn m7 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
          have hHist7 : BytesIn m7 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
            hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
          have hW7 : Mem.rangePerm m7 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
            hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
          have hL7 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m7
              (frameFast64k a (some (a.x.srcOff + (ipAfterS + consumed))) (some opCur) (some matchCur) (some offset) (some mlFull)) := by
            refine loc_weaken_vals hL7_raw rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 24 | 25 | 26 => exact hv
            | 19 | 20 | 21 | 22 | 23 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
            | _ + 35 => cases hv
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- Assemble `DecodeLen` for `sByte (= 255) :: rvlSlice`
          have hrvl_full : readVarLenSpec (a.x.srcBytes.drop ipAfterOff) =
              some (addl + 255, consumed + 1) := by
            have hdrop_cons : a.x.srcBytes.drop ipAfterOff = sByte :: a.x.srcBytes.drop ipAfterS :=
              List.drop_eq_getElem_cons hipS_lt
            rw [hdrop_cons, readVarLenSpec_cons_255_local hs255,
              readVarLenSpec_of_take hrvl_spec]
            rfl
          have hdecML : DecodeLen a.x.srcBytes ml0 ipAfterOff (mlFull - 4) (ipAfterS + consumed) := by
            unfold DecodeLen
            simp only [hml15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
            exact ⟨addl + 255, consumed + 1, hrvl_full, by omega, by dsimp [ipAfterS]; omega⟩
          have hStep7 : Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid (ipAfterS + consumed)
              (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset mlFull) :=
            ⟨tok, ll, ipAfterLL, b0, b1, mlFull, ipAfterS + consumed,
              hip_lt, htok_eq, hdecLL, by omega, hb0_eq, hb1_eq, hdecML, by omega, by omega,
              by simp only [List.length_append, hpre_len]; omega, rfl, rfl⟩
          exact hcheck_long m7 (ipAfterS + consumed) mlFull hipML_lt (by omega) hmlFull_bound
            hStep7 hHist7 hSrc7 hW7 hConsts7 hK7 hwf7 hnext7 hL7
    · -- `s != 255`: 1-byte match-length extension!
      rw [show decide (sByte.toNat ≠ 255) = true by simp [hs255]]
      refine wp_det (det_val_if (b := true) rfl) ?_
      have hrvl_1 : readVarLenSpec (a.x.srcBytes.drop ipAfterOff) = some (sByte.toNat, 1) := by
        have hdrop_cons : a.x.srcBytes.drop ipAfterOff = sByte :: a.x.srcBytes.drop ipAfterS :=
          List.drop_eq_getElem_cons hipS_lt
        rw [hdrop_cons]; unfold readVarLenSpec; simp [hs255]
      have hdecML1 : DecodeLen a.x.srcBytes ml0 ipAfterOff (ml1 - 4) ipAfterS := by
        unfold DecodeLen
        simp only [hml15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
        exact ⟨sByte.toNat, 1, hrvl_1, by omega, rfl⟩
      have hStep4 : Lz4SeqStep a.x.prefix64k a.x.srcBytes ipBefore mid ipAfterS
          (mid ++ lits ++ applyMatch (a.x.prefix64k ++ mid ++ lits) offset ml1) :=
        ⟨tok, ll, ipAfterLL, b0, b1, ml1, ipAfterS,
          hip_lt, htok_eq, hdecLL, by omega, hb0_eq, hb1_eq, hdecML1, by omega, by omega,
          by simp only [List.length_append, hpre_len]; omega, rfl, rfl⟩
      have hL4_clean : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m4
          (frameFast64k a (some (a.x.srcOff + ipAfterS)) (some opCur) (some matchCur) (some offset) (some ml1)) := by
        refine loc_weaken_vals hL4 rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 24 | 25 | 26 => exact hv
        | 19 | 20 | 21 | 22 | 23 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
        | _ + 35 => cases hv
      have hfall_long :
          Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
            (.State fn_LZ4_decompress_fastloop_generic .Sskip
              (.Kseq (dropSeq 1 (dropSeq 3 (match headSeq 10 sFastLoopBody with
                | .Sifthenelse _ _ sElse => sElse | s => s)))
                (.Kseq (dropSeq 11 sFastLoopBody) k)) e m4) :=
        wp_det det_skip_seq (hcheck_long m4 ipAfterS ml1 (by omega) (by omega) (by omega)
          hStep4 hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4_clean)
      -- Evaluate `if ((dict != 2) && likely((s <= 45) && (offset >= 32)) && ((dict == 1) || ...) && likely((op < fastOend) && (ml < (size_t)(fastOend - op))))`
      refine wp_det det_if ?_
      have hev_dict4 := ev_loc_of_getElem? hL4 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_dict_ne2 : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .One (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
          (.Vint (Wrd.repr 32 1)) :=
        ev_binop hev_dict4 (.esr_val _ _) rfl
      refine wp_seqand_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17)
        rfl hev_dict_ne2 (b := true) rfl ?_
      -- Evaluate `(s <= 45) && (offset >= 32)` inside `likely(...)` (`!= 0`)
      have hev_s4' := ev_loc_of_getElem? hL4 (x := 92) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_s_le45 : Cstrategy.EvalSimpleRvalue ge e m4
          (.Ebinop .Ole (.Evalof (.Evar 92 T0) T0) (.Eval (.Vint (Wrd.repr 32 45)) T17) T17)
          (Val.ofBool (decide (sByte.toNat ≤ 45))) :=
        ev_binop hev_s4' (.esr_val _ _) (sem_u32_le_i32 ge.genvCenv (by omega) (by decide) m4)
      by_cases hs45 : sByte.toNat ≤ 45
      · rw [show decide (sByte.toNat ≤ 45) = true by simp [hs45]] at hev_s_le45
        refine wp_seqand_at
          (C := fun r => .Eseqand (.Eseqand (.Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17) _ T17) _ T17)
          rfl hev_s_le45 (b := true) rfl ?_
        have hev_off4 := ev_loc_of_getElem? hL4 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_off_ge32 : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 32)) T17) T17)
            (Val.ofBool (decide (32 ≤ offset))) :=
          ev_binop hev_off4 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m4)
        by_cases hoff32 : 32 ≤ offset
        · rw [show decide (32 ≤ offset) = true by simp [hoff32]] at hev_off_ge32
          refine wp_paren_at
            (C := fun r => .Eseqand (.Eseqand (.Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17) _ T17) _ T17)
            rfl hev_off_ge32 rfl ?_
          refine wp_paren_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17)
            rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
          -- `(dict == 1) || ...` -> `dict == 1` is true!
          have hev_dict_eq1 : Cstrategy.EvalSimpleRvalue ge e m4
              (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
              (.Vint (Wrd.repr 32 1)) :=
            ev_binop hev_dict4 (.esr_val _ _) rfl
          refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl (.esr_val _ _) (b := true) rfl ?_
          refine wp_seqor_at (C := fun r => .Eseqand (.Eparen r typeBool T17) _ T17)
            rfl hev_dict_eq1 (b := true) rfl ?_
          refine wp_paren_at (C := fun r => .Eseqand r _ T17) rfl (.esr_val _ _) rfl ?_
          refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := true) rfl ?_
          -- Evaluate `likely((op < fastOend) && (ml < (size_t)(fastOend - op)))`
          have hev_op4 := ev_loc_of_getElem? hL4 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_fo4 := ev_loc_of_getElem? hL4 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hw_op4 : Mem.weakValidPointer m4 a.x.bDst opCur = true :=
            weakValid_of_rangePerm_le hW4 (by omega) (by omega) (by omega)
          have hw_fo4 : Mem.weakValidPointer m4 a.x.bDst fastOend = true :=
            weakValid_of_rangePerm_le hW4 (by omega) (by omega) (by omega)
          have hev_op_lt_fo : Cstrategy.EvalSimpleRvalue ge e m4
              (.Ebinop .Olt (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 340246008283791 T3) T3) T17)
              (Val.ofBool (decide ((opCur : Int) < (fastOend : Int)))) :=
            ev_binop hev_op4 hev_fo4 (semLt_T3 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_op4 hw_fo4)
          by_cases hop_lt_fo : opCur < fastOend
          · rw [show decide ((opCur : Int) < (fastOend : Int)) = true by simp; omega] at hev_op_lt_fo
            refine wp_seqand_at
              (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
              rfl hev_op_lt_fo (b := true) rfl ?_
            have hev_ml4 := ev_loc_of_getElem? hL4 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
            let remFO := fastOend - opCur
            have hremFO_eq : (fastOend : Int) - (opCur : Int) = (remFO : Int) := by omega
            have hev_remFO : Cstrategy.EvalSimpleRvalue ge e m4
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
                (.Vlong (Wrd.repr 64 remFO)) := by
              have hsub := semSub_T3 ge.genvCenv m4 a.x.bDst fastOend opCur
              rw [hremFO_eq] at hsub
              exact ev_cast (ev_binop hev_fo4 hev_op4 hsub) rfl
            have hev_ml_lt : Cstrategy.EvalSimpleRvalue ge e m4
                (.Ebinop .Olt (.Evalof (.Evar 5462 T8) T8)
                  (.Ecast (.Ebinop .Osub (.Evalof (.Evar 340246008283791 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
                (Val.ofBool (decide (ml1 < remFO))) :=
              ev_binop hev_ml4 hev_remFO (sem_u64_lt ge.genvCenv (by omega) (by omega) m4)
            by_cases hml_lt_rem : ml1 < remFO
            · -- Fast 1-byte long match path (`19 ≤ ml1 ≤ 64`, `32 ≤ offset`, `op + 64 ≤ oend`):
              -- `LZ4_memcpy(op, match, 32); LZ4_memcpy(op + 32, match + 32, 32); op += ml; continue;`
              rw [show decide (ml1 < remFO) = true by simp [hml_lt_rem]] at hev_ml_lt
              refine wp_paren_at
                (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                rfl hev_ml_lt rfl ?_
              refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
              refine wp_det (det_val_if (b := true) rfl) ?_
              -- `(void)0` (`assert(op + 64 <= oend)`)
              refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
              -- 1st `LZ4_memcpy(op, match, 32)`
              let hist := a.x.prefix64k ++ curOut
              have hHist4' : BytesIn m4 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) hist := by
                simpa [hist, curOut, List.append_assoc] using hHist4
              let blk1 := (hist.drop (hist.length - offset)).take 32
              have hblk1_len : blk1.length = 32 := by simp [blk1, hist, hhist_len]; omega
              have hblk1_in : BytesIn m4 a.x.bDst matchCur blk1 := by
                have hw := bytesIn_window hHist4' (hist.length - offset) 32 (by simp [hist, hhist_len]; omega)
                have hoff_m : ((a.x.dstOff - 65535 : Nat) : Int) + ((hist.length - offset : Nat) : Int) =
                    (matchCur : Int) := by dsimp [matchCur, opCur, hist]; rw [hhist_len]; omega
                rwa [hoff_m] at hw
              refine wp_det det_seq (wp_det det_do ?_)
              csp_call (memcpy_ok S hC)
              refine ⟨⟨a.x.bDst, opCur, a.x.bDst, matchCur, blk1⟩, ?_, ?_⟩
              · spec_open
                have hwv_m4 : Mem.weakValidPointer m4 a.x.bDst matchCur = true := by
                  have hlo : ((a.x.dstOff - 65535 : Nat) : Int) ≤ (matchCur : Int) := by
                    dsimp [matchCur, opCur]; omega
                  have hhi : (matchCur : Int) ≤ ((a.x.dstOff - 65535 : Nat) : Int) + (hist.length : Int) := by
                    rw [show hist.length = 65535 + curOut.length from hhist_len]
                    dsimp [matchCur, opCur]; omega
                  have hpos : 0 < hist.length := by rw [show hist.length = 65535 + curOut.length from hhist_len]; omega
                  exact weakValid_of_bytesIn hHist4' hlo hhi hpos
                exact ⟨by rw [hblk1_len]; step_val, hblk1_in,
                  rangePerm_sub hW4 (by omega) (by rw [hblk1_len]; omega),
                  weakValid_of_rangePerm_le hW4 (by omega) (by omega) (by omega),
                  hwv_m4,
                  Or.inr (Or.inl (by rw [hblk1_len]; dsimp [matchCur, opCur]; omega)),
                  by rw [hblk1_len]; dsimp [opCur, fastOend, oendCur] at hop_lt_fo hoend_lt ⊢; omega,
                  by rw [hblk1_len]; dsimp [matchCur, opCur, fastOend, oendCur] at hop_lt_fo hoend_lt ⊢; omega⟩
              · intro t5 v5 m5 hpost5 _
                apply wp_mem_wf; intro hwf5
                dsimp only [memcpySpec] at hpost5
                rcases hpost5 with ⟨rfl, -, hcop5, hmod5⟩
                rw [hblk1_len] at hmod5
                have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hmod5
                have hnext5 : m₀.nextblock + 35 ≤ m5.nextblock := Nat.le_trans hnext4 hmod5.unch.nextblock
                have hL5 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m5 _ :=
                  (loc_modifies hL4 hmod5.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
                    fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
                have hConsts5 : Lz4Consts m5 := consts_of_modif_dst hwf4 hConsts4 hmod5 hbInc hbDec hbRvl
                have hSrc5 : BytesIn m5 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                  hmod5.bytesIn hwf4 hSrc4 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
                    rcases hdisj hsrcPos houtPos with hne | hle | hge
                    · exact hne hb
                    · omega
                    · omega
                have hHistPrev5 : BytesIn m5 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) hist :=
                  hmod5.bytesIn hwf4 hHist4' fun i h1 h2 ⟨_, hlo, _⟩ => by
                    simp only [hist, List.length_append, hpre_len] at h2; omega
                have hHist5 : BytesIn m5 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (hist ++ blk1) := by
                  simpa [hist, List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev5 hcop5
                have hW5 : Mem.rangePerm m5 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                  hmod5.rangePerm hwf4 hW4 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- 2nd `LZ4_memcpy(op + 32, match + 32, 32)`
                let blk2 := ((hist ++ blk1).drop (hist.length - offset + 32)).take 32
                have hblk2_len : blk2.length = 32 := by simp [blk2, hist, hhist_len, hblk1_len]; omega
                have hblk2_in : BytesIn m5 a.x.bDst (matchCur + 32) blk2 := by
                  have hw := bytesIn_window hHist5 (hist.length - offset + 32) 32
                    (by simp [hist, hhist_len, hblk1_len]; omega)
                  have hoff_m : ((a.x.dstOff - 65535 : Nat) : Int) + ((hist.length - offset + 32 : Nat) : Int) =
                      ((matchCur + 32 : Nat) : Int) := by dsimp [matchCur, opCur, hist]; rw [hhist_len]; omega
                  rwa [hoff_m] at hw
                refine wp_det det_seq (wp_det det_do ?_)
                have hev_op5 := ev_loc_of_getElem? hL5 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
                have hev_m5 := ev_loc_of_getElem? hL5 (x := 1362219670) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
                have hev_op32 : Cstrategy.EvalSimpleRvalue ge e m5
                    (.Ebinop .Oadd (.Evalof (.Evar 5720 T3) T3) (.Eval (.Vint (Wrd.repr 32 32)) T17) T3)
                    (.Vptr a.x.bDst (Ptrofs.repr (opCur + 32))) := by
                  refine ev_binop hev_op5 (.esr_val _ _) ?_
                  have h := semAdd_T3_int ge.genvCenv (b := a.x.bDst) (s := opCur) (d := 32) ⟨by omega, by omega⟩ m5
                  have heq : (opCur : Int) + 32 = ((opCur + 32 : Nat) : Int) := by omega
                  rwa [heq] at h
                have hev_m32 : Cstrategy.EvalSimpleRvalue ge e m5
                    (.Ebinop .Oadd (.Evalof (.Evar 1362219670 T3) T3) (.Eval (.Vint (Wrd.repr 32 32)) T17) T3)
                    (.Vptr a.x.bDst (Ptrofs.repr (matchCur + 32))) := by
                  refine ev_binop hev_m5 (.esr_val _ _) ?_
                  have h := semAdd_T3_int ge.genvCenv (b := a.x.bDst) (s := matchCur) (d := 32) ⟨by omega, by omega⟩ m5
                  have heq : (matchCur : Int) + 32 = ((matchCur + 32 : Nat) : Int) := by omega
                  rwa [heq] at h
                csp_call (memcpy_ok S hC)
                refine ⟨⟨a.x.bDst, opCur + 32, a.x.bDst, matchCur + 32, blk2⟩, ?_, ?_⟩
                · spec_open
                  have hwv_m5 : Mem.weakValidPointer m5 a.x.bDst (matchCur + 32) = true := by
                    have hlen5 : (hist ++ blk1).length = 65535 + curOut.length + 32 := by
                      rw [List.length_append, hhist_len, hblk1_len]
                    have hlo : ((a.x.dstOff - 65535 : Nat) : Int) ≤ ((matchCur + 32 : Nat) : Int) := by
                      dsimp [matchCur, opCur]; omega
                    have hhi : ((matchCur + 32 : Nat) : Int) ≤
                        ((a.x.dstOff - 65535 : Nat) : Int) + ((hist ++ blk1).length : Int) := by
                      rw [hlen5]; dsimp [matchCur, opCur]; omega
                    have hpos : 0 < (hist ++ blk1).length := by rw [hlen5]; omega
                    exact weakValid_of_bytesIn hHist5 hlo hhi hpos
                  exact ⟨by rw [hblk2_len]; step_val, hblk2_in,
                    rangePerm_sub hW5 (by omega) (by rw [hblk2_len]; omega),
                    weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega),
                    hwv_m5,
                    Or.inr (Or.inl (by rw [hblk2_len]; dsimp [matchCur, opCur]; omega)),
                    by rw [hblk2_len]; dsimp [opCur, fastOend, oendCur] at hop_lt_fo hoend_lt ⊢; omega,
                    by rw [hblk2_len]; dsimp [matchCur, opCur, fastOend, oendCur] at hop_lt_fo hoend_lt ⊢; omega⟩
                · intro t6 v6 m6 hpost6 _
                  apply wp_mem_wf; intro hwf6
                  dsimp only [memcpySpec] at hpost6
                  rcases hpost6 with ⟨rfl, -, hcop6, hmod6⟩
                  rw [hblk2_len] at hmod6
                  have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hmod6
                  have hnext6 : m₀.nextblock + 35 ≤ m6.nextblock := Nat.le_trans hnext5 hmod6.unch.nextblock
                  have hL6 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m6 _ :=
                    (loc_modifies hL5 hmod6.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
                      fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
                  have hConsts6 : Lz4Consts m6 := consts_of_modif_dst hwf5 hConsts5 hmod6 hbInc hbDec hbRvl
                  have hSrc6 : BytesIn m6 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                    hmod6.bytesIn hwf5 hSrc5 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
                      rcases hdisj hsrcPos houtPos with hne | hle | hge
                      · exact hne hb
                      · omega
                      · omega
                  have hHistPrev6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (hist ++ blk1) :=
                    hmod6.bytesIn hwf5 hHist5 fun i h1 h2 ⟨_, hlo, _⟩ => by
                      simp only [List.length_append, hist, hpre_len, hblk1_len] at h2; omega
                  have hHist64 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (hist ++ (blk1 ++ blk2)) := by
                    have hcop6' : BytesIn m6 a.x.bDst
                        (((a.x.dstOff - 65535 : Nat) : Int) + ((hist ++ blk1).length : Int)) blk2 := by
                      have hoff_m : ((a.x.dstOff - 65535 : Nat) : Int) + ((hist ++ blk1).length : Int) =
                          ((opCur + 32 : Nat) : Int) := by
                        rw [List.length_append, hhist_len, hblk1_len]; dsimp [opCur]; omega
                      rw [hoff_m]
                      exact hcop6
                    have happ : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) ((hist ++ blk1) ++ blk2) :=
                      @bytesIn_append m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (hist ++ blk1) blk2 hHistPrev6 hcop6'
                    rwa [List.append_assoc] at happ
                  let newOut := curOut ++ applyMatch hist offset ml1
                  have hnewOut_len : newOut.length = curOut.length + ml1 := by
                    dsimp only [newOut]
                    rw [List.length_append, applyMatch_length (by rw [hhist_len]; omega)]
                  have hnewOp_eq : opCur + ml1 = a.x.dstOff + newOut.length := by rw [hnewOut_len]; omega
                  have hsteps_new : Lz4Steps a.x.prefix64k a.x.srcBytes 0 [] ipAfterS newOut := by
                    refine .step hSteps ?_
                    simpa [newOut, hist, curOut, List.append_assoc] using hStep4
                  have hHist6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) := by
                    have h64_eq : (blk1 ++ blk2).take ml1 = applyMatch hist offset ml1 :=
                      memcpy32_twice_eq_applyMatch hist hoff32 (by rw [hhist_len]; omega) (by dsimp [ml1]; omega)
                    have hlen64 : (hist ++ (blk1 ++ blk2)).length = hist.length + 64 := by
                      simp only [List.length_append, hblk1_len, hblk2_len]
                    have htk := bytesIn_window hHist64 0 (hist.length + ml1)
                      (by rw [hlen64]; dsimp [ml1]; omega)
                    have htake_eq : ((hist ++ (blk1 ++ blk2)).drop 0).take (hist.length + ml1) =
                        a.x.prefix64k ++ newOut := by
                      rw [List.drop_zero, List.take_append,
                        List.take_of_length_le (by omega : hist.length ≤ hist.length + ml1),
                        show hist.length + ml1 - hist.length = ml1 by omega, h64_eq]
                      simp only [hist, newOut, List.append_assoc]
                    rw [htake_eq] at htk
                    have h0 : ((a.x.dstOff - 65535 : Nat) : Int) + ((0 : Nat) : Int) =
                        ((a.x.dstOff - 65535 : Nat) : Int) := by omega
                    rwa [h0] at htk
                  have hW6 : Mem.rangePerm m6 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                    hmod6.rangePerm hwf5 hW5 fun _ _ _ => trivial
                  refine wp_det det_val_do (wp_det det_skip_seq ?_)
                  -- `op += ml;`
                  refine wp_det det_seq (wp_det det_do ?_)
                  have hev_ml6 := ev_loc_of_getElem? hL6 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
                  have hadd_op6 : semBinaryOperation ge.genvCenv .Oadd
                      (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ml1)) T8 m6 =
                      some (.Vptr a.x.bDst (Ptrofs.repr (opCur + ml1))) := by
                    have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := ml1) (by omega) m6
                    have heq : (opCur : Int) + (ml1 : Int) = ((opCur + ml1 : Nat) : Int) := by omega
                    rwa [heq] at h
                  refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5720) (by decide) rfl rfl rfl rfl rfl
                    hev_ml6 hadd_op6 rfl fun m7 hL7 hst7 => ?_
                  have hlink7 := local_store_link hst7
                  have hwf7 : Mem.Wf m7 := Mem.wf_store_of_success hwf6 hst7
                  have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hlink7
                  have hnext7 : m₀.nextblock + 35 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
                  have hConsts7 : Lz4Consts m7 :=
                    consts_of_local_store hL.wf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
                  have hSrc7 : BytesIn m7 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
                  have hHist7 : BytesIn m7 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ newOut) :=
                    hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
                  have hW7 : Mem.rangePerm m7 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                    hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
                  refine wp_det det_val_do (wp_det det_skip_seq ?_)
                  -- `continue;` propagates out of the 2 enclosing `Kseq` frames into `hC_k.cont`!
                  refine wp_det det_continue_seq (wp_det det_continue_seq ?_)
                  have hL_fast : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m7
                      (frameFast64k a (some (a.x.srcOff + ipAfterS)) (some (a.x.dstOff + newOut.length)) none none none) := by
                    refine loc_weaken_vals hL7 rfl fun i v hv => ?_
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => exact hv
                    | 18 =>
                      have hv' : v = .Vptr a.x.bDst (Ptrofs.repr (opCur + ml1)) := by
                        have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
                      subst hv'; rfl
                    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
                    | _ + 35 => cases hv
                  exact hC_k.cont E0 m7 ⟨rfl, ipAfterS, newOut,
                    ⟨by omega, by omega, hsteps_new, hHist7, hSrc7, hW7, hConsts7, hK7, hwf7, hnext7⟩,
                    by omega, hL_fast⟩ n hn
            · rw [show decide (ml1 < remFO) = false by simp [hml_lt_rem]] at hev_ml_lt
              refine wp_paren_at
                (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
                rfl hev_ml_lt rfl ?_
              refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
              refine wp_det (det_val_if (b := false) rfl) hfall_long
          · rw [show decide ((opCur : Int) < (fastOend : Int)) = false by simp; omega] at hev_op_lt_fo
            refine wp_seqand_at
              (C := fun r => .Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17)
              rfl hev_op_lt_fo (b := false) rfl ?_
            refine wp_paren_at (C := id) rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
            refine wp_det (det_val_if (b := false) rfl) hfall_long
        · rw [show decide (32 ≤ offset) = false by simp [hoff32]] at hev_off_ge32
          refine wp_paren_at
            (C := fun r => .Eseqand (.Eseqand (.Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17) _ T17) _ T17)
            rfl hev_off_ge32 rfl ?_
          refine wp_paren_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17)
            rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
          refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl (.esr_val _ _) (b := false) rfl ?_
          refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
          refine wp_det (det_val_if (b := false) rfl) hfall_long
      · rw [show decide (sByte.toNat ≤ 45) = false by simp [hs45]] at hev_s_le45
        refine wp_seqand_at
          (C := fun r => .Eseqand (.Eseqand (.Eparen (.Ebinop .One r (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) typeBool T17) _ T17) _ T17)
          rfl hev_s_le45 (b := false) rfl ?_
        refine wp_paren_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17)
          rfl (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl ?_
        refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl (.esr_val _ _) (b := false) rfl ?_
        refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
        refine wp_det (det_val_if (b := false) rfl) hfall_long
set_option maxHeartbeats 900000 in
/-- `TripleG` for the entire fast-loop body `sFastLoopBody`. -/
theorem fastLoopBody_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoop64kValid m₀ a) :
    TripleG (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_generic e ((fun _ _ _ => False))
      (FastLoop64kInv a e m₀) sFastLoopBody
      (FastLoop64kEndInv a e m₀) (FastLoop64kExitInv a e m₀) (FastLoop64kEndInv a e m₀) := by
  intro k N hk _hLbl hC_k t m hInv
  rcases hInv with ⟨rfl, ipRel, mid, hSeq, hip23, hmid64, hL⟩
  have hsrcPos := hValidF.2.1; have houtPos := hValidF.2.2.1
  have hsrc23 := hValidF.2.2.2.1; have hout64 := hValidF.2.2.2.2.1
  have hip_lt : ipRel < a.x.srcBytes.length := by omega
  have hValid := hValidF.1
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let opCur := a.x.dstOff + mid.length
  let iendCur := a.x.srcOff + a.x.srcBytes.length
  let oendCur := a.x.dstOff + outCap a.x
  let fastIend := iendCur - 23
  let fastOend := oendCur - 64
  intro n hn
  -- Steps 0, 1: two `(void)0` asserts
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 2: `seqIp = ip;` (slot 24)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ip0 := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL (x := 1504813980) (by decide) rfl rfl rfl rfl
    hev_ip0 rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 35 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 3: `seqOp = op;` (slot 25)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 1506386844) (by decide) rfl rfl rfl rfl
    hev_op1 rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 35 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 : Lz4Consts m2 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 : BytesIn m2 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
  have hHist2 : BytesIn m2 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
    hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
  have hW2 : Mem.rangePerm m2 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 4: `token = *ip++;` (slot 29, `1463371293`)
  refine wp_det det_seq ?_
  refine step_read_token_fast rfl hL2 hwf2 hbSrc_lt hSrc2 hip_lt hsrcBound rfl
    (tokVar := 1463371293) (by decide) rfl rfl fun m3 m4 hst3 hst4 hL4 => ?_
  have hlink3 := local_store_link hst3
  have hlink4 := local_store_link hst4
  have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
  have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
  have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
  have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
  have hnext3 : m₀.nextblock + 35 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hnext4 : m₀.nextblock + 35 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts3 : Lz4Consts m3 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hConsts4 : Lz4Consts m4 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc3 : BytesIn m3 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hSrc4 : BytesIn m4 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist3 : BytesIn m3 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
    hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hHist4 : BytesIn m4 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
    hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW3 : Mem.rangePerm m3 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  have hW4 : Mem.rangePerm m4 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_skip_seq ?_
  -- Step 5: `ll = token >> 4;` (slot 30, `5461`)
  let tok := a.x.srcBytes[ipRel]'hip_lt
  let ll0 := tok.toNat / 16
  let ipAfterTok := ipRel + 1
  have hll0_lt16 : ll0 < 16 := by have := tok.toNat_lt; dsimp [ll0]; omega
  have hll0_lt32 : ll0 < 2 ^ 32 := Nat.lt_trans hll0_lt16 (by decide)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_tok4 := ev_loc_of_getElem? hL4 (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_shr4 : Cstrategy.EvalSimpleRvalue ge e m4
      (.Ebinop .Oshr (.Evalof (.Evar 1463371293 T0) T0) (.Eval (.Vint (Wrd.repr 32 4)) T17) T0)
      (.Vint (Wrd.repr 32 ll0)) :=
    ev_binop hev_tok4 (.esr_val _ _) (sem_shr4_u32 ge.genvCenv tok m4)
  refine wp_set_loc_at' (C := id) rfl hL4 (x := 5461) (by decide) rfl rfl rfl rfl
    hev_shr4 (semCast_u32_to_u64 _ hll0_lt32 m4) rfl fun m5 hL5_raw hst5 => ?_
  have hlink5 := local_store_link hst5
  have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
  have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hlink5
  have hnext5 : m₀.nextblock + 35 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
  have hConsts5 : Lz4Consts m5 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
  have hSrc5 : BytesIn m5 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
  have hHist5 : BytesIn m5 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
    hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
  have hW5 : Mem.rangePerm m5 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
    hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
  have hL5 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m5
      (((frameFast64k a (some (a.x.srcOff + ipAfterTok)) (some opCur) none none none).set
        22 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
        23 (some (.Vlong (Wrd.repr 64 ll0)))) := by
    refine loc_weaken_vals hL5_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 22 | 23 => exact hv
    | 19 | 20 | 21 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
    | _ + 35 => cases hv
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Shared continuation after step 6 (literals copied, `offset` read, `ip` & `op` updated):
  -- executes step 7 `match = op - offset;` and delegates to `fastAfterOffset_triple`!
  have hafter_offset :
      ∀ (m_ : Mem) (ll ipAfterLL : Nat) (hipOff_margin : ipAfterLL + ll + 2 + 7 ≤ a.x.srcBytes.length),
        DecodeLen a.x.srcBytes ll0 ipAfterTok ll ipAfterLL →
        (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length + 50 ≤ outCap a.x →
        BytesIn m_ a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int)
          (a.x.prefix64k ++ mid ++ (a.x.srcBytes.drop ipAfterLL).take ll) →
        BytesIn m_ a.x.bSrc a.x.srcOff a.x.srcBytes →
        Mem.rangePerm m_ a.x.bDst a.x.dstOff oendCur .Cur .Writable = true →
        Lz4Consts m_ →
        PermsGe (fun _ _ => True) m₀ m_ →
        Mem.Wf m_ →
        m₀.nextblock + 35 ≤ m_.nextblock →
        Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m_
          ((frameFast64k a (some (a.x.srcOff + (ipAfterLL + ll + 2))) (some (a.x.dstOff + (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length)) none (some (readLE16Nat (a.x.srcBytes[ipAfterLL + ll]'(by omega))
                               (a.x.srcBytes[ipAfterLL + ll + 1]'(by omega)))) none).set
            22 (some (.Vint (Wrd.repr 32 tok.toNat)))) →
        Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
          (.State fn_LZ4_decompress_fastloop_generic (dropSeq 7 sFastLoopBody) k e m_) := by
    intro m_ ll ipAfterLL hipOff_margin hdecLL hcur50 hHist_ hSrc_ hW_ hConsts_ hK_ hwf_ hnext_ hL_
    let b0 := a.x.srcBytes[ipAfterLL + ll]'(by omega)
    let b1 := a.x.srcBytes[ipAfterLL + ll + 1]'(by omega)
    let offset := readLE16Nat b0 b1
    have hoff_lt : offset < 65536 := by
      unfold offset readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
    let curLen := (mid ++ (a.x.srcBytes.drop ipAfterLL).take ll).length
    -- Step 7: `match = op - offset;` (slot 21, `1362219670`)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_op_ := ev_loc_of_getElem? hL_ (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_off_ := ev_loc_of_getElem? hL_ (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hsub_match : semBinaryOperation ge.genvCenv .Osub
        (.Vptr a.x.bDst (Ptrofs.repr (a.x.dstOff + curLen))) T3 (.Vlong (Wrd.repr 64 offset)) T8 m_ =
        some (.Vptr a.x.bDst (Ptrofs.repr ((a.x.dstOff + curLen - offset : Nat) : Int))) := by
      have h := semSub_T3_u64 ge.genvCenv (b := a.x.bDst) (s := ((a.x.dstOff + curLen : Nat) : Int))
        (u := offset) (by omega) m_
      have heq : ((a.x.dstOff + curLen : Nat) : Int) - (offset : Int) =
          ((a.x.dstOff + curLen - offset : Nat) : Int) := by omega
      rwa [heq] at h
    refine wp_set_loc_at' (C := id) rfl hL_ (x := 1362219670) (by decide) rfl rfl rfl rfl
      (ev_binop hev_op_ hev_off_ hsub_match) rfl rfl fun m_o hL_o_raw hst_o => ?_
    have hlink_o := local_store_link hst_o
    have hwf_o : Mem.Wf m_o := Mem.wf_store_of_success hwf_ hst_o
    have hK_o : PermsGe (fun _ _ => True) m₀ m_o := pk_link hK_ hlink_o
    have hnext_o : m₀.nextblock + 35 ≤ m_o.nextblock := Nat.le_trans hnext_ hlink_o.unch.nextblock
    have hConsts_o : Lz4Consts m_o :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts_ (Nat.le_trans (Nat.le_add_right _ _) hnext_) hst_o
    have hSrc_o : BytesIn m_o a.x.bSrc a.x.srcOff a.x.srcBytes := hlink_o.bytesIn hwf_ hSrc_ fun _ _ _ => hbSrc_lt
    have hHist_o : BytesIn m_o a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int)
        (a.x.prefix64k ++ mid ++ (a.x.srcBytes.drop ipAfterLL).take ll) :=
      hlink_o.bytesIn hwf_ hHist_ fun _ _ _ => hbDst_lt
    have hW_o : Mem.rangePerm m_o a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink_o.rangePerm hwf_ hW_ fun _ _ _ => trivial
    have hL_o' : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m_o
        ((frameFast64k a (some (a.x.srcOff + (ipAfterLL + ll + 2))) (some (a.x.dstOff + curLen)) (some (a.x.dstOff + curLen - offset)) (some offset) none).set
          22 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
      refine loc_weaken_vals hL_o_raw rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 22 | 24 | 26 => exact hv
      | 19 | 20 | 21 | 23 | 25 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
      | _ + 35 => cases hv
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    exact fastAfterOffset_triple S hS hC a e m₀ hValidF hsrcPos houtPos hsrc23 hout64
      hip_lt (by rw [List.getElem?_eq_getElem hip_lt]) hdecLL hipOff_margin
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
      hcur50 hsteps hk hC_k hHist_o hSrc_o hW_o hConsts_o hK_o hwf_o hnext_o hL_o' n hn
  -- Step 6: `if (unlikely(ll == 15)) { ... } else { LZ4_memcpy(op, ip, 16); offset = LZ4_readLE16(ip + ll); ip += ll + 2; op += ll; }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ip5 := ev_loc_of_getElem? hL5 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ll5 := ev_loc_of_getElem? hL5 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_ll_eq15 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .One (.Ebinop .Oeq (.Evalof (.Evar 5461 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (ll0 = 15))) :=
    ev_binop (ev_binop hev_ll5 hev_15 (sem_u64_eq_u32 ge.genvCenv (a := ll0) (u := 15) (by omega) (by decide) m5))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m5)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ll_eq15) ?_
  cases hll_case : decide (ll0 = 15) with
  | false =>
    have hll_lt15 : ll0 < 15 := by have : ll0 ≠ 15 := of_decide_eq_false hll_case; omega
    refine wp_det (det_val_if (b := false) rfl) ?_
    -- `LZ4_memcpy(op, ip, 16); offset = LZ4_readLE16(ip + ll); ip += ll + 2; op += ll;`
    let copy16 := (a.x.srcBytes.drop ipAfterTok).take 16
    have hcopy16_len : copy16.length = 16 := by simp [copy16]; omega
    have hcopy16_in : BytesIn m5 a.x.bSrc ((a.x.srcOff + ipAfterTok : Nat) : Int) copy16 := by
      have hw := bytesIn_window hSrc5 ipAfterTok 16 (by omega)
      have hoff : (a.x.srcOff : Int) + (ipAfterTok : Int) = ((a.x.srcOff + ipAfterTok : Nat) : Int) := by omega
      rwa [hoff] at hw
    refine wp_det det_seq (wp_det det_do ?_)
    csp_call (memcpy_ok S hC)
    refine ⟨⟨a.x.bDst, opCur, a.x.bSrc, a.x.srcOff + ipAfterTok, copy16⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hcopy16_len]; step_val, hcopy16_in,
        rangePerm_sub hW5 (by omega) (by rw [hcopy16_len]; omega),
        weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega),
        weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega),
        ?_, by rw [hcopy16_len]; omega, by rw [hcopy16_len]; omega⟩
      rcases hdisj hsrcPos houtPos with hne | hle | hge
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by rw [hcopy16_len]; omega))
      · exact Or.inr (Or.inr (by rw [hcopy16_len]; omega))
    · intro t6 v6 m6 hpost6 _
      apply wp_mem_wf; intro hwf6
      dsimp only [memcpySpec] at hpost6
      rcases hpost6 with ⟨rfl, -, hcop16, hmod6⟩
      rw [hcopy16_len] at hmod6
      have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hmod6
      have hnext6 : m₀.nextblock + 35 ≤ m6.nextblock := Nat.le_trans hnext5 hmod6.unch.nextblock
      have hL6 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m6 _ :=
        (loc_modifies hL5 hmod6.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
          fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
      have hConsts6 : Lz4Consts m6 := consts_of_modif_dst hwf5 hConsts5 hmod6 hbInc hbDec hbRvl
      have hSrc6 : BytesIn m6 a.x.bSrc a.x.srcOff a.x.srcBytes :=
        hmod6.bytesIn hwf5 hSrc5 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
          rcases hdisj hsrcPos houtPos with hne | hle | hge
          · exact hne hb
          · omega
          · omega
      have hHistPrev6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
        hmod6.bytesIn hwf5 hHist5 fun i h1 h2 ⟨_, hlo, _⟩ => by
          simp only [List.length_append, hpre_len] at h2; omega
      let lits := (a.x.srcBytes.drop ipAfterTok).take ll0
      have hlits_len : lits.length = ll0 := by simp [lits]; omega
      have hlits_in6 : BytesIn m6 a.x.bDst opCur lits := by
        have htk := bytesIn_window hcop16 0 ll0 (by rw [hcopy16_len]; omega)
        have heq : (copy16.drop 0).take ll0 = lits := by
          simp only [List.drop_zero, copy16, lits, List.take_take, Nat.min_eq_left (by omega : ll0 ≤ 16)]
        rw [heq] at htk
        have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
        rwa [h0] at htk
      have hHist6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) := by
        simpa [List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev6 hlits_in6
      have hW6 : Mem.rangePerm m6 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
        hmod6.rangePerm hwf5 hW5 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- `offset = LZ4_readLE16(ip + ll);`
      let b0 := a.x.srcBytes[ipAfterTok + ll0]'(by omega)
      let b1 := a.x.srcBytes[ipAfterTok + ll0 + 1]'(by omega)
      let off6 := readLE16Nat b0 b1
      have hoff6_lt : off6 < 65536 := by
        unfold off6 readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
      have h2_in6 : BytesIn m6 a.x.bSrc ((a.x.srcOff + (ipAfterTok + ll0) : Nat) : Int) [b0, b1] := by
        have hw := bytesIn_window hSrc6 (ipAfterTok + ll0) 2 (by omega)
        have heq : (a.x.srcBytes.drop (ipAfterTok + ll0)).take 2 = [b0, b1] := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            rcases (by simp at hi2; omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp [b0]
            · simp [b1]
        rw [heq] at hw
        have hoff : (a.x.srcOff : Int) + ((ipAfterTok + ll0 : Nat) : Int) =
            ((a.x.srcOff + (ipAfterTok + ll0) : Nat) : Int) := by omega
        rwa [hoff] at hw
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_ip6 := ev_loc_of_getElem? hL6 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ll6 := ev_loc_of_getElem? hL6 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ip_ll : Cstrategy.EvalSimpleRvalue ge e m6
          (.Ebinop .Oadd (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 5461 T8) T8) T3)
          (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterTok + ll0)))) := by
        refine ev_binop hev_ip6 hev_ll6 ?_
        have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + ipAfterTok : Nat) : Int))
          (u := ll0) (by omega) m6
        have heq : ((a.x.srcOff + ipAfterTok : Nat) : Int) + (ll0 : Int) =
            ((a.x.srcOff + (ipAfterTok + ll0) : Nat) : Int) := by omega
        rwa [heq] at h
      csp_call (LZ4_readLE16_ok S hS hC)
      refine ⟨⟨a.x.bSrc, a.x.srcOff + (ipAfterTok + ll0), b0, b1⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, h2_in6, by omega⟩
      · intro t7 v7 m7 hpost7 _
        apply wp_mem_wf; intro hwf7
        dsimp only [read16Spec] at hpost7
        rcases hpost7 with ⟨rfl, rfl, hpure7⟩
        have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hpure7
        have hnext7 : m₀.nextblock + 35 ≤ m7.nextblock := Nat.le_trans hnext6 hpure7.unch.nextblock
        have hL7 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m7 _ :=
          loc_pure hL6 hpure7
        have hConsts7 : Lz4Consts m7 := by
          obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
          refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
          · exact load_unchanged hpure7.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts6.inc32 i hi)
          · exact load_unchanged hpure7.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts6.dec64 i hi)
          · exact load_unchanged hpure7.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) hConsts6.rvlErr
        have hSrc7 : BytesIn m7 a.x.bSrc a.x.srcOff a.x.srcBytes := hpure7.bytesIn hwf6 hSrc6 fun _ _ _ => trivial
        have hHist7 : BytesIn m7 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
          hpure7.bytesIn hwf6 hHist6 fun _ _ _ => trivial
        have hW7 : Mem.rangePerm m7 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hpure7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        refine wp_set_loc_at' (C := id) rfl hL7 (x := 100100273112) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) (semCast_u16_to_u64 off6 hoff6_lt m7) rfl fun m8 hL8 hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
        have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
        have hnext8 : m₀.nextblock + 35 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
        have hConsts8 : Lz4Consts m8 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
        have hSrc8 : BytesIn m8 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
        have hHist8 : BytesIn m8 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
          hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
        have hW8 : Mem.rangePerm m8 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink8.rangePerm hwf7 hW7 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `ip += ll + 2;`
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ll8 := ev_loc_of_getElem? hL8 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ll_p2 : Cstrategy.EvalSimpleRvalue ge e m8
            (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 2)) T17) T8)
            (.Vlong (Wrd.repr 64 (ll0 + 2))) :=
          ev_binop hev_ll8 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := ll0) (k := 2) (by omega) (by omega) m8)
        have hadd_ip8 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterTok))) T3 (.Vlong (Wrd.repr 64 (ll0 + 2))) T8 m8 =
            some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterTok + ll0 + 2)))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + ipAfterTok : Nat) : Int))
            (u := ll0 + 2) (by omega) m8
          have heq : ((a.x.srcOff + ipAfterTok : Nat) : Int) + ((ll0 + 2 : Nat) : Int) =
              ((a.x.srcOff + (ipAfterTok + ll0 + 2) : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL8 (x := 5714) (by decide) rfl rfl rfl rfl rfl
          hev_ll_p2 hadd_ip8 rfl fun m9 hL9 hst9 => ?_
        have hlink9 := local_store_link hst9
        have hwf9 : Mem.Wf m9 := Mem.wf_store_of_success hwf8 hst9
        have hK9 : PermsGe (fun _ _ => True) m₀ m9 := pk_link hK8 hlink9
        have hnext9 : m₀.nextblock + 35 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
        have hConsts9 : Lz4Consts m9 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
        have hSrc9 : BytesIn m9 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
        have hHist9 : BytesIn m9 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
          hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
        have hW9 : Mem.rangePerm m9 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `op += ll;`
        refine wp_det det_do ?_
        have hev_ll9 := ev_loc_of_getElem? hL9 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_op9 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll0)) T8 m9 =
            some (.Vptr a.x.bDst (Ptrofs.repr (opCur + ll0))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := ll0) (by omega) m9
          have heq : (opCur : Int) + (ll0 : Int) = ((opCur + ll0 : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL9 (x := 5720) (by decide) rfl rfl rfl rfl rfl
          hev_ll9 hadd_op9 rfl fun m10 hL10_raw hst10 => ?_
        have hlink10 := local_store_link hst10
        have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9 hst10
        have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9 hlink10
        have hnext10 : m₀.nextblock + 35 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
        have hConsts10 : Lz4Consts m10 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
        have hSrc10 : BytesIn m10 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
        have hHist10 : BytesIn m10 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
          hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
        have hW10 : Mem.rangePerm m10 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        have hop10_eq : opCur + ll0 = a.x.dstOff + (mid ++ lits).length := by
          simp [opCur, hlits_len]; omega
        have hL10 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m10
            ((frameFast64k a (some (a.x.srcOff + (ipAfterTok + ll0 + 2))) (some (a.x.dstOff + (mid ++ lits).length)) none (some off6) none).set
              22 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
          refine loc_weaken_vals hL10_raw rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 22 | 24 => exact hv
          | 18 =>
            have hv' : v = .Vptr a.x.bDst (Ptrofs.repr (opCur + ll0)) := by
              have := Option.some.inj (Option.some.inj hv); rw [← hop10_eq] at this; exact this.symm
            subst hv'; rfl
          | 19 | 20 | 21 | 23 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
          | _ + 35 => cases hv
        have hdecLL : DecodeLen a.x.srcBytes ll0 ipAfterTok ll0 ipAfterTok := by
          unfold DecodeLen; simp [hll_lt15]
        exact hafter_offset m10 ll0 ipAfterTok (by omega) hdecLL
          (by rw [List.length_append, show ((a.x.srcBytes.drop ipAfterTok).take ll0).length = ll0 from hlits_len]; omega)
          hHist10 hSrc10 hW10 hConsts10 hK10 hwf10 hnext10 hL10
  | true =>
    have hll15 : ll0 = 15 := of_decide_eq_true hll_case
    refine wp_det (det_val_if (b := true) rfl) ?_
    -- 1. `tokenPos = ip - 1;` (slot 31, `406324696925725`)
    refine wp_det det_seq (wp_det det_do ?_)
    have hsub_tp : semBinaryOperation ge.genvCenv .Osub
        (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterTok))) T3 (.Vint (Wrd.repr 32 1)) T17 m5 =
        some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))) := by
      have h := semSub_T3_int ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + ipAfterTok : Nat) : Int))
        (d := 1) ⟨by omega, by omega⟩ m5
      have heq : ((a.x.srcOff + ipAfterTok : Nat) : Int) - 1 = ((a.x.srcOff + ipRel : Nat) : Int) := by omega
      rwa [heq] at h
    refine wp_set_loc_at' (C := id) rfl hL5 (x := 406324696925725) (by decide) rfl rfl rfl rfl
      (ev_binop hev_ip5 (.esr_val _ _) hsub_tp) rfl rfl fun m6 hL6 hst6 => ?_
    have hlink6 := local_store_link hst6
    have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
    have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
    have hnext6 : m₀.nextblock + 35 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
    have hConsts6 : Lz4Consts m6 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
    have hSrc6 : BytesIn m6 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
    have hHist6 : BytesIn m6 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
      hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
    have hW6 : Mem.rangePerm m6 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
      hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- 2. `addl = read_variable_length(&ip, iend - 15);` (slot 32, `22336330`)
    refine wp_det det_seq (wp_det det_do ?_)
    obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc_fast hL6 rfl
    let ilim := iendCur - 15
    let rvlSlice := (a.x.srcBytes.drop ipAfterTok).take (ilim - (a.x.srcOff + ipAfterTok))
    have hrvl_len : rvlSlice.length = ilim - (a.x.srcOff + ipAfterTok) := by
      simp only [rvlSlice, List.length_take, List.length_drop]; omega
    have hrvl_in : BytesIn m6 a.x.bSrc ((a.x.srcOff + ipAfterTok : Nat) : Int) rvlSlice := by
      have hw := bytesIn_window hSrc6 ipAfterTok (ilim - (a.x.srcOff + ipAfterTok)) (by omega)
      have hoff : (a.x.srcOff : Int) + (ipAfterTok : Int) = ((a.x.srcOff + ipAfterTok : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hw_ip6 : Mem.weakValidPointer m6 a.x.bSrc (a.x.srcOff + ipAfterTok) = true :=
      weakValid_of_bytesIn hSrc6 (by omega) (by omega) (by omega)
    have hw_ilim6 : Mem.weakValidPointer m6 a.x.bSrc ilim = true :=
      weakValid_of_bytesIn hSrc6 (by omega) (by omega) (by omega)
    have hrvl_blk_ne : m₀.nextblock + 17 ≠ rvl_error_blk := by
      obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
    have hrvl_src_ne : m₀.nextblock + 17 ≠ a.x.bSrc := by bomega
    have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
      rw [hrvl_len]; have hsz := (hsrc_valid hsrcPos).1; unfold rvlErrorVal; omega
    csp_call (read_variable_length_ok S hS)
    refine ⟨⟨m₀.nextblock + 17, 0, a.x.bSrc, a.x.srcOff + ipAfterTok, ilim, rvlSlice⟩, ?_, ?_⟩
    · spec_open
      refine ⟨?_, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts6.rvlErr, hrvl_in, hrvl_len,
        hw_ip6, hw_ilim6, by omega, by omega, by omega, hrvl_bound⟩
      dsimp only [ilim]
      have hidx11 : idx fn_LZ4_decompress_fastloop_generic 5714 = 17 := rfl
      have h15_pt : (Ptrofs.repr (sizeof (ctx S hS).ge.genvCenv T2)).mul
          (ptrofsOfInt .Unsigned (((Wrd.repr 32 1).shl (Wrd.repr 32 (8 - 4))).sub (Wrd.repr 32 1))) =
          Ptrofs.repr 15 := rfl
      have hsub15 : (Ptrofs.repr (iendCur : Int)).sub (Ptrofs.repr 15) =
          Ptrofs.repr ((iendCur - 15 : Nat) : Int) := by
        simp only [Ptrofs.sub, Ptrofs.repr, sub_repr]
        congr 1; omega
      rw [hidx11, h15_pt, hsub15]; rfl
    · intro t7 v7 m7 hpost7 _
      apply wp_mem_wf; intro hwf7
      dsimp only [readVarLenSpecC] at hpost7
      rcases hpost7 with ⟨rfl, hmod7, hres7⟩
      have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hmod7
      have hnext7 : m₀.nextblock + 35 ≤ m7.nextblock := Nat.le_trans hnext6 hmod7.unch.nextblock
      have hConsts7 : Lz4Consts m7 := by
        obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
        refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
        · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts6.inc32 i hi)
        · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts6.dec64 i hi)
        · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts6.rvlErr
      have hSrc7 : BytesIn m7 a.x.bSrc a.x.srcOff a.x.srcBytes :=
        hmod7.bytesIn hwf6 hSrc6 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hHist7 : BytesIn m7 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
        hmod7.bytesIn hwf6 hHist6 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hW7 : Mem.rangePerm m7 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
        hmod7.rangePerm hwf6 hW6 fun _ _ _ => trivial
      cases hrvl_spec : readVarLenSpec rvlSlice with
      | none =>
        rw [hrvl_spec] at hres7
        rcases hres7 with ⟨rfl, hip_ld7⟩
        have hip_ld7' : Mem.load .Mptr m7 (m₀.nextblock + 17) 0 =
            some (.Vptr a.x.bSrc (Ptrofs.repr ((max (a.x.srcOff + ipAfterTok) ilim : Nat) : Int))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld7
          have hm : max ((a.x.srcOff : Int) + (ipAfterTok : Int)) (ilim : Int) =
              ((max (a.x.srcOff + ipAfterTok) ilim : Nat) : Int) := by omega
          rw [← hm]; exact hip_ld7
        have hL7 := loc_of_rvl_ip_fast hL6 hmod7 hip_ld7'
        refine wp_set_loc_at' (C := id) rfl hL7 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m8 hL8 hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
        have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
        have hnext8 : m₀.nextblock + 35 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
        have hConsts8 : Lz4Consts m8 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a := ev_loc_of_getElem? hL8 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m8
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL8 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m8 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts8.rvlErr)
        have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m8
            (.Ebinop .Oeq (.Evalof (.Evar 22336330 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool true) := by
          have h := sem_u64_eq ge.genvCenv (a := rvlErrorVal) (b := rvlErrorVal)
            (by unfold rvlErrorVal; omega) (by unfold rvlErrorVal; omega) m8
          simpa using ev_binop hev_a hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact fast_ret_outputError (by simpa [callCont] using hk) hL8 rfl hK8
      | some p =>
        rcases p with ⟨addl, consumed⟩
        rw [hrvl_spec] at hres7
        rcases hres7 with ⟨rfl, hip_ld7⟩
        obtain ⟨hc1, hcle, haddl_lt⟩ := readVarLenSpec_bounds hrvl_spec
        have hipLL_le : ipAfterTok + consumed ≤ a.x.srcBytes.length := by rw [hrvl_len] at hcle; omega
        have haddl_bound : addl < rvlErrorVal := by rw [hrvl_len] at hcle; omega
        let ll := ll0 + addl
        let ipAfterLL := ipAfterTok + consumed
        have hll_small : ll + 64 < 2 ^ 64 := by
          have hsz := (hsrc_valid hsrcPos).1; rw [hrvl_len] at hcle; omega
        have hip_ld7' : Mem.load .Mptr m7 (m₀.nextblock + 17) 0 =
            some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterLL))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld7
          simpa [ipAfterLL, Int.add_assoc] using hip_ld7
        have hL7 := loc_of_rvl_ip_fast hL6 hmod7 hip_ld7'
        refine wp_set_loc_at' (C := id) rfl hL7 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m8 hL8 hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
        have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
        have hnext8 : m₀.nextblock + 35 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
        have hConsts8 : Lz4Consts m8 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
        have hSrc8 : BytesIn m8 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
        have hHist8 : BytesIn m8 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
          hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
        have hW8 : Mem.rangePerm m8 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink8.rangePerm hwf7 hW7 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl == rvl_error)` -> false
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a := ev_loc_of_getElem? hL8 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m8
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL8 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m8 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts8.rvlErr)
        have hev_ne_err : Cstrategy.EvalSimpleRvalue ge e m8
            (.Ebinop .Oeq (.Evalof (.Evar 22336330 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool false) := by
          have h := sem_u64_eq ge.genvCenv (a := addl) (b := rvlErrorVal)
            (by unfold rvlErrorVal at haddl_bound; omega) (by unfold rvlErrorVal; omega) m8
          have hne : decide (addl = rvlErrorVal) = false := by simp; omega
          rw [hne] at h
          exact ev_binop hev_a hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ne_err) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `ll += addl;` (slot 29, `5461`)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_a2 := ev_loc_of_getElem? hL8 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_assignop_loc_at' (C := id) rfl hL8 (x := 5461) (by decide) rfl rfl rfl rfl rfl
          hev_a2 (sem_u64_add ge.genvCenv m8) rfl fun m9 hL9_raw hst9 => ?_
        have hlink9 := local_store_link hst9
        have hwf9 : Mem.Wf m9 := Mem.wf_store_of_success hwf8 hst9
        have hK9 : PermsGe (fun _ _ => True) m₀ m9 := pk_link hK8 hlink9
        have hnext9 : m₀.nextblock + 35 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
        have hConsts9 : Lz4Consts m9 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
        have hSrc9 : BytesIn m9 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
        have hHist9 : BytesIn m9 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
          hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
        have hW9 : Mem.rangePerm m9 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
          hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
        have hL9 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m9
            ((((frameFast64k a (some (a.x.srcOff + ipAfterLL)) (some opCur) none none none).set
              22 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
              23 (some (.Vlong (Wrd.repr 64 ll)))).set
              28 (some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipRel))))) := by
          refine loc_weaken_vals hL9_raw rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 22 | 23 | 28 => exact hv
          | 19 | 20 | 21 | 24 | 25 | 26 | 27 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
          | _ + 35 => cases hv
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Shared `ip = tokenPos; break;` proof when too close to end for `wildCopy64`!
        have hbreak_tp :
            ∀ s_rest : Statement,
            Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
              (.State fn_LZ4_decompress_fastloop_generic
                (.Ssequence
                  (.Sdo (.Eassign (.Evar 5714 T3) (.Evalof (.Evar 406324696925725 T3) T3) T3))
                  .Sbreak)
                (.Kseq s_rest (.Kseq (dropSeq 7 sFastLoopBody) k)) e m9) := by
          intro s_rest
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_tp := ev_loc_of_getElem? hL9 (x := 406324696925725) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          refine wp_set_loc_at' (C := id) rfl hL9 (x := 5714) (by decide) rfl rfl rfl rfl
            hev_tp rfl rfl fun m10 hL10 hst10 => ?_
          have hlink10 := local_store_link hst10
          have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9 hst10
          have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9 hlink10
          have hnext10 : m₀.nextblock + 35 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
          have hConsts10 : Lz4Consts m10 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
          have hSrc10 : BytesIn m10 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
          have hHist10 : BytesIn m10 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
            hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
          have hW10 : Mem.rangePerm m10 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
            hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_break_seq (wp_det det_break_seq ?_)))
          have hL_safe : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m10
              (frameFast64k a (some (a.x.srcOff + ipRel)) (some opCur) none none none) := by
            refine loc_weaken_vals hL10 rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exact hv
            | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
            | _ + 35 => cases hv
          exact hC_k.brk E0 m10 ⟨rfl, ipRel, mid,
            ⟨by omega, hmid_le, hsteps, hHist10, hSrc10, hW10, hConsts10, hK10, hwf10, hnext10⟩,
            hip_lt, hL_safe⟩ n hn
        -- `if ((ll + 64 > (size_t)(oend - op)) || (ll + 64 > (size_t)(iend - ip))) { ip = tokenPos; break; }`
        refine wp_det det_seq (wp_det det_if ?_)
        let remOut := outCap a.x - mid.length
        let remIn := a.x.srcBytes.length - ipAfterLL
        have hremOut_eq : (oendCur : Int) - (opCur : Int) = (remOut : Int) := by omega
        have hremIn_eq : (iendCur : Int) - ((a.x.srcOff : Int) + (ipAfterLL : Int)) = (remIn : Int) := by omega
        have hev_ll9 := ev_loc_of_getElem? hL9 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_oend9 := ev_loc_of_getElem? hL9 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_op9 := ev_loc_of_getElem? hL9 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_iend9 := ev_loc_of_getElem? hL9 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ip9 := ev_loc_of_getElem? hL9 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_remOut9 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
            (.Vlong (Wrd.repr 64 remOut)) := by
          have hsub := semSub_T3 ge.genvCenv m9 a.x.bDst oendCur opCur
          rw [hremOut_eq] at hsub; exact ev_cast (ev_binop hev_oend9 hev_op9 hsub) rfl
        have hev_remIn9 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
            (.Vlong (Wrd.repr 64 remIn)) := by
          have hsub := semSub_T3 ge.genvCenv m9 a.x.bSrc iendCur ((a.x.srcOff : Int) + (ipAfterLL : Int))
          rw [hremIn_eq] at hsub; exact ev_cast (ev_binop hev_iend9 hev_ip9 hsub) rfl
        have hev_c1 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (remOut < ll + 64))) :=
          ev_binop (ev_binop hev_ll9 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := ll) (k := 64) (by omega) (by omega) m9))
            hev_remOut9 (semGt_u64 ge.genvCenv (by omega) (by omega) m9)
        have hev_c2 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (remIn < ll + 64))) :=
          ev_binop (ev_binop hev_ll9 (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := ll) (k := 64) (by omega) (by omega) m9))
            hev_remIn9 (semGt_u64 ge.genvCenv (by omega) (by omega) m9)
        by_cases hc1 : remOut < ll + 64
        · rw [show decide (remOut < ll + 64) = true by simp [hc1]] at hev_c1
          refine wp_seqor_at (C := id) rfl hev_c1 (b := true) rfl ?_
          refine wp_det (det_val_if (b := true) rfl) (hbreak_tp _)
        · rw [show decide (remOut < ll + 64) = false by simp [hc1]] at hev_c1
          refine wp_seqor_at (C := id) rfl hev_c1 (b := false) rfl ?_
          by_cases hc2 : remIn < ll + 64
          · rw [show decide (remIn < ll + 64) = true by simp [hc2]] at hev_c2
            refine wp_paren_at (C := id) rfl hev_c2 rfl ?_
            refine wp_det (det_val_if (b := true) rfl) (hbreak_tp _)
          · -- Enough room for `LZ4_wildCopy64`: `ll + 64 ≤ remOut` AND `ll + 64 ≤ remIn`!
            have hll64_out : ll + 64 ≤ remOut := Nat.le_of_not_lt hc1
            have hll64_in : ll + 64 ≤ remIn := Nat.le_of_not_lt hc2
            rw [show decide (remIn < ll + 64) = false by simp [hc2]] at hev_c2
            refine wp_paren_at (C := id) rfl hev_c2 rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
            -- `cpy = op + ll;` (slot 30, `403020`)
            refine wp_det det_seq (wp_det det_do ?_)
            let opAfterLit := opCur + ll
            have hadd_cpy : semBinaryOperation ge.genvCenv .Oadd
                (.Vptr a.x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll)) T8 m9 =
                some (.Vptr a.x.bDst (Ptrofs.repr opAfterLit)) := by
              have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bDst) (s := opCur) (u := ll) (by omega) m9
              have heq : (opCur : Int) + (ll : Int) = (opAfterLit : Int) := by omega
              rwa [heq] at h
            refine wp_set_loc_at' (C := id) rfl hL9 (x := 403020) (by decide) rfl rfl rfl rfl
              (ev_binop hev_op9 hev_ll9 hadd_cpy) rfl rfl fun m10 hL10 hst10 => ?_
            have hlink10 := local_store_link hst10
            have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9 hst10
            have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9 hlink10
            have hnext10 : m₀.nextblock + 35 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
            have hConsts10 : Lz4Consts m10 :=
              consts_of_local_store hL.wf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
            have hSrc10 : BytesIn m10 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
            have hHist10 : BytesIn m10 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
              hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
            have hW10 : Mem.rangePerm m10 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
              hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            -- `LZ4_wildCopy64(op, ip, cpy);`
            let wcLen := wildCopyLen 64 opCur opAfterLit
            obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 64 (by decide) opCur ll
            have hwc_ge' : ll ≤ wcLen := hwc_ge
            have hwc_le' : wcLen ≤ ll + 64 := hwc_le
            let wcBytes := (a.x.srcBytes.drop ipAfterLL).take wcLen
            have hwc_len : wcBytes.length = wcLen := by simp [wcBytes]; omega
            have hwc_in : BytesIn m10 a.x.bSrc ((a.x.srcOff + ipAfterLL : Nat) : Int) wcBytes := by
              have hw := bytesIn_window hSrc10 ipAfterLL wcLen (by omega)
              have hoff : (a.x.srcOff : Int) + (ipAfterLL : Int) = ((a.x.srcOff + ipAfterLL : Nat) : Int) := by omega
              rwa [hoff] at hw
            refine wp_det det_seq (wp_det det_do ?_)
            csp_call (LZ4_wildCopy64_disjoint_ok S hS hC)
            refine ⟨⟨a.x.bDst, opCur, a.x.bSrc, a.x.srcOff + ipAfterLL, opAfterLit, wcBytes⟩, ?_, ?_⟩
            · spec_open
              refine ⟨rfl, hwc_len, hwc_in,
                rangePerm_sub hW10 (by omega) (by rw [hwc_len]; omega),
                weakValid_of_rangePerm_le hW10 (by omega) (by omega) (by omega),
                ?_, by rw [hwc_len]; omega, by rw [hwc_len]; omega, by omega⟩
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact Or.inl hne
              · exact Or.inr (Or.inl (by rw [hwc_len]; omega))
              · exact Or.inr (Or.inr (by rw [hwc_len]; omega))
            · intro t11 v11 m11 hpost11 _
              apply wp_mem_wf; intro hwf11
              dsimp only [wildCopyDisjointSpec] at hpost11
              rcases hpost11 with ⟨rfl, -, hcop_wc, hmod11⟩
              rw [hwc_len] at hmod11
              have hK11 : PermsGe (fun _ _ => True) m₀ m11 := pk_link hK10 hmod11
              have hnext11 : m₀.nextblock + 35 ≤ m11.nextblock := Nat.le_trans hnext10 hmod11.unch.nextblock
              have hL11 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m11 _ :=
                (loc_modifies hL10 hmod11.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
                  fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
              have hConsts11 : Lz4Consts m11 := consts_of_modif_dst hwf10 hConsts10 hmod11 hbInc hbDec hbRvl
              have hSrc11 : BytesIn m11 a.x.bSrc a.x.srcOff a.x.srcBytes :=
                hmod11.bytesIn hwf10 hSrc10 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
                  rcases hdisj hsrcPos houtPos with hne | hle | hge
                  · exact hne hb
                  · omega
                  · omega
              have hHistPrev11 : BytesIn m11 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid) :=
                hmod11.bytesIn hwf10 hHist10 fun i h1 h2 ⟨_, hlo, _⟩ => by
                  simp only [List.length_append, hpre_len] at h2; omega
              let lits := (a.x.srcBytes.drop ipAfterLL).take ll
              have hlits_len : lits.length = ll := by simp [lits]; omega
              have hlits_in11 : BytesIn m11 a.x.bDst opCur lits := by
                have htk := bytesIn_window hcop_wc 0 ll (by rw [hwc_len]; omega)
                have heq : (wcBytes.drop 0).take ll = lits := by
                  simp only [List.drop_zero, wcBytes, lits, List.take_take, Nat.min_eq_left hwc_ge']
                rw [heq] at htk
                have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
                rwa [h0] at htk
              have hHist11 : BytesIn m11 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) := by
                simpa [List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev11 hlits_in11
              have hW11 : Mem.rangePerm m11 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                hmod11.rangePerm hwf10 hW10 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `ip += ll;`
              refine wp_det det_seq (wp_det det_do ?_)
              have hev_ll11 := ev_loc_of_getElem? hL11 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
              have hadd_ip11 : semBinaryOperation ge.genvCenv .Oadd
                  (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + ipAfterLL))) T3 (.Vlong (Wrd.repr 64 ll)) T8 m11 =
                  some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + ll)))) := by
                have h := semAdd_T3_u64 ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + ipAfterLL : Nat) : Int))
                  (u := ll) (by omega) m11
                have heq : ((a.x.srcOff + ipAfterLL : Nat) : Int) + (ll : Int) =
                    ((a.x.srcOff + (ipAfterLL + ll) : Nat) : Int) := by omega
                rwa [heq] at h
              refine wp_assignop_loc_at' (C := id) rfl hL11 (x := 5714) (by decide) rfl rfl rfl rfl rfl
                hev_ll11 hadd_ip11 rfl fun m12 hL12 hst12 => ?_
              have hlink12 := local_store_link hst12
              have hwf12 : Mem.Wf m12 := Mem.wf_store_of_success hwf11 hst12
              have hK12 : PermsGe (fun _ _ => True) m₀ m12 := pk_link hK11 hlink12
              have hnext12 : m₀.nextblock + 35 ≤ m12.nextblock := Nat.le_trans hnext11 hlink12.unch.nextblock
              have hConsts12 : Lz4Consts m12 :=
                consts_of_local_store hL.wf₀ hConsts0 hConsts11 (Nat.le_trans (Nat.le_add_right _ _) hnext11) hst12
              have hSrc12 : BytesIn m12 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink12.bytesIn hwf11 hSrc11 fun _ _ _ => hbSrc_lt
              have hHist12 : BytesIn m12 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
                hlink12.bytesIn hwf11 hHist11 fun _ _ _ => hbDst_lt
              have hW12 : Mem.rangePerm m12 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                hlink12.rangePerm hwf11 hW11 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `op = cpy;`
              refine wp_det det_seq (wp_det det_do ?_)
              have hev_cpy12 := ev_loc_of_getElem? hL12 (x := 403020) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
              refine wp_set_loc_at' (C := id) rfl hL12 (x := 5720) (by decide) rfl rfl rfl rfl
                hev_cpy12 rfl rfl fun m13 hL13 hst13 => ?_
              have hlink13 := local_store_link hst13
              have hwf13 : Mem.Wf m13 := Mem.wf_store_of_success hwf12 hst13
              have hK13 : PermsGe (fun _ _ => True) m₀ m13 := pk_link hK12 hlink13
              have hnext13 : m₀.nextblock + 35 ≤ m13.nextblock := Nat.le_trans hnext12 hlink13.unch.nextblock
              have hConsts13 : Lz4Consts m13 :=
                consts_of_local_store hL.wf₀ hConsts0 hConsts12 (Nat.le_trans (Nat.le_add_right _ _) hnext12) hst13
              have hSrc13 : BytesIn m13 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink13.bytesIn hwf12 hSrc12 fun _ _ _ => hbSrc_lt
              have hHist13 : BytesIn m13 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
                hlink13.bytesIn hwf12 hHist12 fun _ _ _ => hbDst_lt
              have hW13 : Mem.rangePerm m13 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                hlink13.rangePerm hwf12 hW12 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `offset = LZ4_readLE16(ip);`
              let b0 := a.x.srcBytes[ipAfterLL + ll]'(by omega)
              let b1 := a.x.srcBytes[ipAfterLL + ll + 1]'(by omega)
              let off13 := readLE16Nat b0 b1
              have hoff13_lt : off13 < 65536 := by
                unfold off13 readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
              have h2_in13 : BytesIn m13 a.x.bSrc ((a.x.srcOff + (ipAfterLL + ll) : Nat) : Int) [b0, b1] := by
                have hw := bytesIn_window hSrc13 (ipAfterLL + ll) 2 (by omega)
                have heq : (a.x.srcBytes.drop (ipAfterLL + ll)).take 2 = [b0, b1] := by
                  apply List.ext_getElem
                  · simp; omega
                  · intro i hi1 hi2
                    rcases (by simp at hi2; omega : i = 0 ∨ i = 1) with rfl | rfl
                    · simp [b0]
                    · simp [b1]
                rw [heq] at hw
                have hoff : (a.x.srcOff : Int) + ((ipAfterLL + ll : Nat) : Int) =
                    ((a.x.srcOff + (ipAfterLL + ll) : Nat) : Int) := by omega
                rwa [hoff] at hw
              refine wp_det det_seq (wp_det det_do ?_)
              csp_call (LZ4_readLE16_ok S hS hC)
              refine ⟨⟨a.x.bSrc, a.x.srcOff + (ipAfterLL + ll), b0, b1⟩, ?_, ?_⟩
              · spec_open
                exact ⟨rfl, h2_in13, by omega⟩
              · intro t14 v14 m14 hpost14 _
                apply wp_mem_wf; intro hwf14
                dsimp only [read16Spec] at hpost14
                rcases hpost14 with ⟨rfl, rfl, hpure14⟩
                have hK14 : PermsGe (fun _ _ => True) m₀ m14 := pk_link hK13 hpure14
                have hnext14 : m₀.nextblock + 35 ≤ m14.nextblock := Nat.le_trans hnext13 hpure14.unch.nextblock
                have hL14 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m14 _ :=
                  loc_pure hL13 hpure14
                have hConsts14 : Lz4Consts m14 := by
                  obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
                  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
                  · exact load_unchanged hpure14.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts13.inc32 i hi)
                  · exact load_unchanged hpure14.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts13.dec64 i hi)
                  · exact load_unchanged hpure14.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) hConsts13.rvlErr
                have hSrc14 : BytesIn m14 a.x.bSrc a.x.srcOff a.x.srcBytes := hpure14.bytesIn hwf13 hSrc13 fun _ _ _ => trivial
                have hHist14 : BytesIn m14 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
                  hpure14.bytesIn hwf13 hHist13 fun _ _ _ => trivial
                have hW14 : Mem.rangePerm m14 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                  hpure14.rangePerm hwf13 hW13 fun _ _ _ => trivial
                refine wp_set_loc_at' (C := id) rfl hL14 (x := 100100273112) (by decide) rfl rfl rfl rfl
                  (.esr_val _ _) (semCast_u16_to_u64 off13 hoff13_lt m14) rfl fun m15 hL15 hst15 => ?_
                have hlink15 := local_store_link hst15
                have hwf15 : Mem.Wf m15 := Mem.wf_store_of_success hwf14 hst15
                have hK15 : PermsGe (fun _ _ => True) m₀ m15 := pk_link hK14 hlink15
                have hnext15 : m₀.nextblock + 35 ≤ m15.nextblock := Nat.le_trans hnext14 hlink15.unch.nextblock
                have hConsts15 : Lz4Consts m15 :=
                  consts_of_local_store hL.wf₀ hConsts0 hConsts14 (Nat.le_trans (Nat.le_add_right _ _) hnext14) hst15
                have hSrc15 : BytesIn m15 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink15.bytesIn hwf14 hSrc14 fun _ _ _ => hbSrc_lt
                have hHist15 : BytesIn m15 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
                  hlink15.bytesIn hwf14 hHist14 fun _ _ _ => hbDst_lt
                have hW15 : Mem.rangePerm m15 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                  hlink15.rangePerm hwf14 hW14 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `ip += 2;`
                refine wp_det det_do ?_
                have hadd_ip15 : semBinaryOperation ge.genvCenv .Oadd
                    (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + ll)))) T3 (.Vint (Wrd.repr 32 2)) T17 m15 =
                    some (.Vptr a.x.bSrc (Ptrofs.repr (a.x.srcOff + (ipAfterLL + ll + 2)))) := by
                  have h := semAdd_T3_int ge.genvCenv (b := a.x.bSrc) (s := ((a.x.srcOff + (ipAfterLL + ll) : Nat) : Int))
                    (d := 2) ⟨by omega, by omega⟩ m15
                  have heq : ((a.x.srcOff + (ipAfterLL + ll) : Nat) : Int) + 2 =
                      ((a.x.srcOff + (ipAfterLL + ll + 2) : Nat) : Int) := by omega
                  rwa [heq] at h
                refine wp_assignop_loc_at' (C := id) rfl hL15 (x := 5714) (by decide) rfl rfl rfl rfl rfl
                  (.esr_val _ _) hadd_ip15 rfl fun m16 hL16_raw hst16 => ?_
                have hlink16 := local_store_link hst16
                have hwf16 : Mem.Wf m16 := Mem.wf_store_of_success hwf15 hst16
                have hK16 : PermsGe (fun _ _ => True) m₀ m16 := pk_link hK15 hlink16
                have hnext16 : m₀.nextblock + 35 ≤ m16.nextblock := Nat.le_trans hnext15 hlink16.unch.nextblock
                have hConsts16 : Lz4Consts m16 :=
                  consts_of_local_store hL.wf₀ hConsts0 hConsts15 (Nat.le_trans (Nat.le_add_right _ _) hnext15) hst16
                have hSrc16 : BytesIn m16 a.x.bSrc a.x.srcOff a.x.srcBytes := hlink16.bytesIn hwf15 hSrc15 fun _ _ _ => hbSrc_lt
                have hHist16 : BytesIn m16 a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ mid ++ lits) :=
                  hlink16.bytesIn hwf15 hHist15 fun _ _ _ => hbDst_lt
                have hW16 : Mem.rangePerm m16 a.x.bDst a.x.dstOff oendCur .Cur .Writable = true :=
                  hlink16.rangePerm hwf15 hW15 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                have hop16_eq : opAfterLit = a.x.dstOff + (mid ++ lits).length := by
                  simp [opAfterLit, opCur, hlits_len]; omega
                have hL16 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m16
                    ((frameFast64k a (some (a.x.srcOff + (ipAfterLL + ll + 2))) (some (a.x.dstOff + (mid ++ lits).length)) none (some off13) none).set
                      22 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
                  refine loc_weaken_vals hL16_raw rfl fun i v hv => ?_
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 22 | 24 => exact hv
                  | 18 =>
                    have hv' : v = .Vptr a.x.bDst (Ptrofs.repr opAfterLit) := by
                      have := Option.some.inj (Option.some.inj hv); rw [← hop16_eq] at this; exact this.symm
                    subst hv'; rfl
                  | 19 | 20 | 21 | 23 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
                  | _ + 35 => cases hv
                have hdecLL : DecodeLen a.x.srcBytes ll0 ipAfterTok ll ipAfterLL := by
                  unfold DecodeLen
                  simp only [hll15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
                  exact ⟨addl, consumed, readVarLenSpec_of_take hrvl_spec, by omega, rfl⟩
                exact hafter_offset m16 ll ipAfterLL (by omega) hdecLL
                  (by rw [List.length_append, show ((a.x.srcBytes.drop ipAfterLL).take ll).length = ll from hlits_len]; omega)
                  hHist16 hSrc16 hW16 hConsts16 hK16 hwf16 hnext16 hL16

/-- `TripleG` for the fast-loop `do ... while (likely((ip < fastIend) & (op < fastOend)))` (`sFastDoWhile`),
    exiting cleanly to `SafeEntryInv` when the loop guard becomes false or on `break`. -/
theorem fastDoWhile_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (a : FastLoop64kArgs) (e : CEnv) (m₀ : Mem)
    (hValidF : FastLoop64kValid m₀ a) :
    TripleG (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_generic e ((fun _ _ _ => False))
      (FastLoop64kInv a e m₀) sFastDoWhile
      (FastLoop64kExitInv a e m₀) (fun _ _ => False) (fun _ _ => False) := by
  rw [sFastDoWhile_eq]
  refine tripleG_dowhile
    (Qv := fun v t m =>
      ∃ b : Bool, v = Val.ofBool b ∧
        (b = true → FastLoop64kInv a e m₀ t m) ∧
        (b = false → FastLoop64kExitInv a e m₀ t m))
    (fastLoopBody_triple S hS hC a e m₀ hValidF) ?_ ?_
  · -- Evaluate `eFastLoopCond` = `(((ip < fastIend) & (op < fastOend)) != 0)` under `FastLoopEndInv`!
    intro k n hk t m hJ
    rcases hJ with ⟨rfl, ipRel, out, hSeq, hip_lt, hL⟩
    obtain ⟨hValid, hsrcPos, houtPos, hsrc23, hout64, _⟩ := hValidF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsrc_valid, hout_valid, _, _, _, _, _⟩ := hValid
    obtain ⟨_, hout_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
    have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
    have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
    have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
    let iendCur := a.x.srcOff + a.x.srcBytes.length
    let oendCur := a.x.dstOff + outCap a.x
    let fastIend := iendCur - 23
    let fastOend := oendCur - 64
    have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fi := ev_loc_of_getElem? hL (x := 340245907620495) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fo := ev_loc_of_getElem? hL (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hw_ip : Mem.weakValidPointer m a.x.bSrc ((a.x.srcOff + ipRel : Nat) : Int) = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    have hw_fi : Mem.weakValidPointer m a.x.bSrc fastIend = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    have hw_op : Mem.weakValidPointer m a.x.bDst ((a.x.dstOff + out.length : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
    have hw_fo : Mem.weakValidPointer m a.x.bDst fastOend = true :=
      weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
    let b1 := decide (((a.x.srcOff + ipRel : Nat) : Int) < (fastIend : Int))
    let b2 := decide (((a.x.dstOff + out.length : Nat) : Int) < (fastOend : Int))
    have hev_cond : Cstrategy.EvalSimpleRvalue ge e m eFastLoopCond (Val.ofBool (b1 && b2)) := by
      have h1 : Cstrategy.EvalSimpleRvalue ge e m
          (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
          (Val.ofBool b1) :=
        ev_binop hev_ip hev_fi
          (semLt_T3 ge.genvCenv (x := ((a.x.srcOff + ipRel : Nat) : Int)) (y := (fastIend : Int))
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_ip hw_fi)
      have h2 : Cstrategy.EvalSimpleRvalue ge e m
          (.Ebinop .Olt (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 340246008283791 T3) T3) T17)
          (Val.ofBool b2) :=
        ev_binop hev_op hev_fo
          (semLt_T3 ge.genvCenv (x := ((a.x.dstOff + out.length : Nat) : Int)) (y := (fastOend : Int))
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_op hw_fo)
      exact ev_binop (ev_binop h1 h2 (sem_and_ofBool ge.genvCenv b1 b2 m))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv (b1 && b2) m)
    intro j hj
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_cond) ?_
    refine hk (Val.ofBool (b1 && b2)) E0 m ⟨b1 && b2, rfl, fun ht => ?_, fun _ => ?_⟩ j hj
    · have hb1 : b1 = true := by cases h1b : b1 <;> simp_all
      have hb2 : b2 = true := by cases h2b : b2 <;> simp_all
      have hip23 : ipRel + 23 < a.x.srcBytes.length := by
        have := of_decide_eq_true hb1; dsimp [fastIend, iendCur] at this; omega
      have hout64' : out.length + 64 < outCap a.x := by
        have := of_decide_eq_true hb2; dsimp [fastOend, oendCur] at this; omega
      exact ⟨rfl, ipRel, out,
        ⟨by omega, hout_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩,
        hip23, hout64', hL⟩
    · have hL_safe : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
          (frameFast64k a (some (a.x.srcOff + ipRel)) (some (a.x.dstOff + out.length)) none none none) := by
        refine loc_weaken_vals hL rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exact hv
        | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
        | _ + 35 => cases hv
      exact ⟨rfl, ipRel, out,
        ⟨by omega, hout_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩,
        hip_lt, hL_safe⟩
  · rintro v t m ⟨b, rfl, ht, hf⟩
    exact ⟨b, by cases b <;> rfl, ht, hf⟩

/-- Body verification for `LZ4_decompress_fastloop_generic` (`withPrefix64k`, `complete_input`). -/
theorem LZ4_decompress_fastloop_generic_64k_body
    (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_fastloop_generic fastLoop64kSpec := by
  intro m₀ args a hpre hflat n
  dsimp only [fastLoop64kSpec] at hpre ⊢
  rcases hpre with ⟨rfl, hValidF⟩
  have hValid0 := hValidF.1
  have hsrcPos := hValidF.2.1
  have houtPos := hValidF.2.2.1
  have hsrc23 := hValidF.2.2.2.1
  have hout64 := hValidF.2.2.2.2.1
  have hValidF_keep := hValidF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hip_ld₀, hop_ld₀, hseqIp_ld₀, hseqOp_ld₀,
    hvaIp₀, hvaOp₀, hvaM₀, hvaOff₀, hvaMl₀⟩ := hValidF
  obtain ⟨hConsts₀, _, _, _, _, _, _, _, h64, hpre_len, hpre₀, hsrc_valid, hout_valid, _⟩ := hValid0
  step_entry LZ4_decompress_fastloop_generic
  have hlink0 : Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m₀ m :=
    (loc_entry_link hL hK).mono (fun _ _ hb => ⟨hb, fun h => h.elim⟩) (fun _ _ _ => trivial)
  have hbIp_lt : a.bIpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaIp₀).2
  have hbOp_lt : a.bOpPtr < m₀.nextblock := (block_of_validAccess hwf₀ hvaOp₀).2
  have hbSeqIp_lt : a.bSeqIpPtr < m₀.nextblock := (block_of_load hwf₀ hseqIp_ld₀).2
  have hbSeqOp_lt : a.bSeqOpPtr < m₀.nextblock := (block_of_load hwf₀ hseqOp_ld₀).2
  have hbDst_lt : a.x.bDst < m₀.nextblock := (block_of_bytesIn hwf₀ hpre₀ (by omega)).2
  have hbSrc_lt : a.x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hwf₀ hbytes (by omega)).2
  have hcap_eq : outCap a.x = a.x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : a.x.srcOff + a.x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : a.x.dstOff + outCap a.x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  have hConsts_m : Lz4Consts m := by
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts₀.blocks hwf₀
    exact ⟨fun i hi => hlink0.load hwf₀ (hConsts₀.inc32 i hi) (fun _ _ _ => hInc_lt),
      fun i hi => hlink0.load hwf₀ (hConsts₀.dec64 i hi) (fun _ _ _ => hDec_lt),
      hlink0.load hwf₀ hConsts₀.rvlErr (fun _ _ _ => hRvl_lt)⟩
  have hSrc_m : BytesIn m a.x.bSrc a.x.srcOff a.x.srcBytes :=
    hlink0.bytesIn hwf₀ (hsrc_valid hsrcPos).2.1 (fun _ _ _ => hbSrc_lt)
  have hHist_m : BytesIn m a.x.bDst ((a.x.dstOff - 65535 : Nat) : Int) (a.x.prefix64k ++ []) := by
    simpa using hlink0.bytesIn hwf₀ hpre₀ (fun _ _ _ => hbDst_lt)
  have hW_m : Mem.rangePerm m a.x.bDst a.x.dstOff (a.x.dstOff + outCap a.x) .Cur .Writable = true := by
    rw [hcap_eq]; exact hlink0.rangePerm hwf₀ (hout_valid houtPos).1 (fun _ _ _ => trivial)
  have hip_ld_m := hlink0.load hwf₀ hip_ld₀ (fun _ _ _ => hbIp_lt)
  have hop_ld_m := hlink0.load hwf₀ hop_ld₀ (fun _ _ _ => hbOp_lt)
  have hseqIp_ld_m := hlink0.load hwf₀ hseqIp_ld₀ (fun _ _ _ => hbSeqIp_lt)
  have hseqOp_ld_m := hlink0.load hwf₀ hseqOp_ld₀ (fun _ _ _ => hbSeqOp_lt)
  have hL0 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m
      (frameFast64k a none none none none none) := by
    have h0 : Ptrofs.repr 0 = Ptrofs.zero := rfl
    have hL' : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m _ :=
      hL.mono fun _ _ h => h.elim
    refine loc_weaken_vals hL' rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      simpa [frameFast64k, Val.loadResult, MemoryChunk.Mptr, Archi.ptr64, h0, castIntInt] using hv
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
    | _ + 35 => cases hv
  -- Step 0: `ip = *ipPtr;` (slot 17)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ipPtr0 := ev_loc_of_getElem? hL0 (x := 1534539346) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Ederef (.Evalof (.Evar 1534539346 T37) T37) T3) T3)
      (.Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff)) :=
    ev_load (ty := T3) (.esl_deref _ T3 a.bIpPtr Ptrofs.zero hev_ipPtr0) rfl rfl rfl
      (by simpa [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl] using hip_ld_m)
  refine wp_set_loc_at' (C := id) rfl hL0 (x := 5714) (by decide) rfl rfl rfl rfl
    hev_ip0 rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 := Mem.wf_store_of_success hwf hst1
  have hK1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 35 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 := consts_of_local_store hwf₀ hConsts₀ hConsts_m (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 := hlink1.bytesIn hwf hSrc_m (fun _ _ _ => hbSrc_lt)
  have hHist1 := hlink1.bytesIn hwf hHist_m (fun _ _ _ => hbDst_lt)
  have hW1 := hlink1.rangePerm hwf hW_m (fun _ _ _ => trivial)
  have hop_ld1 := hlink1.load hwf hop_ld_m (fun _ _ _ => hbOp_lt)
  have hseqIp_ld1 := hlink1.load hwf hseqIp_ld_m (fun _ _ _ => hbSeqIp_lt)
  have hseqOp_ld1 := hlink1.load hwf hseqOp_ld_m (fun _ _ _ => hbSeqOp_lt)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 1: `op = *opPtr;` (slot 18)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_opPtr1 := ev_loc_of_getElem? hL1 (x := 1534539352) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Evalof (.Ederef (.Evalof (.Evar 1534539352 T37) T37) T3) T3)
      (.Vptr a.x.bDst (Ptrofs.repr a.x.dstOff)) :=
    ev_load (ty := T3) (.esl_deref _ T3 a.bOpPtr Ptrofs.zero hev_opPtr1) rfl rfl rfl
      (by simpa [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl] using hop_ld1)
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 5720) (by decide) rfl rfl rfl rfl
    hev_op1 rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 35 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 := consts_of_local_store hwf₀ hConsts₀ hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 := hlink2.bytesIn hwf1 hSrc1 (fun _ _ _ => hbSrc_lt)
  have hHist2 := hlink2.bytesIn hwf1 hHist1 (fun _ _ _ => hbDst_lt)
  have hW2 := hlink2.rangePerm hwf1 hW1 (fun _ _ _ => trivial)
  have hseqIp_ld2 := hlink2.load hwf1 hseqIp_ld1 (fun _ _ _ => hbSeqIp_lt)
  have hseqOp_ld2 := hlink2.load hwf1 hseqOp_ld1 (fun _ _ _ => hbSeqOp_lt)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 2: `seqIp = *seqIpPtr;` (slot 19)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_sIpPtr2 := ev_loc_of_getElem? hL2 (x := 402270289240988) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_sIp2 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Evalof (.Ederef (.Evalof (.Evar 402270289240988 T37) T37) T3) T3) (.Vlong (Wrd.repr 64 0)) :=
    ev_load (ty := T3) (.esl_deref _ T3 a.bSeqIpPtr Ptrofs.zero hev_sIpPtr2) rfl rfl rfl
      (by simpa [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl] using hseqIp_ld2)
  refine wp_set_loc_at' (C := id) rfl hL2 (x := 1504813980) (by decide) rfl rfl rfl rfl
    hev_sIp2 rfl rfl fun m3 hL3 hst3 => ?_
  have hlink3 := local_store_link hst3
  have hwf3 := Mem.wf_store_of_success hwf2 hst3
  have hK3 := pk_link hK2 hlink3
  have hnext3 : m₀.nextblock + 35 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hConsts3 := consts_of_local_store hwf₀ hConsts₀ hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hSrc3 := hlink3.bytesIn hwf2 hSrc2 (fun _ _ _ => hbSrc_lt)
  have hHist3 := hlink3.bytesIn hwf2 hHist2 (fun _ _ _ => hbDst_lt)
  have hW3 := hlink3.rangePerm hwf2 hW2 (fun _ _ _ => trivial)
  have hseqOp_ld3 := hlink3.load hwf2 hseqOp_ld2 (fun _ _ _ => hbSeqOp_lt)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 3: `seqOp = *seqOpPtr;` (slot 20)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_sOpPtr3 := ev_loc_of_getElem? hL3 (x := 402270290813852) (ty := T37) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_sOp3 : Cstrategy.EvalSimpleRvalue ge e m3
      (.Evalof (.Ederef (.Evalof (.Evar 402270290813852 T37) T37) T3) T3) (.Vlong (Wrd.repr 64 0)) :=
    ev_load (ty := T3) (.esl_deref _ T3 a.bSeqOpPtr Ptrofs.zero hev_sOpPtr3) rfl rfl rfl
      (by simpa [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl] using hseqOp_ld3)
  refine wp_set_loc_at' (C := id) rfl hL3 (x := 1506386844) (by decide) rfl rfl rfl rfl
    hev_sOp3 rfl rfl fun m4 hL4 hst4 => ?_
  have hlink4 := local_store_link hst4
  have hwf4 := Mem.wf_store_of_success hwf3 hst4
  have hK4 := pk_link hK3 hlink4
  have hnext4 : m₀.nextblock + 35 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts4 := consts_of_local_store hwf₀ hConsts₀ hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc4 := hlink4.bytesIn hwf3 hSrc3 (fun _ _ _ => hbSrc_lt)
  have hHist4 := hlink4.bytesIn hwf3 hHist3 (fun _ _ _ => hbDst_lt)
  have hW4 := hlink4.rangePerm hwf3 hW3 (fun _ _ _ => trivial)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 4: `dictFloor = ((dict == 2) && ...) ? ... : 0;` -> `dict == 1 != 2`, false -> `0` (slot 21)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_dict4 := ev_loc_of_getElem? hL4 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_seqand_at (C := fun r => .Eassign (.Evar 25721448508474509 T8) (.Econdition r _ _ T8) T8)
    (b := false) rfl (ev_binop hev_dict4 (.esr_val _ _) rfl) rfl ?_
  refine wp_condition_at (C := fun r => .Eassign (.Evar 25721448508474509 T8) r T8)
    (b := false) rfl (.esr_val _ _) rfl ?_
  refine wp_paren_at (C := fun r => .Eassign (.Evar 25721448508474509 T8) r T8)
    rfl (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T17 T8 m4 = some (.Vlong (Wrd.repr 64 0)) from rfl) ?_
  refine wp_set_loc_at' (C := id) rfl hL4 (x := 25721448508474509) (by decide) rfl rfl rfl rfl
    (.esr_val _ _) rfl rfl fun m5 hL5_raw hst5 => ?_
  have hlink5 := local_store_link hst5
  have hwf5 := Mem.wf_store_of_success hwf4 hst5
  have hK5 := pk_link hK4 hlink5
  have hnext5 : m₀.nextblock + 35 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
  have hConsts5 := consts_of_local_store hwf₀ hConsts₀ hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
  have hSrc5 := hlink5.bytesIn hwf4 hSrc4 (fun _ _ _ => hbSrc_lt)
  have hHist5 := hlink5.bytesIn hwf4 hHist4 (fun _ _ _ => hbDst_lt)
  have hW5 := hlink5.rangePerm hwf4 hW4 (fun _ _ _ => trivial)
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 5: `(void)dictFloor;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_df5 := ev_loc_of_getElem? hL5_raw (x := 25721448508474509) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_df5 rfl) ?_
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Clean `Loc` to `frameFast64k a (some (a.x.srcOff + 0)) (some (a.x.dstOff + [].length)) none none none`
  have hL5 : Loc ge fn_LZ4_decompress_fastloop_generic e m₀ (outFootprint a.x) m5
      (frameFast64k a (some (a.x.srcOff + 0)) (some (a.x.dstOff + ([] : List UInt8).length)) none none none) := by
    refine loc_weaken_vals hL5_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact hv
    | 17 =>
      have hv' : v = .Vptr a.x.bSrc (Ptrofs.repr a.x.srcOff) := by
        simpa [frameFast64k, Nat.add_zero] using (Option.some.inj (Option.some.inj hv)).symm
      subst hv'; rfl
    | 18 =>
      have hv' : v = .Vptr a.x.bDst (Ptrofs.repr a.x.dstOff) := by
        simpa [frameFast64k, Nat.add_zero] using (Option.some.inj (Option.some.inj hv)).symm
      subst hv'; rfl
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 => cases hv
    | _ + 35 => cases hv
  -- Step 6: `if (likely(ip < fastIend) && likely(op < fastOend)) sFastDoWhile` -> Step 7..10 (`fast_ret_ok`)
  have hAfter : Conts (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v)
      fn_LZ4_decompress_fastloop_generic e (.Kseq (dropSeq 7 fn_LZ4_decompress_fastloop_generic.fnBody) .Kstop) n
      (FastLoop64kExitInv a e m₀) (fun _ _ => False) (fun _ _ => False) :=
    ⟨fun _ m_e hE j _ => by
       rcases hE with ⟨rfl, hE'⟩
       exact wp_det det_skip_seq (fast_ret_ok hValidF_keep ⟨rfl, hE'⟩),
     fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have hskip : Wp (ctx S hS) (fun t v m' => FastLoop64kPost a m₀ m' t v) n E0
      (.State fn_LZ4_decompress_fastloop_generic .Sskip
        (.Kseq (dropSeq 7 fn_LZ4_decompress_fastloop_generic.fnBody) .Kstop) e m5) :=
    hAfter.normal E0 m5 ⟨rfl, 0, [],
      ⟨by omega, by simp, Lz4Steps.refl 0 [], hHist5, hSrc5, hW5, hConsts5, hK5, hwf5, hnext5⟩,
      by omega, hL5⟩ n (Nat.le_refl _)
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ip5 := ev_loc_of_getElem? hL5 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_fi5 := ev_loc_of_getElem? hL5 (x := 340245907620495) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op5 := ev_loc_of_getElem? hL5 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_fo5 := ev_loc_of_getElem? hL5 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hw_ip5 : Mem.weakValidPointer m5 a.x.bSrc ((a.x.srcOff + 0 : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega)
  have hw_fi5 : Mem.weakValidPointer m5 a.x.bSrc ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega)
  have hw_op5 : Mem.weakValidPointer m5 a.x.bDst ((a.x.dstOff + ([] : List UInt8).length : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW5 (by simp) (by simp; omega) (by omega)
  have hw_fo5 : Mem.weakValidPointer m5 a.x.bDst ((a.x.dstOff + outCap a.x - 64 : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega)
  have hev_ip_lt_fi : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .One
        (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 340245907620495 T3) T3) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (23 < a.x.srcBytes.length))) := by
    have hlt := semLt_T3 ge.genvCenv (m := m5) (b := a.x.bSrc)
      (x := ((a.x.srcOff + 0 : Nat) : Int))
      (y := ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_ip5 hw_fi5
    have hdec : decide (((a.x.srcOff + 0 : Nat) : Int) < ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int)) =
        decide (23 < a.x.srcBytes.length) := by
      by_cases h : 23 < a.x.srcBytes.length
      · simp [h]; omega
      · have h2 : ¬ (((a.x.srcOff + 0 : Nat) : Int) < ((a.x.srcOff + a.x.srcBytes.length - 23 : Nat) : Int)) := by omega
        rw [decide_eq_false h2, decide_eq_false h]
    rw [hdec] at hlt
    exact ev_binop (ev_binop hev_ip5 hev_fi5 hlt) (.esr_val _ _)
      (sem_ne0_ofBool ge.genvCenv (decide (23 < a.x.srcBytes.length)) m5)
  by_cases hsrc24 : 23 < a.x.srcBytes.length
  · rw [show decide (23 < a.x.srcBytes.length) = true by simp [hsrc24]] at hev_ip_lt_fi
    refine wp_seqand_at (C := id) (b := true) rfl hev_ip_lt_fi rfl ?_
    have hev_op_lt_fo : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .One
          (.Ebinop .Olt (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 340246008283791 T3) T3) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (64 < outCap a.x))) := by
      have hlt := semLt_T3 ge.genvCenv (m := m5) (b := a.x.bDst)
        (x := ((a.x.dstOff + ([] : List UInt8).length : Nat) : Int))
        (y := ((a.x.dstOff + outCap a.x - 64 : Nat) : Int))
        ⟨by omega, by simp; omega⟩ ⟨by omega, by omega⟩ hw_op5 hw_fo5
      have hdec : decide (((a.x.dstOff + ([] : List UInt8).length : Nat) : Int) <
          ((a.x.dstOff + outCap a.x - 64 : Nat) : Int)) = decide (64 < outCap a.x) := by
        by_cases h : 64 < outCap a.x
        · simp [h]; omega
        · have h2 : ¬ (((a.x.dstOff + ([] : List UInt8).length : Nat) : Int) <
            ((a.x.dstOff + outCap a.x - 64 : Nat) : Int)) := by simp; omega
          rw [decide_eq_false h2, decide_eq_false h]
      rw [hdec] at hlt
      exact ev_binop (ev_binop hev_op5 hev_fo5 hlt) (.esr_val _ _)
        (sem_ne0_ofBool ge.genvCenv (decide (64 < outCap a.x)) m5)
    by_cases hout65 : 64 < outCap a.x
    · rw [show decide (64 < outCap a.x) = true by simp [hout65]] at hev_op_lt_fo
      refine wp_paren_at (C := id) rfl hev_op_lt_fo rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      exact fastDoWhile_triple S hS hC a e m₀ hValidF_keep
        (.Kseq (dropSeq 7 fn_LZ4_decompress_fastloop_generic.fnBody) .Kstop) n rfl
        (fun _ _ _ _ _ _ _ _ h => h.elim) hAfter E0 m5
        ⟨rfl, 0, [],
          ⟨by omega, by simp, Lz4Steps.refl 0 [], hHist5, hSrc5, hW5, hConsts5, hK5, hwf5, hnext5⟩,
          by omega, by simp; omega, hL5⟩ n (Nat.le_refl _)
    · rw [show decide (64 < outCap a.x) = false by simp [hout65]] at hev_op_lt_fo
      refine wp_paren_at (C := id) rfl hev_op_lt_fo rfl ?_
      exact wp_det (det_val_if (b := false) rfl) hskip
  · rw [show decide (23 < a.x.srcBytes.length) = false by simp [hsrc24]] at hev_ip_lt_fi
    refine wp_seqand_at (C := id) (b := false) rfl hev_ip_lt_fi rfl ?_
    exact wp_det (det_val_if (b := false) rfl) hskip

/-- Standalone specification theorem for `LZ4_decompress_fastloop_generic` (`withPrefix64k`, `complete_input`). -/
theorem LZ4_decompress_fastloop_generic_64k_ok
    (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_fastloop_generic
      (fastLoop64kSpec.full ge fdC_LZ4_decompress_fastloop_generic) :=
  (LZ4_decompress_fastloop_generic_64k_body S hS hC).ok

end Decompress64k
end Lz4Proof
