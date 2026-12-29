import Lz4Proof.DecompressNoDict.SafeDecode

/-!
# End-to-end ProofCert verification of `LZ4_decompress_generic` (`withPrefix64k`) and `LZ4_decompress_safe_withPrefix64k`

Proves:
- `LZ4_decompress_generic_noDict_ok`: full entry preamble (`step[0..15]`), fast-loop block
  (`step[16]` = `sFastBlock` via `fastWhile_triple`), `step[17]` (`goto safe_decode`), and
  all 7 labels (`all_labels_ok`), assembled via `wp_entry_loc` and `LabelsOK`.
- `LZ4_decompress_safe_withPrefix64k_ok`: end-to-end `Transport.SpecOK` for the public C API
  function `LZ4_decompress_safe_withPrefix64k(source, dest, compressedSize, maxOutputSize)` on
  **all inputs** (valid and malicious), directly on unmodified `lib/lz4.c` decoder code (`dev` @ `64307ea5`).
-/

namespace Lz4Proof
namespace DecompressNoDict

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open Lz4Proof.Decompress64k (dropSeq headSeq bodyTail bodyStep sSafeWhile sSafeLoopBody eOne
  unlabel sSafeMatchStart lblSafeDecode lblSafeMatchCopy lblSafeMatchCopyBody
  lblOutputError lblDstTooSmall lblIncomplete
  findLabel_outputError findLabel_dstTooSmall findLabel_safeDecode
  findLabel_safeMatchCopy findLabel_safeMatchCopyBody
  step_void_zero_stmt wp_goto_lbl ev_loc_of_getElem? semSub_T3_int semSub_T3_uint
  semAdd_T3_u64 semSub_T3_u64 semAdd_u64_i32 semGt_u64 semLt_u64
  wp_mem_wf wp_mem_wf_ret loc_weaken_vals local_store_link consts_of_local_store
  sem_shr4_u32 sem_and15_u32 semCast_u32_to_u64 semCast_u16_to_u64
  sem_u64_add sem_u64_eq sem_u64_ne sem_u64_le
  sem_u64_eq_u32 sem_u64_ne_u32 sem_u64_ge_i32 sem_u64_lt_i32 sem_u64_ge_u32 sem_u64_sub_neg1
  sem_i64_ge_i32 sem_i64_lt_i32
  semAdd_T3_int sem_and_ofBool sem_or_ofBool sem_ne0_ofBool
  ip_cell_of_loc op_cell_of_loc)

/-! ## Preamble evaluation lemmas (`src == NULL`, signed `int32` comparisons, `(*src) >> 4`) -/

/-- A weakly valid pointer (`Mem.weakValidPointer m b o = true`) is never equal to `NULL` (`(void*)0`). -/
private theorem semEq_T19_null (ce : CompositeEnv) {m : Mem} {b : Block} {o : Int}
    (ho : UR 64 o) (hw : Mem.weakValidPointer m b o = true) :
    semBinaryOperation ce .Oeq (.Vptr b (Ptrofs.repr o)) T19 (.Vlong (Wrd.repr 64 0)) T13 m =
      some (Val.ofBool false) := by
  rw [← ptrofs_unsigned_repr ho] at hw
  simp only [Mem.weakValidPointer] at hw
  simp only [semBinaryOperation, semCmp, classifyCmp, T19, T13, typeconv, cmpPtr, Archi.ptr64,
    ite_true, Val.cmpluBool]
  simp only [hw]
  rfl

private theorem sem_i32_cmp (ce : CompositeEnv) (op : BinaryOperation) (c : Comparison)
    (hop : (op = .Olt ∧ c = .Clt) ∨ (op = .Ole ∧ c = .Cle) ∨ (op = .Oeq ∧ c = .Ceq) ∨ (op = .Ogt ∧ c = .Cgt))
    {a b : Int} (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce op (.Vint (Wrd.repr 32 a)) T17 (.Vint (Wrd.repr 32 b)) T17 m =
      some (Val.ofBool (match c with
        | .Clt => decide (a < b)
        | .Cle => decide (a ≤ b)
        | .Ceq => decide (a = b)
        | .Cgt => decide (b < a)
        | _ => false)) := by
  have hsa : Wrd.signed (Wrd.repr 32 a) = a := LibMem.signed_repr32 (by omega) (by omega)
  have hsb : Wrd.signed (Wrd.repr 32 b) = b := LibMem.signed_repr32 (by omega) (by omega)
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
    dsimp only [binarithType]
    have hc1 : semCast (.Vint (Wrd.repr 32 a)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 a)) := rfl
    have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 b)) := rfl
    rw [hc1, hc2]; dsimp only
    congr 1; show Val.ofBool (Wrd.cmp .Clt (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
    dsimp only [binarithType]
    have hc1 : semCast (.Vint (Wrd.repr 32 a)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 a)) := rfl
    have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 b)) := rfl
    rw [hc1, hc2]; dsimp only
    congr 1; show Val.ofBool (Wrd.cmp .Cle (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
    by_cases h : a ≤ b
    · simp [h, show ¬ (b < a) by omega]
    · simp [h, show b < a by omega]
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
    dsimp only [binarithType]
    have hc1 : semCast (.Vint (Wrd.repr 32 a)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 a)) := rfl
    have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 b)) := rfl
    rw [hc1, hc2]; dsimp only
    congr 1; show Val.ofBool (Wrd.cmp .Ceq (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.eq]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro heq
      have hs := congrArg Wrd.signed heq
      rw [hsa, hsb] at hs
      exact h hs
  · unfold semBinaryOperation semCmp
    rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
    dsimp only [binarithType]
    have hc1 : semCast (.Vint (Wrd.repr 32 a)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 a)) := rfl
    have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tint .I32 .Signed noattr) m =
        some (.Vint (Wrd.repr 32 b)) := rfl
    rw [hc1, hc2]; dsimp only
    congr 1; show Val.ofBool (Wrd.cmp .Cgt (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]

private theorem shr4_u8_bitvec (tok : UInt8) :
    Wrd.shr (Wrd.repr 32 tok.toNat) (Wrd.repr 32 4) = Wrd.repr 32 (tok.toNat / 16) := by
  have hlt : tok.toNat < 256 := tok.toNat_lt
  unfold Wrd.shr Wrd.repr
  have h4 : (BitVec.ofInt 32 4).toNat = 4 := by decide
  rw [h4]
  simp only [show ¬ ((4 : Nat) ≥ 32) by decide, ite_false]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have h1 : (BitVec.ofInt 32 tok.toNat).toInt = (tok.toNat : Int) :=
    LibMem.signed_repr32 (by omega) (by omega)
  have h2 : (BitVec.ofInt 32 ((tok.toNat : Int) / 16)).toInt = ((tok.toNat : Int) / 16) :=
    LibMem.signed_repr32 (by omega) (by omega)
  rw [h1, h2]
  have h3 : ((tok.toNat : Int) >>> (4 : Nat)) = ((tok.toNat >>> 4 : Nat) : Int) := rfl
  rw [h3, Nat.shiftRight_eq_div_pow]; omega

private theorem sem_u8_shr4_i32 (ce : CompositeEnv) (tok : UInt8) (m : Mem) :
    semBinaryOperation ce .Oshr (.Vint (Wrd.repr 32 tok.toNat)) T2
      (.Vint (Wrd.repr 32 4)) T17 m =
      some (.Vint (Wrd.repr 32 (tok.toNat / 16))) := by
  dsimp only [semBinaryOperation]
  unfold semShr semShift
  rw [show classifyShift T2 T17 = ShiftCase.ii .Signed from rfl]
  dsimp only
  have h4 : Wrd.ltu (Wrd.repr 32 4) (Wrd.iwordsize 32) = true := by decide
  simp only [h4, ite_true]
  exact congrArg (fun w => some (Val.Vint w)) (shr4_u8_bitvec tok)

/-! ## `LZ4_decompress_generic` (`withPrefix64k`, `decode_full_block`, `complete_input`) -/

private theorem entryCheck_decompress_generic :
    entryCheck ge.genvCenv fn_LZ4_decompress_generic = true := by
  with_unfolding_all rfl

private theorem frameCheck_decompress_generic :
    frameCheck ge.genvCenv fn_LZ4_decompress_generic = true := by
  with_unfolding_all rfl

private theorem bytesIn_empty (m : Mem) (b : Block) (o : Int) : BytesIn m b o [] := by
  unfold BytesIn Mem.loadbytes
  simp [Mem.rangePerm, Mem.getN]

private theorem entryCheck_safe :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe = true := by
  with_unfolding_all rfl

private theorem frameCheck_safe :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe = true := by
  with_unfolding_all rfl

private theorem entryCheck_safe_partial :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_partial = true := by
  with_unfolding_all rfl

private theorem frameCheck_safe_partial :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_partial = true := by
  with_unfolding_all rfl

private theorem entryCheck_safe_withSmallPrefix :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_withSmallPrefix = true := by
  with_unfolding_all rfl

private theorem frameCheck_safe_withSmallPrefix :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_withSmallPrefix = true := by
  with_unfolding_all rfl

private theorem entryCheck_safe_partial_withSmallPrefix :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_partial_withSmallPrefix = true := by
  with_unfolding_all rfl

private theorem frameCheck_safe_partial_withSmallPrefix :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_partial_withSmallPrefix = true := by
  with_unfolding_all rfl

set_option maxHeartbeats 1200000 in
/-- Body proof of `LZ4_decompress_generic` in `noDict` / `withSmallPrefix`, complete-input mode
    (both `decode_full_block` and `partial_decode`) on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_generic_noDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_generic decompressGenericNoDictSpec := by
  rintro m₀ args x ⟨rfl, hValid⟩ hflat n
  have hValid0 := hValid
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, hsrc_lo, hsrc_hi, hout_lo, hout_hi,
    hpre_le, hpre0, hsrc_valid, hout_valid, hw_src0, hw_dst0, hw_low0, hdisj, hsrcOff_lt, hdstOff_lt⟩ := hValid
  have hwf₀ : Mem.Wf m₀ := hflat.1
  -- Allocate the 36 local slots via `wp_entry_loc`
  refine wp_entry_loc (c := ctx S hS) entryCheck_decompress_generic frameCheck_decompress_generic
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hlink0 := loc_entry_link hL_entry hK1
  have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := hL_entry.next
  loc_norm at hL_entry
  have hL0 := hL_entry.mono (W' := outFootprint x) (fun _ _ h => h.elim)
  have hConsts1 : Lz4Consts m1 := by
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hwf₀
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hConsts0.inc32 i hi)
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hConsts0.dec64 i hi)
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) hConsts0.rvlErr
  have hw_src1 : Mem.weakValidPointer m1 x.bSrc x.srcOff = true :=
    weakValid_of_permsGe hK1 hw_src0
  -- Helper: returning a negative error code (`-1` or `-2`) from `m1`
  have hret_neg : ∀ {k : Cont}, callCont k = .Kstop →
      ∀ (code : Int), (code = -1 ∨ code = -2) →
      Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
        (.ExprState fn_LZ4_decompress_generic (.Eval (.Vint (Wrd.repr 32 code)) T17)
          (.Kreturn k) e m1) := by
    intro k hk code hcode
    apply wp_ret_loc' hL0 hk
      (show semCast (.Vint (Wrd.repr 32 code)) T17 T17 m1 = some (.Vint (Wrd.repr 32 code)) from rfl)
    intro m' hu' hu''
    have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL0 hK1 hu' hu''
    refine ⟨rfl, ⟨code, by rcases hcode with rfl | rfl <;> omega,
      by rcases hcode with rfl | rfl <;> omega, rfl, fun hge => by
        rcases hcode with rfl | rfl <;> omega⟩, hmodif⟩
  -- Step 0: `if ((src == (void*)0) || (outputSize < 0)) return -1;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_src := ev_loc_of_getElem? hL0 (x := 313052) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_null : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) (.Vlong (Wrd.repr 64 0)) :=
    ev_cast (.esr_val _ _) rfl
  have hev_src_null : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Oeq (.Evalof (.Evar 313052 T19) T19) (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) T17)
      (Val.ofBool false) :=
    ev_binop hev_src hev_null (semEq_T19_null ge.genvCenv ⟨by omega, by omega⟩ hw_src1)
  refine wp_seqor_at (C := id) rfl hev_src_null (b := false) rfl ?_
  have hev_outSz := ev_loc_of_getElem? hL0 (x := 1415057615261915032) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_out_lt0 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 1415057615261915032 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (x.outputSize < 0))) :=
    ev_binop hev_outSz (.esr_val _ _)
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩) ⟨hout_lo, hout_hi⟩ ⟨by omega, by omega⟩ m1)
  by_cases hout_neg : x.outputSize < 0
  · rw [show decide (x.outputSize < 0) = true by simp [hout_neg]] at hev_out_lt0
    refine wp_paren_at (C := id) rfl hev_out_lt0 rfl ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    have hev_m1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Vint (Wrd.repr 32 (-1))) :=
      ev_unop (.esr_val _ _) rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_m1) ?_
    exact hret_neg rfl (-1) (Or.inl rfl)
  · have hout_ge0 : 0 ≤ x.outputSize := by omega
    rw [show decide (x.outputSize < 0) = false by simp [hout_neg]] at hev_out_lt0
    refine wp_paren_at (C := id) rfl hev_out_lt0 rfl ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 1: `if ((outputSize == 0) != 0) { ... }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_out_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .One (.Ebinop .Oeq (.Evalof (.Evar 1415057615261915032 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (x.outputSize = 0))) :=
      ev_binop (ev_binop hev_outSz (.esr_val _ _)
          (sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            ⟨hout_lo, hout_hi⟩ ⟨by omega, by omega⟩ m1))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_out_eq0) ?_
    by_cases hout_zero : x.outputSize = 0
    · -- `outputSize == 0`: handle empty-block special case (`srcSize == 1 && (*src >> 4) == 0`) or error!
      rw [show decide (x.outputSize = 0) = true by simp [hout_zero]]
      refine wp_det (det_val_if (b := true) rfl) ?_
      -- `if (partialDecoding) return 0;`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_part := ev_loc_of_getElem? hL0 (x := 1554462362287295468211122841) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_part) ?_
      cases hpd : x.partialDecode with
      | true =>
        have hbv_t : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m1 = some true := by
          unfold partialInt; rw [hpd]; rfl
        refine wp_det (det_val_if (b := true) hbv_t) (wp_det det_return_some ?_)
        apply wp_ret_loc' hL0 rfl
          (show semCast (.Vint (Wrd.repr 32 0)) T17 T17 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)
        intro m' hu' hu''
        have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL0 hK1 hu' hu''
        refine ⟨rfl, ⟨0, by omega, by omega, rfl, fun _ => ?_⟩, hmodif⟩
        refine ⟨by omega, [], rfl, ?_, ?_⟩
        · unfold DecodesSpec; rw [hpd]; simp only [ite_true]
          exact Or.inl ⟨by unfold outCap; simp [hout_zero], rfl⟩
        · unfold BytesIn Mem.loadbytes
          rw [(rangePerm_iff _ _ _ _ _ _).2 fun _ h1 h2 => by simp only [List.length_nil] at h2; omega]; rfl
      | false =>
        have hbv_f : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m1 = some false := by
          unfold partialInt; rw [hpd]; rfl
        refine wp_det (det_val_if (b := false) hbv_f) (wp_det det_skip_seq ?_)
        -- Shared `return (srcSize > 1) ? -2 : -1;`
        have hret_err_zero :
            Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
              (.State fn_LZ4_decompress_generic
                (.Sreturn (some (.Econdition
                  (.Ebinop .Ogt (.Evalof (.Evar 5398016345820 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
                  (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
                  (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T17)))
                (.Kseq (bodyTail 2) .Kstop) e m1) := by
          refine wp_det det_return_some ?_
          have hev_srcSz := ev_loc_of_getElem? hL0 (x := 5398016345820) (ty := T17)
            (by decide) rfl rfl rfl rfl rfl rfl
          have hev_gt1 : Cstrategy.EvalSimpleRvalue ge e m1
              (.Ebinop .Ogt (.Evalof (.Evar 5398016345820 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
              (Val.ofBool (decide (1 < x.srcSize))) :=
            ev_binop hev_srcSz (.esr_val _ _)
              (sem_i32_cmp ge.genvCenv .Ogt .Cgt (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
                ⟨hsrc_lo, hsrc_hi⟩ ⟨by omega, by omega⟩ m1)
          by_cases hgt1 : 1 < x.srcSize
          · rw [show decide (1 < x.srcSize) = true by simp [hgt1]] at hev_gt1
            refine wp_condition_at (C := id) rfl hev_gt1 (b := true) rfl ?_
            have hev_m2 : Cstrategy.EvalSimpleRvalue ge e m1
                (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 2)) T17) T17) (.Vint (Wrd.repr 32 (-2))) :=
              ev_unop (.esr_val _ _) rfl
            refine wp_paren_at (C := id) rfl hev_m2 rfl ?_
            exact hret_neg rfl (-2) (Or.inr rfl)
          · rw [show decide (1 < x.srcSize) = false by simp [hgt1]] at hev_gt1
            refine wp_condition_at (C := id) rfl hev_gt1 (b := false) rfl ?_
            have hev_m1 : Cstrategy.EvalSimpleRvalue ge e m1
                (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Vint (Wrd.repr 32 (-1))) :=
              ev_unop (.esr_val _ _) rfl
            refine wp_paren_at (C := id) rfl hev_m1 rfl ?_
            exact hret_neg rfl (-1) (Or.inl rfl)
        -- `if ((srcSize == 1) && (((*(const BYTE*)src) >> 4) == 0)) return 0;`
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_srcSz := ev_loc_of_getElem? hL0 (x := 5398016345820) (ty := T17)
          (by decide) rfl rfl rfl rfl rfl rfl
        have hev_eq1 : Cstrategy.EvalSimpleRvalue ge e m1
            (.Ebinop .Oeq (.Evalof (.Evar 5398016345820 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
            (Val.ofBool (decide (x.srcSize = 1))) :=
          ev_binop hev_srcSz (.esr_val _ _)
            (sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              ⟨hsrc_lo, hsrc_hi⟩ ⟨by omega, by omega⟩ m1)
        by_cases hsz1 : x.srcSize = 1
        · rw [show decide (x.srcSize = 1) = true by simp [hsz1]] at hev_eq1
          refine wp_seqand_at (C := id) rfl hev_eq1 (b := true) rfl ?_
          have hsrcPos : 0 < x.srcSize := by omega
          obtain ⟨hlen1, hSrc0, hsrcB⟩ := hsrc_valid hsrcPos
          have hlen_eq1 : x.srcBytes.length = 1 := by omega
          have hbSrc_lt : x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ hSrc0 (by omega)).2
          have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
            hlink0.bytesIn hwf₀ hSrc0 fun _ _ _ => ⟨hbSrc_lt, fun h => h.elim⟩
          let tok := x.srcBytes[0]'(by omega)
          have hload0 : Mem.load .Mint8unsigned m1 x.bSrc x.srcOff = some (.Vint (Wrd.repr 32 tok.toNat)) := by
            have h := LibMem.load_byte_of_loadbytes hSrc1 (i := 0) (by omega)
            simpa using h
          have hev_deref : Cstrategy.EvalSimpleRvalue ge e m1
              (.Evalof (.Ederef (.Ecast (.Evalof (.Evar 313052 T19) T19) T3) T2) T2)
              (.Vint (Wrd.repr 32 tok.toNat)) :=
            ev_load (ty := T2) (lv_deref (ty := T2) (ev_cast hev_src rfl)) rfl rfl rfl (by
              simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 x.srcOff)]
              exact hload0)
          have hev_shr0 : Cstrategy.EvalSimpleRvalue ge e m1
              (.Ebinop .Oeq (.Ebinop .Oshr (.Evalof (.Ederef (.Ecast (.Evalof (.Evar 313052 T19) T19) T3) T2) T2)
                (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
              (Val.ofBool (decide ((tok.toNat / 16 : Int) = 0))) :=
            ev_binop (ev_binop hev_deref (.esr_val _ _) (sem_u8_shr4_i32 ge.genvCenv tok m1))
              (.esr_val _ _)
              (sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                ⟨by omega, by have := tok.toNat_lt; omega⟩ ⟨by omega, by omega⟩ m1)
          by_cases htok0 : tok.toNat / 16 = 0
          · rw [show decide ((tok.toNat / 16 : Int) = 0) = true by simp; omega] at hev_shr0
            refine wp_paren_at (C := id) rfl hev_shr0 rfl ?_
            refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
            apply wp_ret_loc' hL0 rfl
              (show semCast (.Vint (Wrd.repr 32 0)) T17 T17 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)
            intro m' hu' hu''
            have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL0 hK1 hu' hu''
            refine ⟨rfl, ⟨0, by omega, by omega, rfl, fun _ => ?_⟩, hmodif⟩
            refine ⟨by omega, [], rfl, ?_, ?_⟩
            · unfold DecodesSpec; rw [hpd]; simp only [Bool.false_eq_true, ite_false]
              exact lz4DecodesBlock_empty hlen_eq1 (List.getElem?_eq_getElem (by omega)) htok0
            · unfold BytesIn Mem.loadbytes
              rw [(rangePerm_iff _ _ _ _ _ _).2 fun _ h1 h2 => by simp only [List.length_nil] at h2; omega]; rfl
          · rw [show decide ((tok.toNat / 16 : Int) = 0) = false by simp; omega] at hev_shr0
            refine wp_paren_at (C := id) rfl hev_shr0 rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hret_err_zero)
        · rw [show decide (x.srcSize = 1) = false by simp [hsz1]] at hev_eq1
          refine wp_seqand_at (C := id) rfl hev_eq1 (b := false) rfl ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hret_err_zero)
    · -- `outputSize > 0`!
      have houtPos : 0 < x.outputSize := by omega
      rw [show decide (x.outputSize = 0) = false by simp [hout_zero]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- Step 2: `if ((srcSize <= 0) != 0) return -1;`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_srcSz := ev_loc_of_getElem? hL0 (x := 5398016345820) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hev_src_le0 : Cstrategy.EvalSimpleRvalue ge e m1
          (.Ebinop .One (.Ebinop .Ole (.Evalof (.Evar 5398016345820 T17) T17)
            (.Eval (.Vint (Wrd.repr 32 0)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
          (Val.ofBool (decide (x.srcSize ≤ 0))) :=
        ev_binop (ev_binop hev_srcSz (.esr_val _ _)
            (sem_i32_cmp ge.genvCenv .Ole .Cle (Or.inr (Or.inl ⟨rfl, rfl⟩))
              ⟨hsrc_lo, hsrc_hi⟩ ⟨by omega, by omega⟩ m1))
          (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m1)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_src_le0) ?_
      by_cases hsrc_le : x.srcSize ≤ 0
      · rw [show decide (x.srcSize ≤ 0) = true by simp [hsrc_le]]
        refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
        have hev_m1 : Cstrategy.EvalSimpleRvalue ge e m1
            (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Vint (Wrd.repr 32 (-1))) :=
          ev_unop (.esr_val _ _) rfl
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_m1) ?_
        exact hret_neg rfl (-1) (Or.inl rfl)
      · -- Both `0 < x.srcSize` and `0 < x.outputSize`!
        have hsrcPos : 0 < x.srcSize := by omega
        rw [show decide (x.srcSize ≤ 0) = false by simp [hsrc_le]]
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        obtain ⟨hsrc_len, hSrc0, hsrcBound⟩ := hsrc_valid hsrcPos
        obtain ⟨hW0, hdstBound0⟩ := hout_valid houtPos
        have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
        have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact hdstBound0
        have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ hW0 (by omega)).2
        have hPre1 : BytesIn m1 x.bDst (lowPrefixOff x) x.prefixBytes :=
          hlink0.bytesIn hwf₀ hpre0 fun _ _ _ => ⟨hbDst_lt, fun h => h.elim⟩
        have hbSrc_lt : x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ hSrc0 (by omega)).2
        have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
          hlink0.bytesIn hwf₀ hSrc0 fun _ _ _ => ⟨hbSrc_lt, fun h => h.elim⟩
        have hW1 : Mem.rangePerm m1 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true := by
          rw [hcap_eq]
          exact hlink0.rangePerm hwf₀ hW0 fun _ _ _ => trivial
        have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) := by
          simpa using hPre1
        -- Steps 3, 4: two `(void)0` asserts
        refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
        refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
        -- Step 5: `ip = (const BYTE*)src;` (slot 11)
        refine wp_det det_seq (wp_det det_do ?_)
        refine wp_set_loc_at' (C := id) rfl hL0 (x := 5714) (by decide) rfl rfl rfl rfl
          (ev_cast hev_src rfl) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hwf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 : Mem.rangePerm m2 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 6: `iend = ip + srcSize;` (slot 12)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ip2 := ev_loc_of_getElem? hL2 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_srcSz2 := ev_loc_of_getElem? hL2 (x := 5398016345820) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_iend : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bSrc (Ptrofs.repr x.srcOff)) T3 (.Vint (Wrd.repr 32 x.srcSize)) T17 m2 =
            some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + x.srcBytes.length))) := by
          have h := semAdd_T3_int ge.genvCenv (b := x.bSrc) (s := x.srcOff) (d := x.srcSize) ⟨hsrc_lo, hsrc_hi⟩ m2
          have heq : (x.srcOff : Int) + x.srcSize = ((x.srcOff + x.srcBytes.length : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 20280210) (by decide) rfl rfl rfl rfl
          (ev_binop hev_ip2 hev_srcSz2 hadd_iend) rfl rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hwf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 : Mem.rangePerm m3 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 7: `op = (BYTE*)dst;` (slot 13)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_dst3 := ev_loc_of_getElem? hL3 (x := 382733) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_set_loc_at' (C := id) rfl hL3 (x := 5720) (by decide) rfl rfl rfl rfl
          (ev_cast hev_dst3 rfl) rfl rfl fun m4 hL4 hst4 => ?_
        have hlink4 := local_store_link hst4
        have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
        have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
        have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
        have hConsts4 : Lz4Consts m4 :=
          consts_of_local_store hwf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
        have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
        have hHist4 : BytesIn m4 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
        have hW4 : Mem.rangePerm m4 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 8: `oend = op + outputSize;` (slot 14)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_op4 := ev_loc_of_getElem? hL4 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_outSz4 := ev_loc_of_getElem? hL4 (x := 1415057615261915032) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_oend : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bDst (Ptrofs.repr x.dstOff)) T3 (.Vint (Wrd.repr 32 x.outputSize)) T17 m4 =
            some (.Vptr x.bDst (Ptrofs.repr (x.dstOff + outCap x))) := by
          have h := semAdd_T3_int ge.genvCenv (b := x.bDst) (s := x.dstOff) (d := x.outputSize) ⟨hout_lo, hout_hi⟩ m4
          have heq : (x.dstOff : Int) + x.outputSize = ((x.dstOff + outCap x : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_set_loc_at' (C := id) rfl hL4 (x := 20280216) (by decide) rfl rfl rfl rfl
          (ev_binop hev_op4 hev_outSz4 hadd_oend) rfl rfl fun m5 hL5 hst5 => ?_
        have hlink5 := local_store_link hst5
        have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
        have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hlink5
        have hnext5 : m₀.nextblock + 36 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
        have hConsts5 : Lz4Consts m5 :=
          consts_of_local_store hwf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
        have hSrc5 : BytesIn m5 x.bSrc x.srcOff x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
        have hHist5 : BytesIn m5 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
        have hW5 : Mem.rangePerm m5 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 9: `dictEnd = (dictStart == NULL) ? NULL : dictStart + dictSize;` (slot 15)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ds5 := ev_loc_of_getElem? hL5 (x := 26296639336793229) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ds_null : Cstrategy.EvalSimpleRvalue ge e m5
            (.Ebinop .Oeq (.Evalof (.Evar 26296639336793229 T3) T3)
              (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) T17) (Val.ofBool true) :=
          ev_binop hev_ds5 (ev_cast (.esr_val _ _) rfl) rfl
        refine wp_condition_at (C := fun r => .Eassign (.Evar 5316774511757 T3) r T3)
          rfl hev_ds_null (b := true) rfl ?_
        refine wp_paren_at (C := fun r => .Eassign (.Evar 5316774511757 T3) r T3)
          rfl (ev_cast (.esr_val _ _) rfl) rfl ?_
        refine wp_set_loc_at' (C := id) rfl hL5 (x := 5316774511757) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m6 hL6 hst6 => ?_
        have hlink6 := local_store_link hst6
        have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
        have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
        have hnext6 : m₀.nextblock + 36 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
        have hConsts6 : Lz4Consts m6 :=
          consts_of_local_store hwf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
        have hSrc6 : BytesIn m6 x.bSrc x.srcOff x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
        have hHist6 : BytesIn m6 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
        have hW6 : Mem.rangePerm m6 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 10: `checkOffset = (dict != 1) && (dictSize < 64 KB);` (slot 16) -> `dict == 0`, `dictSize == 0` -> `1`!
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_dict6 := ev_loc_of_getElem? hL6 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_dict_ne1 : Cstrategy.EvalSimpleRvalue ge e m6
            (.Ebinop .One (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
            (Val.ofBool true) :=
          ev_binop hev_dict6 (.esr_val _ _) rfl
        refine wp_seqand_at (C := fun r => .Eassign (.Evar 107481849862433072204 T17) r T17)
          rfl hev_dict_ne1 (b := true) rfl ?_
        have hev_dsz6 := ev_loc_of_getElem? hL6 (x := 345473050526861) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_64k_6 : Cstrategy.EvalSimpleRvalue ge e m6
            (.Ecast (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
              (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17) T17)
            (.Vint (Wrd.repr 32 65536)) :=
          ev_cast (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl) rfl
        have hev_dsz_lt : Cstrategy.EvalSimpleRvalue ge e m6
            (.Ebinop .Olt (.Evalof (.Evar 345473050526861 T8) T8)
              (.Ecast (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
                (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17) T17) T17)
            (Val.ofBool true) :=
          ev_binop hev_dsz6 hev_64k_6 rfl
        refine wp_paren_at (C := fun r => .Eassign (.Evar 107481849862433072204 T17) r T17)
          rfl hev_dsz_lt rfl ?_
        refine wp_set_loc_at' (C := id) rfl hL6 (x := 107481849862433072204) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m7 hL7 hst7 => ?_
        have hlink7 := local_store_link hst7
        have hwf7 : Mem.Wf m7 := Mem.wf_store_of_success hwf6 hst7
        have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hlink7
        have hnext7 : m₀.nextblock + 36 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
        have hConsts7 : Lz4Consts m7 :=
          consts_of_local_store hwf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
        have hSrc7 : BytesIn m7 x.bSrc x.srcOff x.srcBytes := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
        have hHist7 : BytesIn m7 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
        have hW7 : Mem.rangePerm m7 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 11: `match = NULL;` (slot 21)
        refine wp_det det_seq (wp_det det_do ?_)
        refine wp_set_loc_at' (C := id) rfl hL7 (x := 1362219670) (by decide) rfl rfl rfl rfl
          (ev_cast (.esr_val _ _) rfl) rfl rfl fun m7m hL7m hst7m => ?_
        have hlink7m := local_store_link hst7m
        have hwf7m : Mem.Wf m7m := Mem.wf_store_of_success hwf7 hst7m
        have hK7m : PermsGe (fun _ _ => True) m₀ m7m := pk_link hK7 hlink7m
        have hnext7m : m₀.nextblock + 36 ≤ m7m.nextblock := Nat.le_trans hnext7 hlink7m.unch.nextblock
        have hConsts7m : Lz4Consts m7m :=
          consts_of_local_store hwf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst7m
        have hSrc7m : BytesIn m7m x.bSrc x.srcOff x.srcBytes := hlink7m.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
        have hHist7m : BytesIn m7m x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink7m.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
        have hW7m : Mem.rangePerm m7m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink7m.rangePerm hwf7 hW7 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 12: `seqIp = NULL;` (slot 24)
        refine wp_det det_seq (wp_det det_do ?_)
        refine wp_set_loc_at' (C := id) rfl hL7m (x := 1504813980) (by decide) rfl rfl rfl rfl
          (ev_cast (.esr_val _ _) rfl) rfl rfl fun m8 hL8 hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7m hst8
        have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7m hlink8
        have hnext8 : m₀.nextblock + 36 ≤ m8.nextblock := Nat.le_trans hnext7m hlink8.unch.nextblock
        have hConsts8 : Lz4Consts m8 :=
          consts_of_local_store hwf₀ hConsts0 hConsts7m (Nat.le_trans (Nat.le_add_right _ _) hnext7m) hst8
        have hSrc8 : BytesIn m8 x.bSrc x.srcOff x.srcBytes := hlink8.bytesIn hwf7m hSrc7m fun _ _ _ => hbSrc_lt
        have hHist8 : BytesIn m8 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink8.bytesIn hwf7m hHist7m fun _ _ _ => hbDst_lt
        have hW8 : Mem.rangePerm m8 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink8.rangePerm hwf7m hW7m fun _ _ _ => trivial
        have hseqIp8 : Mem.load .Mptr m8 (m₀.nextblock + 24) 0 = some (.Vlong (Wrd.repr 64 0)) := by
          have h := Mem.load_store_same (by bomega) hst8
          have hidx : idx fn_LZ4_decompress_generic 1504813980 = 24 := by decide
          rw [hidx] at h
          have hc0 : Val.loadResult .Mptr (.Vlong (castIntLong .Signed (Wrd.repr 32 0))) = .Vlong (Wrd.repr 64 0) := rfl
          rwa [hc0] at h
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 13: `seqOp = NULL;` (slot 25)
        refine wp_det det_seq (wp_det det_do ?_)
        refine wp_set_loc_at' (C := id) rfl hL8 (x := 1506386844) (by decide) rfl rfl rfl rfl
          (ev_cast (.esr_val _ _) rfl) rfl rfl fun m9 hL9_raw hst9 => ?_
        have hlink9 := local_store_link hst9
        have hwf9 : Mem.Wf m9 := Mem.wf_store_of_success hwf8 hst9
        have hK9 : PermsGe (fun _ _ => True) m₀ m9 := pk_link hK8 hlink9
        have hnext9 : m₀.nextblock + 36 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
        have hConsts9 : Lz4Consts m9 :=
          consts_of_local_store hwf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
        have hSrc9 : BytesIn m9 x.bSrc x.srcOff x.srcBytes := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
        have hHist9 : BytesIn m9 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
          hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
        have hW9 : Mem.rangePerm m9 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
          hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
        have hseqIp9 : Mem.load .Mptr m9 (m₀.nextblock + 24) 0 = some (.Vlong (Wrd.repr 64 0)) := by
          have hidx : idx fn_LZ4_decompress_generic 1506386844 = 25 := by decide
          exact load_unchanged (link_store_block hst9).unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ => by rw [hidx]; bomega) hseqIp8
        have hseqOp9 : Mem.load .Mptr m9 (m₀.nextblock + 25) 0 = some (.Vlong (Wrd.repr 64 0)) := by
          have h := Mem.load_store_same (by bomega) hst9
          have hidx : idx fn_LZ4_decompress_generic 1506386844 = 25 := by decide
          rw [hidx] at h
          have hc0 : Val.loadResult .Mptr (.Vlong (castIntLong .Signed (Wrd.repr 32 0))) = .Vlong (Wrd.repr 64 0) := rfl
          rwa [hc0] at h
        have hL9 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m9
            (frameNoDict x
              (some (x.srcOff + 0)) (some (x.srcOff + x.srcBytes.length))
              (some (x.dstOff + ([] : List UInt8).length)) (some (x.dstOff + outCap x))
              none none none none none none none) := by
          refine loc_weaken_vals hL9_raw rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 21 => exact hv
          | 17 | 18 | 19 | 20 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
            33 | 34 | 35 => cases hv
          | _ + 36 => cases hv
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Step 13: `(void)0` (`assert(lowPrefix <= op)`)
        refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
        -- We now have `all_labels_ok` available at all indices `< n`!
        have hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
            fn_LZ4_decompress_generic e (labelInv x e m₀) n :=
          fun k _ => all_labels_ok S hS hC x e m₀ hValid0 k
        -- Step 14: `if ((((oend - op < 64) | (iend - ip < (16 + 1 + 1 + 5)))) || ((dict == 2) && (dictEnd == NULL))) goto safe_decode;`
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_oend9 := ev_loc_of_getElem? hL9 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_op9 := ev_loc_of_getElem? hL9 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_iend9 := ev_loc_of_getElem? hL9 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ip9 := ev_loc_of_getElem? hL9 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hsub_o9 : ((x.dstOff : Int) + (outCap x : Int)) - ((x.dstOff : Int) + (([] : List UInt8).length : Int)) =
            (outCap x : Int) := by simp only [List.length_nil, Int.ofNat_zero]; omega
        have hsub_i9 : ((x.srcOff : Int) + (x.srcBytes.length : Int)) - ((x.srcOff : Int) + ((0 : Nat) : Int)) =
            (x.srcBytes.length : Int) := by omega
        have hev_23 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17)
              (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
              (.Eval (.Vint (Wrd.repr 32 5)) T17) T17)
            (.Vint (Wrd.repr 32 23)) :=
          ev_binop (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
            (.esr_val _ _) rfl
        have hev_lt64 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Olt (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
              (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
            (Val.ofBool (decide ((outCap x : Int) < 64))) := by
          have hsub := semSub_T3 ge.genvCenv m9 x.bDst ((x.dstOff : Int) + (outCap x : Int))
            ((x.dstOff : Int) + (([] : List UInt8).length : Int))
          rw [hsub_o9] at hsub
          exact ev_binop (ev_binop hev_oend9 hev_op9 hsub) (.esr_val _ _)
            (sem_i64_lt_i32 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ m9)
        have hev_lt23 : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Olt (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
              (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17)
                (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
                (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T17)
            (Val.ofBool (decide ((x.srcBytes.length : Int) < 23))) := by
          have hsub := semSub_T3 ge.genvCenv m9 x.bSrc ((x.srcOff : Int) + (x.srcBytes.length : Int))
            ((x.srcOff : Int) + ((0 : Nat) : Int))
          rw [hsub_i9] at hsub
          exact ev_binop (ev_binop hev_iend9 hev_ip9 hsub) hev_23
            (sem_i64_lt_i32 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ m9)
        let bSmall := decide ((outCap x : Int) < 64) || decide ((x.srcBytes.length : Int) < 23)
        have hev_or : Cstrategy.EvalSimpleRvalue ge e m9
            (.Ebinop .Oor
              (.Ebinop .Olt (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
                (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
              (.Ebinop .Olt (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
                (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17)
                  (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
                  (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T17) T17)
            (Val.ofBool bSmall) :=
          ev_binop hev_lt64 hev_lt23 (sem_or_ofBool ge.genvCenv _ _ m9)
        cases hbs : bSmall with
        | true =>
          -- Small input (< 23) or small output (< 64): `goto safe_decode;`!
          rw [hbs] at hev_or
          refine wp_seqor_at (C := id) rfl hev_or (b := true) rfl ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          exact wp_goto_lbl (lbl := lblSafeDecode) rfl (Nat.le_refl _) hLbl findLabel_safeDecode
            (by
              simp only [labelInv, ite_true]
              exact ⟨rfl, hsrcPos, houtPos, 0, [],
                ⟨by omega, by simp, Lz4Steps.refl 0 [], hHist9, hSrc9, hW9, hConsts9, hK9, hwf9, hnext9⟩,
                by omega, hL9⟩)
        | false =>
          -- Large buffers (`64 ≤ outCap x` and `23 ≤ x.srcBytes.length`): enter fast block!
          have hlarge : 64 ≤ outCap x ∧ 23 ≤ x.srcBytes.length := by
            have h12 := Bool.or_eq_false_iff.mp hbs
            exact ⟨by have := of_decide_eq_false h12.1; omega,
                   by have := of_decide_eq_false h12.2; omega⟩
          rw [hbs] at hev_or
          refine wp_seqor_at (C := id) rfl hev_or (b := false) rfl ?_
          have hev_dict9 := ev_loc_of_getElem? hL9 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_dict_ne2 : Cstrategy.EvalSimpleRvalue ge e m9
              (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
              (Val.ofBool false) :=
            ev_binop hev_dict9 (.esr_val _ _) rfl
          refine wp_seqand_at (C := fun r => .Eparen r typeBool T17) rfl hev_dict_ne2 (b := false) rfl ?_
          refine wp_paren_at (C := id) rfl (.esr_val _ _) rfl ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          -- Step 15: `if (dict == 2 && ...) goto safe_decode;` -> false!
          refine wp_det det_seq (wp_det det_if ?_)
          refine wp_seqand_at (C := id) rfl hev_dict_ne2 (b := false) rfl ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          -- Step 16 (`sFastBlock`): `fastIend = ...; fastOend = ...; dictFloor = ...; (void)dictFloor; if (...) do ... while (...);`
          refine wp_det det_seq ?_
          -- 16a: `fastIend = iend - (16 + 1 + 1 + 5);` (slot 26, `340245907620495`)
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_fi : Cstrategy.EvalSimpleRvalue ge e m9
              (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
                (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17)
                  (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
                  (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
              (.Vptr x.bSrc (Ptrofs.repr ((x.srcOff + x.srcBytes.length - 23 : Nat) : Int))) := by
            refine ev_binop hev_iend9 hev_23 ?_
            have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + x.srcBytes.length : Nat) : Int))
              (d := 23) ⟨by omega, by omega⟩ m9
            have heq : ((x.srcOff + x.srcBytes.length : Nat) : Int) - 23 =
                ((x.srcOff + x.srcBytes.length - 23 : Nat) : Int) := by omega
            rwa [heq] at h
          refine wp_set_loc_at' (C := id) rfl hL9 (x := 340245907620495) (by decide) rfl rfl rfl rfl
            hev_fi rfl rfl fun m9b hL9b hst9b => ?_
          have hlink9b := local_store_link hst9b
          have hwf9b : Mem.Wf m9b := Mem.wf_store_of_success hwf9 hst9b
          have hK9b : PermsGe (fun _ _ => True) m₀ m9b := pk_link hK9 hlink9b
          have hnext9b : m₀.nextblock + 36 ≤ m9b.nextblock := Nat.le_trans hnext9 hlink9b.unch.nextblock
          have hConsts9b : Lz4Consts m9b :=
            consts_of_local_store hwf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst9b
          have hSrc9b : BytesIn m9b x.bSrc x.srcOff x.srcBytes := hlink9b.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
          have hHist9b : BytesIn m9b x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
            hlink9b.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
          have hW9b : Mem.rangePerm m9b x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
            hlink9b.rangePerm hwf9 hW9 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- 16b: `fastOend = ((dict != 1 && ...) ? ... : (oend - 64));` (slot 27, `340246008283791`)
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_dict9b := ev_loc_of_getElem? hL9b (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_oend9b := ev_loc_of_getElem? hL9b (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_dict_ne1 : Cstrategy.EvalSimpleRvalue ge e m9b
              (.Ebinop .One (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
              (Val.ofBool true) :=
            ev_binop hev_dict9b (.esr_val _ _) rfl
          -- Shared continuation after computing `fastOend = lowPrefix + fastOendPos`:
          have hAfterFastOend : ∀ (fastOendPos : Nat),
              fastOendPos + 64 ≤ x.prefixBytes.length + outCap x →
              Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
                (.ExprState fn_LZ4_decompress_generic
                  (.Eassign (.Evar 340246008283791 T3)
                    (.Eval (.Vptr x.bDst (Ptrofs.repr (lowPrefixOff x + fastOendPos))) T3) T3)
                  (.Kdo (.Kseq (dropSeq 2 (headSeq 17 fn_LZ4_decompress_generic.fnBody))
                    (.Kseq (bodyTail 18) .Kstop))) e m9b) := by
            intro fastOendPos hfo_le
            refine wp_set_loc_at' (C := id) rfl hL9b (x := 340246008283791) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m10 hL10 hst10 => ?_
            have hlink10 := local_store_link hst10
            have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9b hst10
            have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9b hlink10
            have hnext10 : m₀.nextblock + 36 ≤ m10.nextblock := Nat.le_trans hnext9b hlink10.unch.nextblock
            have hConsts10 : Lz4Consts m10 :=
              consts_of_local_store hwf₀ hConsts0 hConsts9b (Nat.le_trans (Nat.le_add_right _ _) hnext9b) hst10
            have hSrc10 : BytesIn m10 x.bSrc x.srcOff x.srcBytes := hlink10.bytesIn hwf9b hSrc9b fun _ _ _ => hbSrc_lt
            have hHist10 : BytesIn m10 x.bDst (lowPrefixOff x) (x.prefixBytes ++ []) :=
              hlink10.bytesIn hwf9b hHist9b fun _ _ _ => hbDst_lt
            have hW10 : Mem.rangePerm m10 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
              hlink10.rangePerm hwf9b hW9b fun _ _ _ => trivial
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            have hL10_fast : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m10
                (frameNoDict x
                  (some (x.srcOff + 0)) (some (x.srcOff + x.srcBytes.length))
                  (some (x.dstOff + ([] : List UInt8).length)) (some (x.dstOff + outCap x))
                  none none none none none none
                  (some (lowPrefixOff x + fastOendPos))
                  (some (x.srcOff + x.srcBytes.length - 23))) := by
              refine loc_weaken_vals hL10 rfl fun i v hv => ?_
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 21 | 26 | 27 => exact hv
              | 17 | 18 | 19 | 20 | 22 | 23 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
              | _ + 36 => cases hv
            -- 17c: `if ((dict == noDict) && (incompleteInput == complete_input)) { status = LZ4_decompress_fastloop_noDict(...); }`
            refine wp_det det_seq (wp_det det_if ?_)
            have hev_dict10 := ev_loc_of_getElem? hL10_fast (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
            refine wp_seqand_at (C := id) (b := true) rfl (ev_binop hev_dict10 (.esr_val _ _) rfl) rfl ?_
            have hev_inc10 := ev_loc_of_getElem? hL10_fast (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
            refine wp_paren_at (C := id) rfl (ev_binop hev_inc10 (.esr_val _ _) rfl) rfl ?_
            refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
            have cell_va : ∀ (j : Nat) (hj : j < (decls fn_LZ4_decompress_generic).length)
                (ch : MemoryChunk), ch.size = 8 → sizeof ge.genvCenv (decls fn_LZ4_decompress_generic)[j].2 = 8 →
                Mem.validAccess m10 ch (m₀.nextblock + j) 0 .Writable = true := by
              intro j hj ch hchsz hsz
              obtain ⟨hbk, _⟩ := hL10_fast.frame.blk j hj
              unfold Mem.validAccess
              refine Bool.and_eq_true_iff.2 ⟨(rangePerm_iff m10 _ .Cur .Writable 0 (0 + ch.size)).2 fun o h1 h2 => ?_, by
                cases ch <;> simp [MemoryChunk.size] at hchsz ⊢ <;> decide⟩
              exact perm_of_freeable (hbk.perm o h1 (by rw [hsz]; omega))
            obtain ⟨hip_ld10, hip_va10⟩ := ip_cell_of_loc hL10_fast (bSrc := x.bSrc) (ipOff := x.srcOff + 0) rfl
            obtain ⟨hop_ld10, hop_va10⟩ := op_cell_of_loc hL10_fast (bDst := x.bDst) (opOff := x.dstOff + ([] : List UInt8).length) rfl
            have hoff_va10 := cell_va 22 (by decide) .Mint64 rfl rfl
            have hml_va10 := cell_va 23 (by decide) .Mint64 rfl rfl
            have hValid10 : DecompressNoDictValid m10 x := by
              obtain ⟨_, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl, _, hsv, hov, hwS0, hwD0, hwL0, hdisj, hsb, hdb⟩ := hValid0
              have hw_pk : ∀ b o, Mem.weakValidPointer m₀ b o = true → Mem.weakValidPointer m10 b o = true := fun b o hw => by
                unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
                rcases Bool.or_eq_true_iff.1 hw with h | h
                · exact Bool.or_eq_true_iff.2 (Or.inl (hK10 _ _ .Cur .Nonempty trivial h))
                · exact Bool.or_eq_true_iff.2 (Or.inr (hK10 _ _ .Cur .Nonempty trivial h))
              refine ⟨hConsts10, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl,
                by simpa using hHist10, fun _ => ⟨(hsv hsrcPos).1, hSrc10, (hsv hsrcPos).2.2⟩,
                fun _ => ⟨by rw [← hcap_eq]; exact hW10, (hov houtPos).2⟩,
                hw_pk _ _ hwS0, hw_pk _ _ hwD0, hw_pk _ _ hwL0, hdisj, hsb, hdb⟩
            let flArgs : FastLoopNoDictArgs :=
              { x := x
                bIpPtr := m₀.nextblock + 11
                bOpPtr := m₀.nextblock + 13
                bOffPtr := m₀.nextblock + 22
                bMlPtr := m₀.nextblock + 23
                fastOendPos := fastOendPos }
            obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hwf₀
            have hev_fl_fn : Cstrategy.EvalSimpleRvalue ge e m10
                (.Evalof (.Evar 2231506141167357898561135112199148740267112741723459439 T44) T44)
                (.Vptr LZ4_decompress_fastloop_noDict_blk Ptrofs.zero) :=
              ev_ref (lv_global (hL10_fast.get_none (by decide)) symb_LZ4_decompress_fastloop_noDict) rfl rfl rfl
            have hev_a_ip : Cstrategy.EvalSimpleRvalue ge e m10 (.Eaddrof (.Evar 5714 T3) T37) (.Vptr (m₀.nextblock + 11) Ptrofs.zero) :=
              ev_addrof (lv_local (hL10_fast.get (by decide) rfl rfl))
            have hev_a_op : Cstrategy.EvalSimpleRvalue ge e m10 (.Eaddrof (.Evar 5720 T3) T37) (.Vptr (m₀.nextblock + 13) Ptrofs.zero) :=
              ev_addrof (lv_local (hL10_fast.get (by decide) rfl rfl))
            have hev_a_off : Cstrategy.EvalSimpleRvalue ge e m10 (.Eaddrof (.Evar 100100273112 T8) T40) (.Vptr (m₀.nextblock + 22) Ptrofs.zero) :=
              ev_addrof (lv_local (hL10_fast.get (by decide) rfl rfl))
            have hev_a_ml : Cstrategy.EvalSimpleRvalue ge e m10 (.Eaddrof (.Evar 5462 T8) T40) (.Vptr (m₀.nextblock + 23) Ptrofs.zero) :=
              ev_addrof (lv_local (hL10_fast.get (by decide) rfl rfl))
            have hev_v_iend := ev_loc_of_getElem? hL10_fast (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_v_oend := ev_loc_of_getElem? hL10_fast (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_v_fi := ev_loc_of_getElem? hL10_fast (x := 340245907620495) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_v_fo := ev_loc_of_getElem? hL10_fast (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_v_low := ev_loc_of_getElem? hL10_fast (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_fastloop_noDict) (sp := fastLoopNoDictSpec)
              (C := fun r => .Eassign (.Evar 99295209308 T17) r T17) rfl rfl hev_fl_fn
              (evl_cons hev_a_ip rfl (evl_cons hev_a_op rfl (evl_cons hev_v_iend rfl
                (evl_cons hev_v_oend rfl (evl_cons hev_v_fi rfl (evl_cons hev_v_fo rfl
                  (evl_cons hev_v_low rfl (evl_cons hev_a_off rfl (evl_cons hev_a_ml rfl evl_nil)))))))))
              (findFunct_ptr fptr_LZ4_decompress_fastloop_noDict) rfl
              (LZ4_decompress_fastloop_noDict_ok S hS hC) ?_
            refine ⟨flArgs, ?_, ?_⟩
            · dsimp only [fastLoopNoDictSpec]
              refine ⟨?_, hValid10, hsrcPos, houtPos, hlarge.2, hlarge.1, hfo_le,
                by dsimp [flArgs]; bomega, by dsimp [flArgs]; bomega, by dsimp [flArgs]; bomega,
                by dsimp [flArgs]; bomega, by dsimp [flArgs]; bomega, by dsimp [flArgs]; bomega,
                fun b hb => ?_,
                by simpa [flArgs, Nat.add_zero] using hip_ld10,
                by simpa [flArgs, Nat.add_zero] using hop_ld10,
                hip_va10, hop_va10, hoff_va10, hml_va10⟩
              · dsimp only [flArgs]
                have h1 : ((x.srcOff + x.srcBytes.length : Nat) : Int) = (x.srcOff : Int) + (x.srcBytes.length : Int) := by omega
                have h2 : ((x.dstOff + outCap x : Nat) : Int) = (x.dstOff : Int) + (outCap x : Int) := by omega
                have h3 : ((x.srcOff + x.srcBytes.length - 23 : Nat) : Int) = (x.srcOff : Int) + (x.srcBytes.length : Int) - 23 := by omega
                have h4 : ((lowPrefixOff x + fastOendPos : Nat) : Int) = (lowPrefixOff x : Int) + (fastOendPos : Int) := by omega
                simp only [h1, h2, h3, h4]
              · simp only [flArgs, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl | rfl | rfl <;>
                  exact ⟨by dsimp [flArgs]; bomega, by dsimp [flArgs]; bomega, by bomega, by bomega, by bomega⟩
            · intro t11 v11 m11 hpost11 _
              apply wp_mem_wf; intro hwf11
              dsimp only [fastLoopNoDictSpec, FastLoopNoDictPost] at hpost11
              rcases hpost11 with ⟨rfl, hmod11, hcases⟩
              have hK11 := pk_link hK10 hmod11
              have hnext11 : m₀.nextblock + 36 ≤ m11.nextblock := Nat.le_trans hnext10 hmod11.unch.nextblock
              have hConsts11 : Lz4Consts m11 := by
                have hP : ∀ b o, b < m₀.nextblock → b ≠ x.bDst → ¬ fastLoopNoDictModif flArgs b o := by
                  intro b o hblt hne h
                  rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · exact hne hEq
                exact ⟨fun i hi => load_unchanged hmod11.unch (by simp [Mem.validBlock]; bomega)
                    (fun _ _ _ => hP _ _ hInc_lt hbInc.symm) (hConsts10.inc32 i hi),
                  fun i hi => load_unchanged hmod11.unch (by simp [Mem.validBlock]; bomega)
                    (fun _ _ _ => hP _ _ hDec_lt hbDec.symm) (hConsts10.dec64 i hi),
                  load_unchanged hmod11.unch (by simp [Mem.validBlock]; bomega)
                    (fun _ _ _ => hP _ _ hRvl_lt hbRvl.symm) hConsts10.rvlErr⟩
              have hSrc11 : BytesIn m11 x.bSrc x.srcOff x.srcBytes :=
                hmod11.bytesIn hwf10 hSrc10 fun o ho1 ho2 h => by
                  rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, h1, h2⟩
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs, outFootprint] at hEq h1 h2
                    rcases hdisj hsrcPos houtPos with hne | hle | hge
                    · exact hne hEq
                    · omega
                    · rw [hcap_eq] at h2; omega
              have hW11 : Mem.rangePerm m11 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
                hmod11.rangePerm hwf10 hW10 (fun _ _ _ => trivial)
              have hL11_base : ∀ (vsNew : List (Option Val)),
                  vsNew.length = 36 →
                  (∀ i, i < 36 → i ∉ ([11, 13, 22, 23] : List Nat) →
                    ∀ w, vsNew[i]? = some (some w) →
                      (frameNoDict x (some (x.srcOff + 0)) (some (x.srcOff + x.srcBytes.length))
                        (some (x.dstOff + ([] : List UInt8).length)) (some (x.dstOff + outCap x))
                        none none none none none none
                        (some (lowPrefixOff x + fastOendPos)) (some (x.srcOff + x.srcBytes.length - 23)))[i]? = some (some w)) →
                  (∀ i (hi : i < 36), i ∈ ([11, 13, 22, 23] : List Nat) → ∀ w, vsNew[i]? = some (some w) →
                    ∃ ch, declChunk ge.genvCenv ((decls fn_LZ4_decompress_generic)[i]'hi).2 = some ch ∧
                      Mem.load ch m11 (m₀.nextblock + i) 0 = some w) →
                  Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m11 vsNew := by
                intro vsNew hlen hpres hupd
                refine ⟨⟨by rw [hlen]; rfl, fun i hi => ?_⟩,
                  Mem.unchangedOn_trans hL10_fast.fr (Mem.unchangedOn_mono hmod11.unch fun b o ⟨hb, hnotW⟩ _ h => ?_),
                  hL10_fast.wf₀, hnext11, hL10_fast.ent⟩
                · obtain ⟨hbk, hl'⟩ := hL10_fast.frame.blk i hi
                  have hv : Mem.validBlock m10 (m₀.nextblock + i) = true := by
                    have := hL10_fast.next; simp [Mem.validBlock]; bomega
                  by_cases hmem : i ∈ ([11, 13, 22, 23] : List Nat)
                  · refine ⟨⟨hbk.pos, fun o h1 h2 => hmod11.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
                    exact hupd i hi hmem w hw
                  · have hP : ∀ o, ¬ fastLoopNoDictModif flArgs (m₀.nextblock + i) o := by
                      intro o h
                      rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
                      · dsimp [flArgs] at hEq; apply hmem; simp; bomega
                      · dsimp [flArgs] at hEq; apply hmem; simp; bomega
                      · dsimp [flArgs] at hEq; apply hmem; simp; bomega
                      · dsimp [flArgs] at hEq; apply hmem; simp; bomega
                      · dsimp [flArgs, outFootprint] at hEq; bomega
                    refine ⟨⟨hbk.pos, fun o h1 h2 => hmod11.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
                    obtain ⟨ch, hcm, hld⟩ := hl' w (hpres i hi hmem w hw)
                    exact ⟨ch, hcm, load_unchanged hmod11.unch hv (fun _ _ _ => hP _) hld⟩
                · rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | hOut
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · dsimp [flArgs] at hEq; bomega
                  · exact hnotW hOut
              rcases hcases with ⟨err, herr, rfl⟩ | ⟨rfl, ipRel, out, hip_lt, hout_le, hsteps, hHist11, hldIp11, hldOp11⟩ |
                ⟨rfl, ipBefore, ipAfter, mid, lits, offset, ml, hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hoff_le,
                  hSteps11, hStep11, hHist11, hldIp11, hldOp11, hldOff11, hldMl11⟩
              · -- Case 1: `status = -1` or `-3` -> `return status;`
                have hL11 := hL11_base
                  (frameNoDict x none none none none none none none none none none none) rfl
                  (fun i _ _ _ hv => by
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 15 | 16 | 21 => exact hv
                    | 11 | 12 | 13 | 14 | 17 | 18 | 19 | 20 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
                      29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                    | _ + 36 => cases hv)
                  (fun i _ hmem _ hv => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl | rfl | rfl <;> cases hv)
                have hcast_err : semCast (.Vint (Wrd.repr 32 err)) T17 T17 m11 = some (.Vint (Wrd.repr 32 err)) := by
                  rcases herr with rfl | rfl <;> rfl
                refine wp_set_loc_at' (C := id) rfl hL11 (x := 99295209308) (by decide) rfl rfl rfl rfl
                  (.esr_val _ _) hcast_err rfl fun m12 hL12 hst12 => ?_
                have hK12 := pk_link hK11 (local_store_link hst12)
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                have hev_st12 := ev_loc_of_getElem? hL12 (x := 99295209308) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
                have hev_st12' : Cstrategy.EvalSimpleRvalue ge e m12
                    (.Evalof (.Evar 99295209308 T17) T17) (.Vint (Wrd.repr 32 err)) := by
                  rcases herr with rfl | rfl <;> simpa [Val.loadResult, castIntInt] using hev_st12
                -- `if (status == 2)` -> false
                refine wp_det det_seq (wp_det det_if ?_)
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
                  (hev := ev_binop hev_st12' (.esr_val _ _) (by rcases herr with rfl | rfl <;> rfl)) ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
                -- `if (status < 0)` -> true
                refine wp_det det_seq (wp_det det_if ?_)
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
                  (hev := ev_binop hev_st12' (.esr_val _ _) (by rcases herr with rfl | rfl <;> rfl)) ?_
                refine wp_det (det_val_if (b := true) rfl) ?_
                -- `if (incompleteInput)` -> false
                refine wp_det det_seq (wp_det det_if ?_)
                have hev_inc12 := ev_loc_of_getElem? hL12 (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc12) ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
                have hcast_err12 : semCast (.Vint (Wrd.repr 32 err)) T17 T17 m12 = some (.Vint (Wrd.repr 32 err)) := by
                  rcases herr with rfl | rfl <;> rfl
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_st12' hcast_err12) ?_
                apply wp_ret_loc' hL12 rfl hcast_err12
                intro m' hu' hu''
                exact ⟨rfl, ⟨err, by rcases herr with rfl | rfl <;> omega, by rcases herr with rfl | rfl <;> omega,
                  rfl, fun h => by rcases herr with rfl | rfl <;> omega⟩, ret_modif hL12 hK12 hu' hu''⟩
              · -- Case 2: `status = 0` (`LZ4_dec_ok`) -> `goto safe_decode;`
                have hL11 := hL11_base
                  (frameNoDict x (some (x.srcOff + ipRel)) (some (x.srcOff + x.srcBytes.length))
                    (some (x.dstOff + out.length)) (some (x.dstOff + outCap x))
                    none none none none none none none) rfl
                  (fun i _ hnot _ hv => by
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 21 => exact hv
                    | 11 => exact absurd (by simp) hnot
                    | 13 => exact absurd (by simp) hnot
                    | 17 | 18 | 19 | 20 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
                      29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                    | _ + 36 => cases hv)
                  (fun i _ hmem w hw => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl | rfl | rfl
                    · cases hw; exact ⟨.Mptr, rfl, hldIp11⟩
                    · cases hw; exact ⟨.Mptr, rfl, hldOp11⟩
                    · cases hw
                    · cases hw)
                refine wp_set_loc_at' (C := id) rfl hL11 (x := 99295209308) (by decide) rfl rfl rfl rfl
                  (.esr_val _ _) rfl rfl fun m12 hL12_raw hst12 => ?_
                have hlink12 := local_store_link hst12
                have hwf12 := Mem.wf_store_of_success hwf11 hst12
                have hK12 := pk_link hK11 hlink12
                have hnext12 : m₀.nextblock + 36 ≤ m12.nextblock := Nat.le_trans hnext11 hlink12.unch.nextblock
                have hConsts12 := consts_of_local_store hwf₀ hConsts0 hConsts11 (Nat.le_trans (Nat.le_add_right _ _) hnext11) hst12
                have hSrc12 := hlink12.bytesIn hwf11 hSrc11 (fun _ _ _ => hbSrc_lt)
                have hHist12 := hlink12.bytesIn hwf11 hHist11 (fun _ _ _ => hbDst_lt)
                have hW12 := hlink12.rangePerm hwf11 hW11 (fun _ _ _ => trivial)
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `if (status == 2)` -> false
                refine wp_det det_seq (wp_det det_if ?_)
                have hev_st12 := ev_loc_of_getElem? hL12_raw (x := 99295209308) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
                  (hev := ev_binop hev_st12 (.esr_val _ _) rfl) ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
                -- `if (status < 0)` -> false
                refine wp_det det_seq (wp_det det_if ?_)
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
                  (hev := ev_binop hev_st12 (.esr_val _ _) rfl) ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
                -- `goto safe_decode;`
                have hL12 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m12
                    (frameNoDict x (some (x.srcOff + ipRel)) (some (x.srcOff + x.srcBytes.length))
                      (some (x.dstOff + out.length)) (some (x.dstOff + outCap x))
                      none none none none none none none) := by
                  refine loc_weaken_vals hL12_raw rfl fun i v hv => ?_
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 21 => exact hv
                  | 17 | 18 | 19 | 20 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                  | _ + 36 => cases hv
                exact wp_goto_lbl (lbl := lblSafeDecode) rfl (Nat.le_refl _) hLbl findLabel_safeDecode
                  (by
                    simp only [labelInv, ite_true]
                    exact ⟨rfl, hsrcPos, houtPos, ipRel, out,
                      ⟨by dsimp [flArgs] at hip_lt; omega, hout_le, hsteps, hHist12, hSrc12, hW12, hConsts12, hK12, hwf12, hnext12⟩,
                      hip_lt, hL12⟩)
              · -- Case 3: `status = 2` (`LZ4_dec_safeMatch`) -> `goto safe_match_copy;`
                have hL11 := hL11_base
                  (frameNoDict x (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                    (some (x.dstOff + (mid ++ lits).length)) (some (x.dstOff + outCap x))
                    none none none none
                    (some offset) (some ml)
                    (some (lowPrefixOff x + fastOendPos)) (some (x.srcOff + x.srcBytes.length - 23))) rfl
                  (fun i _ hnot _ hv => by
                    match i with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 21 | 26 | 27 => exact hv
                    | 11 => exact absurd (by simp) hnot
                    | 13 => exact absurd (by simp) hnot
                    | 22 => exact absurd (by simp) hnot
                    | 23 => exact absurd (by simp) hnot
                    | 17 | 18 | 19 | 20 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                    | _ + 36 => cases hv)
                  (fun i _ hmem w hw => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    rcases hmem with rfl | rfl | rfl | rfl
                    · cases hw; exact ⟨.Mptr, rfl, hldIp11⟩
                    · cases hw; exact ⟨.Mptr, rfl, hldOp11⟩
                    · cases hw; exact ⟨.Mint64, rfl, hldOff11⟩
                    · cases hw; exact ⟨.Mint64, rfl, hldMl11⟩)
                refine wp_set_loc_at' (C := id) rfl hL11 (x := 99295209308) (by decide) rfl rfl rfl rfl
                  (.esr_val _ _) rfl rfl fun m12 hL12_raw hst12 => ?_
                have hlink12 := local_store_link hst12
                have hwf12 := Mem.wf_store_of_success hwf11 hst12
                have hK12 := pk_link hK11 hlink12
                have hnext12 : m₀.nextblock + 36 ≤ m12.nextblock := Nat.le_trans hnext11 hlink12.unch.nextblock
                have hConsts12 := consts_of_local_store hwf₀ hConsts0 hConsts11 (Nat.le_trans (Nat.le_add_right _ _) hnext11) hst12
                have hSrc12 := hlink12.bytesIn hwf11 hSrc11 (fun _ _ _ => hbSrc_lt)
                have hHist12 := hlink12.bytesIn hwf11 hHist11 (fun _ _ _ => hbDst_lt)
                have hW12 := hlink12.rangePerm hwf11 hW11 (fun _ _ _ => trivial)
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `if (status == 2) goto safe_match_copy;` -> true!
                refine wp_det det_seq (wp_det det_if ?_)
                have hev_st12 := ev_loc_of_getElem? hL12_raw (x := 99295209308) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
                refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
                  (hev := ev_binop hev_st12 (.esr_val _ _) rfl) ?_
                refine wp_det (det_val_if (b := true) rfl) ?_
                have hL12 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m12
                    (frameNoDict x (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                      (some (x.dstOff + (mid ++ lits).length)) (some (x.dstOff + outCap x))
                      none none none none
                      (some offset) (some ml)
                      (some (lowPrefixOff x + fastOendPos)) (some (x.srcOff + x.srcBytes.length - 23))) := by
                  refine loc_weaken_vals hL12_raw rfl fun i v hv => ?_
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
                    21 | 22 | 23 | 26 | 27 => exact hv
                  | 17 | 18 | 19 | 20 | 24 | 25 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                  | _ + 36 => cases hv
                exact wp_goto_lbl (lbl := lblSafeMatchCopy) rfl (Nat.le_refl _) hLbl findLabel_safeMatchCopy
                  (by
                    simp only [labelInv, show lblSafeMatchCopy ≠ lblSafeDecode by decide, ite_false, ite_true]
                    exact ⟨rfl, hsrcPos, houtPos, hlarge.2, hlarge.1,
                      ipBefore, ipAfter, mid, lits, offset, ml, lowPrefixOff x + fastOendPos,
                      hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hoff_le,
                      hSteps11, hStep11, hHist12, hSrc12, hW12, hConsts12, hK12, hwf12, hnext12, hL12⟩)
          -- Evaluate ternary `fastOend`
          refine wp_seqand_at
            (C := fun r => .Eassign (.Evar 340246008283791 T3) (.Econdition (.Eseqand r _ T17) _ _ T3) T3)
            rfl hev_dict_ne1 (b := true) rfl ?_
          have hev_inc9b := ev_loc_of_getElem? hL9b (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
          refine wp_paren_at
            (C := fun r => .Eassign (.Evar 340246008283791 T3) (.Econdition (.Eseqand r _ T17) _ _ T3) T3)
            rfl (ev_binop hev_inc9b (.esr_val _ _) rfl) rfl ?_
          refine wp_seqand_at
            (C := fun r => .Eassign (.Evar 340246008283791 T3) (.Econdition r _ _ T3) T3)
            rfl (.esr_val _ _) (b := true) rfl ?_
          have hev_low9b := ev_loc_of_getElem? hL9b (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_span9b : Cstrategy.EvalSimpleRvalue ge e m9b
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
              (.Vlong (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat))) := by
            have hsub : Cstrategy.EvalSimpleRvalue ge e m9b
                (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15)
                (.Vlong (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat))) := by
              refine ev_binop hev_oend9b hev_low9b ?_
              have h := semSub_T3 ge.genvCenv m9b x.bDst ((x.dstOff + outCap x : Nat) : Int) (lowPrefixOff x)
              rwa [show ((x.dstOff + outCap x : Nat) : Int) - (lowPrefixOff x : Int) =
                  ((x.prefixBytes.length + outCap x : Nat) : Int) by dsimp [lowPrefixOff]; omega] at h
            exact ev_cast hsub rfl
          have hev_65600 : Cstrategy.EvalSimpleRvalue ge e m9b
              (.Ebinop .Oadd (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
                (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
                (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
              (.Vint (Wrd.repr 32 65600)) :=
            ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl) (.esr_val _ _) rfl
          have hev_gt65600 : Cstrategy.EvalSimpleRvalue ge e m9b
              (.Ebinop .Ogt
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
                (.Ebinop .Oadd (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
                  (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
                  (.Eval (.Vint (Wrd.repr 32 64)) T17) T17) T17)
              (Val.ofBool (decide (65600 < x.prefixBytes.length + outCap x))) := by
            refine ev_binop hev_span9b hev_65600 ?_
            change semCmp .Cgt (.Vlong (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat))) T8
                (.Vint (Wrd.repr 32 65600)) T17 m9b = _
            unfold semCmp
            rw [show classifyCmp T8 T17 = CmpCase.default from rfl]
            unfold semBinarith
            rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
            dsimp only [binarithType]
            have hc1 : semCast (.Vlong (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat))) T8
                (.Tlong .Unsigned noattr) m9b = some (.Vlong (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat))) := rfl
            have hc2 : semCast (.Vint (Wrd.repr 32 65600)) T17 (.Tlong .Unsigned noattr) m9b =
                some (.Vlong (Wrd.repr 64 65600)) := rfl
            rw [hc1, hc2]; dsimp only
            congr 1
            show Val.ofBool (Wrd.cmpu .Cgt (Wrd.repr 64 (x.prefixBytes.length + outCap x : Nat)) (Wrd.repr 64 65600)) =
              Val.ofBool (decide (65600 < x.prefixBytes.length + outCap x))
            congr 1
            simp only [Wrd.cmpu, Wrd.ltu,
              LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ (x.prefixBytes.length + outCap x : Nat))
                (by omega : ((x.prefixBytes.length + outCap x : Nat) : Int) < 2 ^ 64),
              LibMem.unsigned_repr64 (by omega : (0 : Int) ≤ 65600) (by omega : (65600 : Int) < 2 ^ 64),
              show ((65600 : Int) < ((x.prefixBytes.length + outCap x : Nat) : Int)) ↔
                (65600 < x.prefixBytes.length + outCap x) by omega]
          by_cases hbig : 65600 < x.prefixBytes.length + outCap x
          · simp only [hbig, decide_true] at hev_gt65600
            refine wp_paren_at (C := fun r => .Eassign (.Evar 340246008283791 T3) (.Econdition r _ _ T3) T3)
              rfl hev_gt65600 rfl ?_
            refine wp_condition_at (C := fun r => .Eassign (.Evar 340246008283791 T3) r T3)
              rfl (.esr_val _ _) (b := true) rfl ?_
            have hev_fo_big : Cstrategy.EvalSimpleRvalue ge e m9b
                (.Ebinop .Oadd (.Evalof (.Evar 27383283869156885 T3) T3)
                  (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
                    (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17) T3)
                (.Vptr x.bDst (Ptrofs.repr (lowPrefixOff x + 65536))) := by
              refine ev_binop hev_low9b (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl) ?_
              have h := semAdd_T3_int ge.genvCenv (b := x.bDst) (s := (lowPrefixOff x : Int)) (d := 65536) ⟨by omega, by omega⟩ m9b
              rwa [show (lowPrefixOff x : Int) + 65536 = (lowPrefixOff x : Int) + (65536 : Int) by rfl] at h
            refine wp_paren_at (C := fun r => .Eassign (.Evar 340246008283791 T3) r T3) rfl hev_fo_big rfl ?_
            exact hAfterFastOend 65536 (by omega)
          · simp only [hbig, decide_false] at hev_gt65600
            refine wp_paren_at (C := fun r => .Eassign (.Evar 340246008283791 T3) (.Econdition r _ _ T3) T3)
              rfl hev_gt65600 rfl ?_
            refine wp_condition_at (C := fun r => .Eassign (.Evar 340246008283791 T3) r T3)
              rfl (.esr_val _ _) (b := false) rfl ?_
            have hev_fo_sm : Cstrategy.EvalSimpleRvalue ge e m9b
                (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Eval (.Vint (Wrd.repr 32 64)) T17) T3)
                (.Vptr x.bDst (Ptrofs.repr ((lowPrefixOff x : Int) + ((x.prefixBytes.length + outCap x - 64 : Nat) : Int)))) := by
              refine ev_binop hev_oend9b (.esr_val _ _) ?_
              have h := semSub_T3_int ge.genvCenv (b := x.bDst) (s := ((x.dstOff + outCap x : Nat) : Int))
                (d := 64) ⟨by omega, by omega⟩ m9b
              rwa [show ((x.dstOff + outCap x : Nat) : Int) - 64 =
                  ((lowPrefixOff x : Int) + ((x.prefixBytes.length + outCap x - 64 : Nat) : Int)) by
                dsimp [lowPrefixOff]; omega] at h
            refine wp_paren_at (C := fun r => .Eassign (.Evar 340246008283791 T3) r T3) rfl hev_fo_sm rfl ?_
            exact hAfterFastOend (x.prefixBytes.length + outCap x - 64) (by omega)

/-- Complete `Transport.SpecOK` for `LZ4_decompress_generic` (`noDict` / `withSmallPrefix`,
    full and partial, complete-input) on all inputs (valid and malicious). -/
theorem LZ4_decompress_generic_noDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_generic
      (decompressGenericNoDictSpec.full ge fdC_LZ4_decompress_generic) :=
  (LZ4_decompress_generic_noDict_body S hS hC).ok

/-! ## Public C API: `LZ4_decompress_safe` -/

/-- Body proof of `LZ4_decompress_safe` on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_safe_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe decompressSafeSpec := by
  rintro m₀ args x ⟨hpd_f, hpre_empty, rfl, hValid0⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_safe frameCheck_safe
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hlink0 := loc_entry_link hL_entry hK1
  loc_norm at hL_entry
  have hL0 := hL_entry.mono (W' := outFootprint x) (fun _ _ h => h.elim)
  have hValid1 : DecompressNoDictValid m1 x := by
    obtain ⟨hC0, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl, _, hsv, hov, hwS0, hwD0, hwL0, hdisj, hsb, hdb⟩ := hValid0
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
    have hw_pk : ∀ b o, Mem.weakValidPointer m₀ b o = true → Mem.weakValidPointer m1 b o = true := fun b o hw => by
      unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
      rcases Bool.or_eq_true_iff.1 hw with h | h
      · exact Bool.or_eq_true_iff.2 (Or.inl (hK1 _ _ .Cur .Nonempty trivial h))
      · exact Bool.or_eq_true_iff.2 (Or.inr (hK1 _ _ .Cur .Nonempty trivial h))
    refine ⟨⟨fun i hi => load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.inc32 i hi),
      fun i hi => load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.dec64 i hi),
      load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) hC0.rvlErr⟩,
      hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl,
      by rw [hpre_empty]; exact bytesIn_empty _ _ _,
      fun hp => by
        obtain ⟨hl, hb, hbd⟩ := hsv hp
        have hlt := (block_of_bytesIn hwf₀ hb (by omega)).2
        exact ⟨hl, hlink0.bytesIn hwf₀ hb (fun _ _ _ => ⟨hlt, fun h => h.elim⟩), hbd⟩,
      fun hp => by
        obtain ⟨hw, hbd⟩ := hov hp
        exact ⟨hlink0.rangePerm hwf₀ hw (fun _ _ _ => trivial), hbd⟩,
      hw_pk _ _ hwS0, hw_pk _ _ hwD0, hw_pk _ _ hwL0, hdisj, hsb, hdb⟩
  refine wp_det det_return_some ?_
  have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
      (.Evalof (.Evar 6489856504496496657884473816934140890991 T49) T49)
      (.Vptr LZ4_decompress_generic_blk Ptrofs.zero) :=
    ev_ref (lv_global (hL0.get_none (by decide)) symb_LZ4_decompress_generic) rfl rfl rfl
  have hev_s := ev_loc_of_getElem? hL0 (x := 83960391196) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_d := ev_loc_of_getElem? hL0 (x := 24494989) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_cs := ev_loc_of_getElem? hL0 (x := 23740726970973177583592972) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mo := ev_loc_of_getElem? hL0 (x := 25491411480898734753683030474101398) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_null : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) (.Vlong (Wrd.repr 64 0)) :=
    ev_cast (.esr_val _ _) rfl
  refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_generic) (sp := decompressGenericNoDictSpec)
    (C := id) rfl rfl hev_fn
    (evl_cons hev_s rfl (evl_cons hev_d rfl (evl_cons hev_cs rfl (evl_cons hev_mo rfl
      (evl_cons (.esr_val _ _) rfl (evl_cons (.esr_val _ _) rfl (evl_cons (ev_cast hev_d rfl) rfl
        (evl_cons hev_null rfl (evl_cons (.esr_val _ _) rfl
          (evl_cons (.esr_val _ _) rfl (evl_cons hev_null rfl evl_nil)))))))))))
    (findFunct_ptr fptr_LZ4_decompress_generic) rfl
    (LZ4_decompress_generic_noDict_ok S hS hC) ?_
  refine ⟨x, ?_, ?_⟩
  · dsimp only [decompressGenericNoDictSpec]
    refine ⟨?_, hValid1⟩
    simp only [partialInt, hpd_f, lowPrefixOff, hpre_empty, List.length_nil, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro t' v' m2 hpost2 _
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressGenericNoDictSpec] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hov0, _⟩ := hValid0
    have hL2 : Loc ge fn_LZ4_decompress_safe e m₀ (outFootprint x) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ ⟨hEq, h1, h2⟩ => by
        by_cases hp : 0 < x.outputSize
        · have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by omega)).2
          bomega
        · have hcap0 : outCap x = 0 := by unfold outCap; simp [hp]
          rw [hcap0] at h2; omega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    have hcast : semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) := by
      rfl
    apply wp_ret_loc' hL2 rfl hcast
    intro m' hu' hu''
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hret_le, out, hout_len, hdec, hout_in⟩ := hret_ok hge0
    refine ⟨hret_le, out, hout_len, hdec, ?_⟩
    by_cases hout_empty : out = []
    · subst hout_empty; exact bytesIn_empty _ _ _
    · have hp : 0 < x.outputSize := by
        by_cases hnp : 0 < x.outputSize
        · exact hnp
        · exfalso
          have hcap0 : outCap x = 0 := by unfold outCap; simp [hnp]
          have : out.length = 0 := by omega
          exact hout_empty (List.eq_nil_of_length_eq_zero this)
      have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by omega)).2
      exact hlink'.bytesIn hwf2 hout_in fun _ _ _ => Or.inl hbDst_lt

/-- Public `Transport.SpecOK` theorem for `LZ4_decompress_safe` on **all inputs**. -/
theorem LZ4_decompress_safe_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe
      (decompressSafeSpec.full ge fdC_LZ4_decompress_safe) :=
  (LZ4_decompress_safe_body S hS hC).ok

/-! ## Public C API: `LZ4_decompress_safe_partial` -/

/-- Body proof of `LZ4_decompress_safe_partial` on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_safe_partial_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_partial decompressSafePartialSpec := by
  rintro m₀ args y ⟨hpre_empty, rfl, hto_lo, hto_hi, hdc_lo, hdc_hi, hValid0⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  let x := y.toGeneric
  refine wp_entry_loc (c := ctx S hS) entryCheck_safe_partial frameCheck_safe_partial
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  loc_norm at hL_entry
  have hL0 := hL_entry.mono (W' := outFootprint x) (fun _ _ h => h.elim)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_to := ev_loc_of_getElem? hL0 (x := 97242018872090810406416790173) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dc := ev_loc_of_getElem? hL0 (x := 113513845048601073421) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 97242018872090810406416790173 T17) T17)
        (.Evalof (.Evar 113513845048601073421 T17) T17) T17)
      (Val.ofBool (decide (y.targetOutputSize < y.dstCapacity))) :=
    ev_binop hev_to hev_dc
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩) ⟨hto_lo, hto_hi⟩ ⟨hdc_lo, hdc_hi⟩ m1)
  have hafter_min : ∀ m_a (hL_a : Loc ge fn_LZ4_decompress_safe_partial e m₀ (outFootprint x) m_a
        [ some (.Vptr y.bSrc (Ptrofs.repr y.srcOff))
        , some (.Vptr y.bDst (Ptrofs.repr y.dstOff))
        , some (.Vint (Wrd.repr 32 y.srcSize))
        , some (.Vint (Wrd.repr 32 y.targetOutputSize))
        , some (.Vint (Wrd.repr 32 (min y.targetOutputSize y.dstCapacity))) ])
      (hK_a : PermsGe (fun _ _ => True) m₀ m_a)
      (hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a),
      Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_safe_partial .Sskip
          (.Kseq (dropSeq 1 fn_LZ4_decompress_safe_partial.fnBody) .Kstop) e m_a) := by
    intro m_a hL_a hK_a hlink_a
    have hValid_a : DecompressNoDictValid m_a x := by
      obtain ⟨hC0, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl, _, hsv, hov, hwS0, hwD0, hwL0, hdisj, hsb, hdb⟩ := hValid0
      obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
      have hw_pk : ∀ b o, Mem.weakValidPointer m₀ b o = true → Mem.weakValidPointer m_a b o = true := fun b o hw => by
        unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
        rcases Bool.or_eq_true_iff.1 hw with h | h
        · exact Bool.or_eq_true_iff.2 (Or.inl (hK_a _ _ .Cur .Nonempty trivial h))
        · exact Bool.or_eq_true_iff.2 (Or.inr (hK_a _ _ .Cur .Nonempty trivial h))
      refine ⟨⟨fun i hi => load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbInc hEq.symm⟩) (hC0.inc32 i hi),
        fun i hi => load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbDec hEq.symm⟩) (hC0.dec64 i hi),
        load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbRvl hEq.symm⟩) hC0.rvlErr⟩,
        hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl,
        by change BytesIn m_a y.bDst _ y.prefixBytes; rw [hpre_empty]; exact bytesIn_empty _ _ _,
        fun hp => by
          obtain ⟨hl, hb, hbd⟩ := hsv hp
          have hlt := (block_of_bytesIn hwf₀ hb (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp hl ⊢; omega)).2
          refine ⟨hl, hlink_a.bytesIn hwf₀ hb fun o h1 h2 => ⟨hlt, fun ⟨hEq, hd1, hd2⟩ => ?_⟩, hbd⟩
          by_cases hop : 0 < x.outputSize
          · have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [hop]
            rcases hdisj hp hop with hne | hle | hge
            · exact hne hEq
            · dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega
            · rw [hcap_eq] at hd2; dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega
          · have hcap0 : outCap x = 0 := by unfold outCap; simp [hop]
            rw [hcap0] at hd2; dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega,
        fun hp => by
          obtain ⟨hw, hbd⟩ := hov hp
          exact ⟨hlink_a.rangePerm hwf₀ hw (fun _ _ _ => trivial), hbd⟩,
        hw_pk _ _ hwS0, hw_pk _ _ hwD0, hw_pk _ _ hwL0, hdisj, hsb, hdb⟩
    refine wp_det det_skip_seq (wp_det det_return_some ?_)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m_a
        (.Evalof (.Evar 6489856504496496657884473816934140890991 T49) T49)
        (.Vptr LZ4_decompress_generic_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_a.get_none (by decide)) symb_LZ4_decompress_generic) rfl rfl rfl
    have hev_s := ev_loc_of_getElem? hL_a (x := 313052) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_d := ev_loc_of_getElem? hL_a (x := 382733) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_cs := ev_loc_of_getElem? hL_a (x := 23740726970973177583592972) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dc_a := ev_loc_of_getElem? hL_a (x := 113513845048601073421) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_null : Cstrategy.EvalSimpleRvalue ge e m_a
        (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) (.Vlong (Wrd.repr 64 0)) :=
      ev_cast (.esr_val _ _) rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_generic) (sp := decompressGenericNoDictSpec)
      (C := id) rfl rfl hev_fn
      (evl_cons hev_s rfl (evl_cons hev_d rfl (evl_cons hev_cs rfl (evl_cons hev_dc_a rfl
        (evl_cons (.esr_val _ _) rfl (evl_cons (.esr_val _ _) rfl (evl_cons (ev_cast hev_d rfl) rfl
          (evl_cons hev_null rfl (evl_cons (.esr_val _ _) rfl
            (evl_cons (.esr_val _ _) rfl (evl_cons hev_null rfl evl_nil)))))))))))
      (findFunct_ptr fptr_LZ4_decompress_generic) rfl
      (LZ4_decompress_generic_noDict_ok S hS hC) ?_
    refine ⟨x, ?_, ?_⟩
    · dsimp only [decompressGenericNoDictSpec]
      refine ⟨?_, hValid_a⟩
      simp only [x, DecompressPartialNoDictArgs.toGeneric, partialInt, lowPrefixOff, hpre_empty, List.length_nil,
        Nat.sub_zero, ↓reduceIte]
      rfl
    · intro t' v' m2 hpost2 _
      apply wp_mem_wf; intro hwf2
      dsimp only [decompressGenericNoDictSpec] at hpost2
      rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hov0, _⟩ := hValid0
      have hL2 : Loc ge fn_LZ4_decompress_safe_partial e m₀ (outFootprint x) m2 _ :=
        (loc_modifies hL_a hmod2.unch fun i _ _ ⟨hEq, h1, h2⟩ => by
          by_cases hp : 0 < x.outputSize
          · have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
            bomega
          · have hcap0 : outCap x = 0 := by unfold outCap; simp [hp]
            rw [hcap0] at h2; omega).mono
          fun _ _ h => by rcases h with h | h <;> exact h
      have hK2 := pk_link hK_a hmod2
      have hcast : semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) := by
        rfl
      apply wp_ret_loc' hL2 rfl hcast
      intro m' hu' hu''
      have hmod' := ret_modif hL2 hK2 hu' hu''
      have hlink' := ret_link hwf2 hu''
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
      obtain ⟨hret_le, out, hout_len, hdec, hout_in⟩ := hret_ok hge0
      refine ⟨hret_le, out, hout_len, hdec, ?_⟩
      by_cases hout_empty : out = []
      · subst hout_empty; exact bytesIn_empty _ _ _
      · have hp : 0 < x.outputSize := by
          by_cases hnp : 0 < x.outputSize
          · exact hnp
          · exfalso
            have hcap0 : outCap x = 0 := by unfold outCap; simp [hnp]
            have : out.length = 0 := by omega
            exact hout_empty (List.eq_nil_of_length_eq_zero this)
        have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
        exact hlink'.bytesIn hwf2 hout_in fun _ _ _ => Or.inl hbDst_lt
  by_cases hlt : y.targetOutputSize < y.dstCapacity
  · simp only [hlt, decide_true] at hev_lt
    refine wp_condition_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_lt (b := true) rfl ?_
    refine wp_paren_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_to rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL0 (x := 113513845048601073421) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl
      rfl fun m_a hL_a hst_a => ?_
    have hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a :=
      ⟨Mem.unchangedOn_trans (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h.1, fun f => f⟩)
        (Mem.unchangedOn_mono (local_store_link hst_a).unch fun _ _ h _ => h.1),
       pk_link hK1 (local_store_link hst_a)⟩
    have hmin_eq : min y.targetOutputSize y.dstCapacity = y.targetOutputSize := by omega
    rw [show idx fn_LZ4_decompress_safe_partial 113513845048601073421 = 4 by decide] at hL_a
    refine wp_det det_val_do (hafter_min m_a (by simpa [hmin_eq, Val.loadResult, castIntInt, List.set] using hL_a)
      (pk_link hK1 (local_store_link hst_a)) hlink_a)
  · simp only [hlt, decide_false] at hev_lt
    refine wp_condition_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_lt (b := false) rfl ?_
    refine wp_paren_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_dc rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL0 (x := 113513845048601073421) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl
      rfl fun m_a hL_a hst_a => ?_
    have hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a :=
      ⟨Mem.unchangedOn_trans (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h.1, fun f => f⟩)
        (Mem.unchangedOn_mono (local_store_link hst_a).unch fun _ _ h _ => h.1),
       pk_link hK1 (local_store_link hst_a)⟩
    have hmin_eq : min y.targetOutputSize y.dstCapacity = y.dstCapacity := by omega
    rw [show idx fn_LZ4_decompress_safe_partial 113513845048601073421 = 4 by decide] at hL_a
    refine wp_det det_val_do (hafter_min m_a (by simpa [hmin_eq, Val.loadResult, castIntInt, List.set] using hL_a)
      (pk_link hK1 (local_store_link hst_a)) hlink_a)

/-- Public `Transport.SpecOK` theorem for `LZ4_decompress_safe_partial` on **all inputs**. -/
theorem LZ4_decompress_safe_partial_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial
      (decompressSafePartialSpec.full ge fdC_LZ4_decompress_safe_partial) :=
  (LZ4_decompress_safe_partial_body S hS hC).ok

/-! ## Internal helper: `LZ4_decompress_safe_withSmallPrefix` -/

/-- Body proof of `LZ4_decompress_safe_withSmallPrefix` on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_safe_withSmallPrefix_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_withSmallPrefix decompressSafeWithSmallPrefixSpec := by
  rintro m₀ args x ⟨hpd_f, rfl, hValid0⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_safe_withSmallPrefix frameCheck_safe_withSmallPrefix
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hlink0 := loc_entry_link hL_entry hK1
  loc_norm at hL_entry
  have hL0 := hL_entry.mono (W' := outFootprint x) (fun _ _ h => h.elim)
  have hValid1 : DecompressNoDictValid m1 x := by
    obtain ⟨hC0, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl, hpre0, hsv, hov, hwS0, hwD0, hwL0, hdisj, hsb, hdb⟩ := hValid0
    obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
    have hw_pk : ∀ b o, Mem.weakValidPointer m₀ b o = true → Mem.weakValidPointer m1 b o = true := fun b o hw => by
      unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
      rcases Bool.or_eq_true_iff.1 hw with h | h
      · exact Bool.or_eq_true_iff.2 (Or.inl (hK1 _ _ .Cur .Nonempty trivial h))
      · exact Bool.or_eq_true_iff.2 (Or.inr (hK1 _ _ .Cur .Nonempty trivial h))
    refine ⟨⟨fun i hi => load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.inc32 i hi),
      fun i hi => load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.dec64 i hi),
      load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) hC0.rvlErr⟩,
      hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl,
      by
        by_cases hpe : x.prefixBytes = []
        · rw [hpe]; exact bytesIn_empty _ _ _
        · have hpos : 0 < x.prefixBytes.length := (by cases h : x.prefixBytes with | nil => exact absurd h hpe | cons _ _ => simp)
          have hlt := (block_of_bytesIn hwf₀ hpre0 hpos).2
          exact hlink0.bytesIn hwf₀ hpre0 (fun _ _ _ => ⟨hlt, fun h => h.elim⟩),
      fun hp => by
        obtain ⟨hl, hb, hbd⟩ := hsv hp
        have hlt := (block_of_bytesIn hwf₀ hb (by omega)).2
        exact ⟨hl, hlink0.bytesIn hwf₀ hb (fun _ _ _ => ⟨hlt, fun h => h.elim⟩), hbd⟩,
      fun hp => by
        obtain ⟨hw, hbd⟩ := hov hp
        exact ⟨hlink0.rangePerm hwf₀ hw (fun _ _ _ => trivial), hbd⟩,
      hw_pk _ _ hwS0, hw_pk _ _ hwD0, hw_pk _ _ hwL0, hdisj, hsb, hdb⟩
  obtain ⟨_, _, _, _, _, _, _, _, hpre_le0, _, _, hov0, _, _, _, _, _, hdb0⟩ := hValid0
  refine wp_det det_return_some ?_
  have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
      (.Evalof (.Evar 6489856504496496657884473816934140890991 T49) T49)
      (.Vptr LZ4_decompress_generic_blk Ptrofs.zero) :=
    ev_ref (lv_global (hL0.get_none (by decide)) symb_LZ4_decompress_generic) rfl rfl rfl
  have hev_s := ev_loc_of_getElem? hL0 (x := 83960391196) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_d := ev_loc_of_getElem? hL0 (x := 24494989) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_cs := ev_loc_of_getElem? hL0 (x := 23740726970973177583592972) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mo := ev_loc_of_getElem? hL0 (x := 370948863495219461100182) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ps := ev_loc_of_getElem? hL0 (x := 1415057619352872665) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Ecast (.Evalof (.Evar 24494989 T19) T19) T3)
        (.Evalof (.Evar 1415057619352872665 T8) T8) T3)
      (.Vptr x.bDst (Ptrofs.repr (lowPrefixOff x))) := by
    refine ev_binop (ev_cast hev_d rfl) hev_ps ?_
    have h := semSub_T3_u64 ge.genvCenv (b := x.bDst) (s := x.dstOff) (u := x.prefixBytes.length) (by omega) m1
    rwa [show (x.dstOff : Int) - (x.prefixBytes.length : Int) = (lowPrefixOff x : Int) by
      dsimp only [lowPrefixOff]; omega] at h
  have hev_null : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) (.Vlong (Wrd.repr 64 0)) :=
    ev_cast (.esr_val _ _) rfl
  refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_generic) (sp := decompressGenericNoDictSpec)
    (C := id) rfl rfl hev_fn
    (evl_cons hev_s rfl (evl_cons hev_d rfl (evl_cons hev_cs rfl (evl_cons hev_mo rfl
      (evl_cons (.esr_val _ _) rfl (evl_cons (.esr_val _ _) rfl (evl_cons hev_low rfl
        (evl_cons hev_null rfl (evl_cons (.esr_val _ _) rfl
          (evl_cons (.esr_val _ _) rfl (evl_cons hev_null rfl evl_nil)))))))))))
    (findFunct_ptr fptr_LZ4_decompress_generic) rfl
    (LZ4_decompress_generic_noDict_ok S hS hC) ?_
  refine ⟨x, ?_, ?_⟩
  · dsimp only [decompressGenericNoDictSpec]
    refine ⟨?_, hValid1⟩
    simp only [partialInt, hpd_f, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro t' v' m2 hpost2 _
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressGenericNoDictSpec] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    have hL2 : Loc ge fn_LZ4_decompress_safe_withSmallPrefix e m₀ (outFootprint x) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ ⟨hEq, h1, h2⟩ => by
        by_cases hp : 0 < x.outputSize
        · have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by omega)).2
          bomega
        · have hcap0 : outCap x = 0 := by unfold outCap; simp [hp]
          rw [hcap0] at h2; omega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    have hcast : semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) := by
      rfl
    apply wp_ret_loc' hL2 rfl hcast
    intro m' hu' hu''
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hret_le, out, hout_len, hdec, hout_in⟩ := hret_ok hge0
    refine ⟨hret_le, out, hout_len, hdec, ?_⟩
    by_cases hout_empty : out = []
    · subst hout_empty; exact bytesIn_empty _ _ _
    · have hp : 0 < x.outputSize := by
        by_cases hnp : 0 < x.outputSize
        · exact hnp
        · exfalso
          have hcap0 : outCap x = 0 := by unfold outCap; simp [hnp]
          have : out.length = 0 := by omega
          exact hout_empty (List.eq_nil_of_length_eq_zero this)
      have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by omega)).2
      exact hlink'.bytesIn hwf2 hout_in fun _ _ _ => Or.inl hbDst_lt

/-- `Transport.SpecOK` theorem for `LZ4_decompress_safe_withSmallPrefix` on **all inputs**. -/
theorem LZ4_decompress_safe_withSmallPrefix_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_withSmallPrefix
      (decompressSafeWithSmallPrefixSpec.full ge fdC_LZ4_decompress_safe_withSmallPrefix) :=
  (LZ4_decompress_safe_withSmallPrefix_body S hS hC).ok

/-! ## Internal helper: `LZ4_decompress_safe_partial_withSmallPrefix` -/

/-- Body proof of `LZ4_decompress_safe_partial_withSmallPrefix` on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_safe_partial_withSmallPrefix_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_partial_withSmallPrefix decompressSafePartialWithSmallPrefixSpec := by
  rintro m₀ args y ⟨rfl, hto_lo, hto_hi, hdc_lo, hdc_hi, hValid0⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  let x := y.toGeneric
  refine wp_entry_loc (c := ctx S hS) entryCheck_safe_partial_withSmallPrefix frameCheck_safe_partial_withSmallPrefix
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  loc_norm at hL_entry
  have hL0 := hL_entry.mono (W' := outFootprint x) (fun _ _ h => h.elim)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_to := ev_loc_of_getElem? hL0 (x := 97242018872090810406416790173) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dc := ev_loc_of_getElem? hL0 (x := 113513845048601073421) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 97242018872090810406416790173 T17) T17)
        (.Evalof (.Evar 113513845048601073421 T17) T17) T17)
      (Val.ofBool (decide (y.targetOutputSize < y.dstCapacity))) :=
    ev_binop hev_to hev_dc
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩) ⟨hto_lo, hto_hi⟩ ⟨hdc_lo, hdc_hi⟩ m1)
  have hafter_min : ∀ m_a (hL_a : Loc ge fn_LZ4_decompress_safe_partial_withSmallPrefix e m₀ (outFootprint x) m_a
        [ some (.Vptr y.bSrc (Ptrofs.repr y.srcOff))
        , some (.Vptr y.bDst (Ptrofs.repr y.dstOff))
        , some (.Vint (Wrd.repr 32 y.srcSize))
        , some (.Vint (Wrd.repr 32 y.targetOutputSize))
        , some (.Vint (Wrd.repr 32 (min y.targetOutputSize y.dstCapacity)))
        , some (.Vlong (Wrd.repr 64 y.prefixBytes.length)) ])
      (hK_a : PermsGe (fun _ _ => True) m₀ m_a)
      (hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a),
      Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_safe_partial_withSmallPrefix .Sskip
          (.Kseq (dropSeq 1 fn_LZ4_decompress_safe_partial_withSmallPrefix.fnBody) .Kstop) e m_a) := by
    intro m_a hL_a hK_a hlink_a
    have hValid_a : DecompressNoDictValid m_a x := by
      obtain ⟨hC0, hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl, hpre0, hsv, hov, hwS0, hwD0, hwL0, hdisj, hsb, hdb⟩ := hValid0
      obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
      have hw_pk : ∀ b o, Mem.weakValidPointer m₀ b o = true → Mem.weakValidPointer m_a b o = true := fun b o hw => by
        unfold Mem.weakValidPointer Mem.validPointer at hw ⊢
        rcases Bool.or_eq_true_iff.1 hw with h | h
        · exact Bool.or_eq_true_iff.2 (Or.inl (hK_a _ _ .Cur .Nonempty trivial h))
        · exact Bool.or_eq_true_iff.2 (Or.inr (hK_a _ _ .Cur .Nonempty trivial h))
      refine ⟨⟨fun i hi => load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbInc hEq.symm⟩) (hC0.inc32 i hi),
        fun i hi => load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbDec hEq.symm⟩) (hC0.dec64 i hi),
        load_unchanged hlink_a.unch (by simp [Mem.validBlock]; bomega)
          (fun _ _ _ => ⟨by bomega, fun ⟨hEq, _, _⟩ => hbRvl hEq.symm⟩) hC0.rvlErr⟩,
        hbInc, hbDec, hbRvl, hss1, hss2, hos1, hos2, hpl,
        by
          by_cases hpe : x.prefixBytes = []
          · rw [hpe]; exact bytesIn_empty _ _ _
          · have hpos : 0 < x.prefixBytes.length := (by cases h : x.prefixBytes with | nil => exact absurd h hpe | cons _ _ => simp)
            have hlt := (block_of_bytesIn hwf₀ hpre0 hpos).2
            exact hlink_a.bytesIn hwf₀ hpre0 fun o h1 h2 => ⟨hlt, fun ⟨_, hd1, _⟩ => by
              dsimp only [lowPrefixOff, x, DecompressPartialNoDictArgs.toGeneric] at h2 hpl hd1 ⊢; omega⟩,
        fun hp => by
          obtain ⟨hl, hb, hbd⟩ := hsv hp
          have hlt := (block_of_bytesIn hwf₀ hb (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp hl ⊢; omega)).2
          refine ⟨hl, hlink_a.bytesIn hwf₀ hb fun o h1 h2 => ⟨hlt, fun ⟨hEq, hd1, hd2⟩ => ?_⟩, hbd⟩
          by_cases hop : 0 < x.outputSize
          · have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [hop]
            rcases hdisj hp hop with hne | hle | hge
            · exact hne hEq
            · dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega
            · rw [hcap_eq] at hd2; dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega
          · have hcap0 : outCap x = 0 := by unfold outCap; simp [hop]
            rw [hcap0] at hd2; dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at *; omega,
        fun hp => by
          obtain ⟨hw, hbd⟩ := hov hp
          exact ⟨hlink_a.rangePerm hwf₀ hw (fun _ _ _ => trivial), hbd⟩,
        hw_pk _ _ hwS0, hw_pk _ _ hwD0, hw_pk _ _ hwL0, hdisj, hsb, hdb⟩
    obtain ⟨_, _, _, _, _, _, _, _, hpre_le0, _, _, hov0, _, _, _, _, _, hdb0⟩ := hValid0
    refine wp_det det_skip_seq (wp_det det_return_some ?_)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m_a
        (.Evalof (.Evar 6489856504496496657884473816934140890991 T49) T49)
        (.Vptr LZ4_decompress_generic_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_a.get_none (by decide)) symb_LZ4_decompress_generic) rfl rfl rfl
    have hev_s := ev_loc_of_getElem? hL_a (x := 83960391196) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_d := ev_loc_of_getElem? hL_a (x := 24494989) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_cs := ev_loc_of_getElem? hL_a (x := 23740726970973177583592972) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dc_a := ev_loc_of_getElem? hL_a (x := 113513845048601073421) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ps := ev_loc_of_getElem? hL_a (x := 1415057619352872665) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_low : Cstrategy.EvalSimpleRvalue ge e m_a
        (.Ebinop .Osub (.Ecast (.Evalof (.Evar 24494989 T19) T19) T3)
          (.Evalof (.Evar 1415057619352872665 T8) T8) T3)
        (.Vptr y.bDst (Ptrofs.repr (lowPrefixOff x))) := by
      refine ev_binop (ev_cast hev_d rfl) hev_ps ?_
      dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hpre_le0 hdb0
      have h := semSub_T3_u64 ge.genvCenv (b := y.bDst) (s := y.dstOff) (u := y.prefixBytes.length) (by omega) m_a
      rwa [show (y.dstOff : Int) - (y.prefixBytes.length : Int) = (lowPrefixOff x : Int) by
        dsimp only [lowPrefixOff, x, DecompressPartialNoDictArgs.toGeneric]; omega] at h
    have hev_null : Cstrategy.EvalSimpleRvalue ge e m_a
        (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) (.Vlong (Wrd.repr 64 0)) :=
      ev_cast (.esr_val _ _) rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_generic) (sp := decompressGenericNoDictSpec)
      (C := id) rfl rfl hev_fn
      (evl_cons hev_s rfl (evl_cons hev_d rfl (evl_cons hev_cs rfl (evl_cons hev_dc_a rfl
        (evl_cons (.esr_val _ _) rfl (evl_cons (.esr_val _ _) rfl (evl_cons hev_low rfl
          (evl_cons hev_null rfl (evl_cons (.esr_val _ _) rfl
            (evl_cons (.esr_val _ _) rfl (evl_cons hev_null rfl evl_nil)))))))))))
      (findFunct_ptr fptr_LZ4_decompress_generic) rfl
      (LZ4_decompress_generic_noDict_ok S hS hC) ?_
    refine ⟨x, ?_, ?_⟩
    · dsimp only [decompressGenericNoDictSpec]
      refine ⟨?_, hValid_a⟩
      simp only [x, DecompressPartialNoDictArgs.toGeneric, partialInt, ↓reduceIte]
      rfl
    · intro t' v' m2 hpost2 _
      apply wp_mem_wf; intro hwf2
      dsimp only [decompressGenericNoDictSpec] at hpost2
      rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
      have hL2 : Loc ge fn_LZ4_decompress_safe_partial_withSmallPrefix e m₀ (outFootprint x) m2 _ :=
        (loc_modifies hL_a hmod2.unch fun i _ _ ⟨hEq, h1, h2⟩ => by
          by_cases hp : 0 < x.outputSize
          · have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
            bomega
          · have hcap0 : outCap x = 0 := by unfold outCap; simp [hp]
            rw [hcap0] at h2; omega).mono
          fun _ _ h => by rcases h with h | h <;> exact h
      have hK2 := pk_link hK_a hmod2
      have hcast : semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) := by
        rfl
      apply wp_ret_loc' hL2 rfl hcast
      intro m' hu' hu''
      have hmod' := ret_modif hL2 hK2 hu' hu''
      have hlink' := ret_link hwf2 hu''
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
      obtain ⟨hret_le, out, hout_len, hdec, hout_in⟩ := hret_ok hge0
      refine ⟨hret_le, out, hout_len, hdec, ?_⟩
      by_cases hout_empty : out = []
      · subst hout_empty; exact bytesIn_empty _ _ _
      · have hp : 0 < x.outputSize := by
          by_cases hnp : 0 < x.outputSize
          · exact hnp
          · exfalso
            have hcap0 : outCap x = 0 := by unfold outCap; simp [hnp]
            have : out.length = 0 := by omega
            exact hout_empty (List.eq_nil_of_length_eq_zero this)
        have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hov0 hp).1 (by dsimp only [x, DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
        exact hlink'.bytesIn hwf2 hout_in fun _ _ _ => Or.inl hbDst_lt
  by_cases hlt : y.targetOutputSize < y.dstCapacity
  · simp only [hlt, decide_true] at hev_lt
    refine wp_condition_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_lt (b := true) rfl ?_
    refine wp_paren_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_to rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL0 (x := 113513845048601073421) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl
      rfl fun m_a hL_a hst_a => ?_
    have hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a :=
      ⟨Mem.unchangedOn_trans (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h.1, fun f => f⟩)
        (Mem.unchangedOn_mono (local_store_link hst_a).unch fun _ _ h _ => h.1),
       pk_link hK1 (local_store_link hst_a)⟩
    have hmin_eq : min y.targetOutputSize y.dstCapacity = y.targetOutputSize := by omega
    rw [show idx fn_LZ4_decompress_safe_partial_withSmallPrefix 113513845048601073421 = 4 by decide] at hL_a
    refine wp_det det_val_do (hafter_min m_a (by simpa [hmin_eq, Val.loadResult, castIntInt, List.set] using hL_a)
      (pk_link hK1 (local_store_link hst_a)) hlink_a)
  · simp only [hlt, decide_false] at hev_lt
    refine wp_condition_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_lt (b := false) rfl ?_
    refine wp_paren_at (C := fun r => .Eassign (.Evar 113513845048601073421 T17) r T17)
      rfl hev_dc rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL0 (x := 113513845048601073421) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl
      rfl fun m_a hL_a hst_a => ?_
    have hlink_a : Link (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) (fun _ _ => True) m₀ m_a :=
      ⟨Mem.unchangedOn_trans (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h.1, fun f => f⟩)
        (Mem.unchangedOn_mono (local_store_link hst_a).unch fun _ _ h _ => h.1),
       pk_link hK1 (local_store_link hst_a)⟩
    have hmin_eq : min y.targetOutputSize y.dstCapacity = y.dstCapacity := by omega
    rw [show idx fn_LZ4_decompress_safe_partial_withSmallPrefix 113513845048601073421 = 4 by decide] at hL_a
    refine wp_det det_val_do (hafter_min m_a (by simpa [hmin_eq, Val.loadResult, castIntInt, List.set] using hL_a)
      (pk_link hK1 (local_store_link hst_a)) hlink_a)

/-- `Transport.SpecOK` theorem for `LZ4_decompress_safe_partial_withSmallPrefix` on **all inputs**. -/
theorem LZ4_decompress_safe_partial_withSmallPrefix_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_withSmallPrefix
      (decompressSafePartialWithSmallPrefixSpec.full ge fdC_LZ4_decompress_safe_partial_withSmallPrefix) :=
  (LZ4_decompress_safe_partial_withSmallPrefix_body S hS hC).ok

end DecompressNoDict
end Lz4Proof
