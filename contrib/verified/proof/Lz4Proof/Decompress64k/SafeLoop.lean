import Lz4Proof.Decompress64k.Helpers

/-!
# Verification of `safe_decode` loop in `LZ4_decompress_generic` (`withPrefix64k`)

Proves:
- `safeAfterOffset_triple`: Steps 7..16 of `sSafeLoopBody` (`if (ml == 15)` variable-length
  match length decoding, `ml += 4`, and handoff to `safeMatchBody_triple`).
- `safeLoopBody_triple`: Full body of the `safe_decode` `while (1)` loop (2-stage shortcut,
  general literals + last-literals exit + `LZ4_wildCopy8` + `LZ4_readLE16`, then
  `safeAfterOffset_triple`).
- `safeWhile_triple`: `TripleG` for `sSafeWhile` via `tripleG_while`.
- `label_safeMatchCopyBody_ok`: `LabelsOK` obligation for `safe_match_copy_body:` via
  `conts_while2G`.
- `label_safeDecode_ok`: `LabelsOK` obligation for `safe_decode:` (clamped limits init +
  `safeWhile_triple` + `safe_after_while_ok`).
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Mid-sequence invariant (literals copied, offset read, `ml = token & 15`) -/

/-- State at step 7 of `sSafeLoopBody` (just before `if (ml == ML_MASK)`):
    literals `lits` have been copied after `mid`, `offset` (2 bytes `b0, b1`) has been read
    and `ip` advanced by 2 (`ipAfterOff < srcBytes.length`), and `ml` holds `token & 15`. -/
def SafeMidInv (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ (ipBefore ipAfterLL : Nat) (mid : List UInt8) (tok : UInt8) (ll : Nat)
      (b0 b1 : UInt8) (ip0 op0 : Nat) (lim : SafeLimits x ip0 op0),
      let lits := (x.srcBytes.drop ipAfterLL).take ll
      let ipAfterOff := ipAfterLL + ll + 2
      let offset := readLE16Nat b0 b1
      let ml0 := tok.toNat % 16
      ipBefore < x.srcBytes.length ∧
      x.srcBytes[ipBefore]? = some tok ∧
      DecodeLen x.srcBytes (tok.toNat / 16) (ipBefore + 1) ll ipAfterLL ∧
      ipAfterOff < x.srcBytes.length ∧
      x.srcBytes[ipAfterLL + ll]? = some b0 ∧
      x.srcBytes[ipAfterLL + ll + 1]? = some b1 ∧
      (mid ++ lits).length ≤ outCap x ∧
      Lz4Steps x.prefix64k x.srcBytes 0 [] ipBefore mid ∧
      BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) ∧
      BytesIn m x.bSrc x.srcOff x.srcBytes ∧
      Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
      Lz4Consts m ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 61 ≤ m.nextblock ∧
      ip0 ≤ x.srcOff + ipAfterOff ∧
      ∃ vs : List (Option Val),
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs ∧
        (∀ (i : Nat) (v : Val), (frame64k x
          (some (x.srcOff + ipAfterOff))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + (mid ++ lits).length))
          (some (x.dstOff + outCap x))
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some (x.dstOff + (mid ++ lits).length - offset))
          (some offset)
          (some ml0)
          none)[i]? = some (some v) → vs[i]? = some (some v))

/-! ## Steps 7..16 of `sSafeLoopBody`: `if (ml == ML_MASK) ...; ml += 4; safe_match_copy_body:` -/

theorem safeAfterOffset_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : Decompress64kValid m₀ x) :
    TripleG (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀)
      (SafeMidInv x e m₀)
      (dropSeq 7 sSafeLoopBody)
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀) := by
  intro k N hk hLbl hCont t m hP j hj
  rcases hP with ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfterLL, mid, tok, ll, b0, b1, ip0, op0, lim,
    hipB_lt, htok, hdecLL, hipOff_lt, hb0, hb1, hcur_le, hSteps, hHist, hSrc, hW, hConsts, hK,
    hwf, hnext, hip0_le, vs, hL_raw, hsub_vs⟩
  have hvalid0 := hvalid
  obtain ⟨hConsts0, _, _, _, _, _, _, _, h64, hpre_len, hpre0, hsrc_valid, hout_valid, _⟩ := hvalid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL_raw.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL_raw.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrc_end_bound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdst_end_bound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let lits := (x.srcBytes.drop ipAfterLL).take ll
  let ipAfterOff := ipAfterLL + ll + 2
  let offset := readLE16Nat b0 b1
  let ml0 := tok.toNat % 16
  have hoff_lt : offset < 65536 := by
    unfold offset readLE16Nat
    have := b0.toNat_lt; have := b1.toNat_lt; omega
  have hml0_lt : ml0 < 16 := Nat.mod_lt _ (by omega)
  let opCur := x.dstOff + (mid ++ lits).length
  let oendCur := x.dstOff + outCap x
  let iendCur := x.srcOff + x.srcBytes.length
  let matchCur := opCur - offset
  have hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
      (frame64k x
        (some (x.srcOff + ipAfterOff)) (some iendCur)
        (some opCur) (some oendCur)
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        (some matchCur) (some offset) (some ml0) none) :=
    loc_weaken_vals hL_raw rfl hsub_vs
  -- Shared continuation after step 7 (`if (ml == 15)`) with decoded `(mlNoMin, ipAfterML)`
  have hafter_ml_ext :
      ∀ (m_ : Mem) (mlNoMin ipAfterML : Nat) (vs_ : List (Option Val)),
        ipAfterML < x.srcBytes.length →
        ip0 ≤ x.srcOff + ipAfterML →
        DecodeLen x.srcBytes ml0 ipAfterOff mlNoMin ipAfterML →
        mlNoMin + 16 < 2 ^ 64 →
        BytesIn m_ x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) →
        BytesIn m_ x.bSrc x.srcOff x.srcBytes →
        Mem.rangePerm m_ x.bDst x.dstOff oendCur .Cur .Writable = true →
        Lz4Consts m_ →
        PermsGe (fun _ _ => True) m₀ m_ →
        Mem.Wf m_ →
        m₀.nextblock + 61 ≤ m_.nextblock →
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_ vs_ →
        (∀ (i : Nat) (v : Val), (frame64k x
          (some (x.srcOff + ipAfterML)) (some iendCur)
          (some opCur) (some oendCur)
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some matchCur) (some offset) (some mlNoMin) none)[i]? = some (some v) →
          vs_[i]? = some (some v)) →
        Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) j E0
          (.State fn_LZ4_decompress_generic (dropSeq 8 sSafeLoopBody) k e m_) := by
    intro m_ mlNoMin ipAfterML vs_ hipML_lt hip0_ml hdecML hml_bound
      hHist_ hSrc_ hW_ hConsts_ hK_ hwf_ hnext_ hL_raw_ hsub_
    have hL_ : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_
        (frame64k x
          (some (x.srcOff + ipAfterML)) (some iendCur)
          (some opCur) (some oendCur)
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some matchCur) (some offset) (some mlNoMin) none) :=
      loc_weaken_vals hL_raw_ rfl hsub_
    -- Step 8: `ml += 4;` (slot 23)
    refine wp_det det_seq (wp_det det_do ?_)
    have hml_add4 : semBinaryOperation ge.genvCenv .Oadd
        (.Vlong (Wrd.repr 64 mlNoMin)) T8 (.Vint (Wrd.repr 32 4)) T17 m_ =
        some (.Vlong (Wrd.repr 64 ((mlNoMin + 4 : Nat) : Int))) :=
      semAdd_u64_i32 ge.genvCenv (a := mlNoMin) (k := 4) (by omega) (by omega) m_
    refine wp_assignop_loc_at' (C := id) rfl hL_ (x := 5462) (by decide) rfl rfl rfl rfl rfl
      (.esr_val _ _) hml_add4 rfl fun m1 hL1 hst1 => ?_
    have hlink1 := local_store_link hst1
    have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf_ hst1
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK_ hlink1
    have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext_ hlink1.unch.nextblock
    have hConsts1 : Lz4Consts m1 :=
      consts_of_local_store hL_raw.wf₀ hConsts0 hConsts_ (Nat.le_trans (Nat.le_add_right _ _) hnext_) hst1
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf_ hSrc_ fun _ _ _ => hbSrc_lt
    have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink1.bytesIn hwf_ hHist_ fun _ _ _ => hbDst_lt
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink1.rangePerm hwf_ hW_ fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Step 9: `Slabel lblSafeMatchCopyBody ...` -> delegate directly to `safeMatchBody_kseq`!
    refine wp_det det_seq (wp_det det_label ?_)
    have hL_match : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
        (frame64k x
          (some (x.srcOff + ipAfterML)) (some iendCur)
          (some opCur) (some oendCur)
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some matchCur) (some offset) (some (mlNoMin + 4)) none) := by
      refine loc_weaken_vals hL1 rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
        17 | 18 | 19 | 20 | 21 | 22 => exact hv
      | 23 => exact hv
      | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
      | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 =>
        cases hv
      | _ + 61 => cases hv
    have hSeqStep : Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid ipAfterML
        (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset (mlNoMin + 4)) := by
      refine ⟨tok, ll, ipAfterLL, b0, b1, mlNoMin + 4, ipAfterML,
        hipB_lt, htok, hdecLL, by omega, hb0, hb1, ?_, by omega, by omega, ?_, rfl, rfl⟩
      · simpa [ml0, ipAfterOff] using hdecML
      · simp [hpre_len]; omega
    exact safeMatchBody_kseq S hS hC x e m₀ hvalid0 k N hk hLbl hCont E0 m1
      ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfterML, mid, lits, offset, mlNoMin + 4,
       ip0, op0, lim, hipML_lt, hcur_le, by omega, by omega, hoff_lt,
       hSteps, hSeqStep, hHist1, hSrc1, hW1, hConsts1, hK1, hwf1, hnext1, hip0_ml, hL_match⟩ j hj
  -- Step 7: `if (ml == 15)`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ml0 := ev_loc_of_getElem? hL (x := 5462) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  let isLong := decide (ml0 = 15)
  have hev_eq15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 5462 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
      (Val.ofBool isLong) :=
    ev_binop hev_ml0 hev_15 (sem_u64_eq_u32 ge.genvCenv (a := ml0) (u := 15) (by omega) (by omega) m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq15) ?_
  have hbv15 : boolVal (Val.ofBool isLong) T17 m = some isLong := by cases isLong <;> rfl
  refine wp_val_if hbv15 (fun hlong => ?_) (fun hshort => ?_)
  · -- `ml0 == 15`: call `addl__3 = read_variable_length(&ip, iendRvlMatch)`
    have hml15 : ml0 = 15 := of_decide_eq_true hlong
    refine wp_det det_seq (wp_det det_do ?_)
    obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc hL (by rfl)
    let rvlSlice := (x.srcBytes.drop ipAfterOff).take (lim.rm - (x.srcOff + ipAfterOff))
    have hrvl_len : rvlSlice.length = lim.rm - (x.srcOff + ipAfterOff) := by
      simp only [rvlSlice, List.length_take, List.length_drop]; have := lim.hrm_hi; omega
    have hrvl_in : BytesIn m x.bSrc ((x.srcOff + ipAfterOff : Nat) : Int) rvlSlice := by
      have hw := bytesIn_window hSrc ipAfterOff (lim.rm - (x.srcOff + ipAfterOff)) (by
        have := lim.hrm_hi; omega)
      have hoff : (x.srcOff : Int) + (ipAfterOff : Int) = ((x.srcOff + ipAfterOff : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hw_ip : Mem.weakValidPointer m x.bSrc (x.srcOff + ipAfterOff) = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    have hw_rm : Mem.weakValidPointer m x.bSrc lim.rm = true :=
      weakValid_of_bytesIn hSrc (by have := lim.hrm_lo; omega) (by have := lim.hrm_hi; omega) (by omega)
    have hrvl_blk_ne : m₀.nextblock + 11 ≠ rvl_error_blk := by
      obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
    have hrvl_src_ne : m₀.nextblock + 11 ≠ x.bSrc := by bomega
    have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
      rw [hrvl_len]; have := lim.hrm_hi; have hsz := (hsrc_valid hsrcPos).1
      unfold rvlErrorVal; omega
    csp_call (read_variable_length_ok S hS)
    refine ⟨⟨m₀.nextblock + 11, 0, x.bSrc, x.srcOff + ipAfterOff, lim.rm, rvlSlice⟩, ?_, ?_⟩
    · spec_open
      exact ⟨rfl, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts.rvlErr, hrvl_in, hrvl_len,
        hw_ip, hw_rm, by omega, by omega, by have := lim.hrm_hi; omega, hrvl_bound⟩
    · intro t' v' m1 hpost1 _
      apply wp_mem_wf; intro hwf1
      dsimp only [readVarLenSpecC] at hpost1
      rcases hpost1 with ⟨rfl, hmod1, hres⟩
      have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hmod1
      have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
      have hConsts1 : Lz4Consts m1 := by
        obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
        refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
        · exact load_unchanged hmod1.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts.inc32 i hi)
        · exact load_unchanged hmod1.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts.dec64 i hi)
        · exact load_unchanged hmod1.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts.rvlErr
      have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
        hmod1.bytesIn hwf hSrc fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
        hmod1.bytesIn hwf hHist fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod1.rangePerm hwf hW fun _ _ _ => trivial
      cases hrvl_spec : readVarLenSpec rvlSlice with
      | none =>
        rw [hrvl_spec] at hres
        rcases hres with ⟨rfl, hip_ld1⟩
        have hip_ld1' : Mem.load .Mptr m1 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr ((max (x.srcOff + ipAfterOff) lim.rm : Nat) : Int))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld1
          have hm : max ((x.srcOff : Int) + (ipAfterOff : Int)) (lim.rm : Int) =
              ((max (x.srcOff + ipAfterOff) lim.rm : Nat) : Int) := by omega
          rw [← hm]
          exact hip_ld1
        have hL1 := loc_of_rvl_ip hL hmod1 hip_ld1'
        -- Assign `rvl_error` to `addl__5` (slot 59)
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 4809261634378) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl__5 == rvl_error) goto _output_error;` -> true!
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a3 := ev_loc_of_getElem? hL2 (x := 4809261634378) (ty := T8)
          (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (hL2.get_none (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m2 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts2.rvlErr)
        have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oeq (.Evalof (.Evar 4809261634378 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17)
            (Val.ofBool true) := by
          have h := sem_u64_eq ge.genvCenv (a := rvlErrorVal) (b := rvlErrorVal)
            (by unfold rvlErrorVal; omega) (by unfold rvlErrorVal; omega) m2
          simpa using ev_binop hev_a3 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact wp_goto_lbl (lbl := lblOutputError) (by simpa [callCont] using hk) hj hLbl
          findLabel_outputError
          (by
            simp only [labelInv, show lblOutputError ≠ lblSafeDecode by decide,
              show lblOutputError ≠ lblSafeMatchCopy by decide,
              show lblOutputError ≠ lblSafeMatchCopyBody by decide, ite_false, ite_true]
            exact ⟨rfl, _, hL2, rfl, hK2, hwf2, hnext2⟩)
      | some p =>
        rcases p with ⟨addl, consumed⟩
        rw [hrvl_spec] at hres
        rcases hres with ⟨rfl, hip_ld1⟩
        obtain ⟨hc1, hcle, haddl_lt⟩ := readVarLenSpec_bounds hrvl_spec
        have hcons_pos : 1 ≤ consumed := hc1
        have hrm_gt : x.srcOff + ipAfterOff < lim.rm := by omega
        have hrm_le6 : lim.rm ≤ iendCur - 6 := by
          rcases lim.hrm_eq with h | h
          · exact h
          · exfalso; omega
        have hipML_lt : ipAfterOff + consumed < x.srcBytes.length := by omega
        have haddl_bound : addl < rvlErrorVal := by
          rw [hrvl_len] at hcle; omega
        have hip_ld1' : Mem.load .Mptr m1 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterOff + consumed)))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld1
          simpa [Int.add_assoc] using hip_ld1
        have hL1 := loc_of_rvl_ip hL hmod1 hip_ld1'
        -- Assign `addl` to `addl__5` (slot 59)
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 4809261634378) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl__5 == rvl_error)` -> false since `addl < rvlErrorVal`
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a3 := ev_loc_of_getElem? hL2 (x := 4809261634378) (ty := T8)
          (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (hL2.get_none (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m2 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts2.rvlErr)
        have haddl_lt64 : addl < 2 ^ 64 := by unfold rvlErrorVal at haddl_bound; omega
        have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oeq (.Evalof (.Evar 4809261634378 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17)
            (Val.ofBool false) := by
          have h := sem_u64_eq ge.genvCenv (a := addl) (b := rvlErrorVal)
            haddl_lt64 (by unfold rvlErrorVal; omega) m2
          have hne : decide (addl = rvlErrorVal) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hne] at h
          exact ev_binop hev_a3 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `ml += addl__5;` (slot 23)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_a3_2 := ev_loc_of_getElem? hL2 (x := 4809261634378) (ty := T8)
          (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5462) (by decide) rfl rfl rfl rfl rfl
          hev_a3_2 (sem_u64_add ge.genvCenv m2) rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 61 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (unlikely(ml > (size_t)(-1) - (4 + (2*8 - 4)))) goto _output_error;` -> false!
        -- Because `ml = 15 + addl < 15 + 255 * srcSize < 2^40 << 2^64 - 17`!
        have hml_sum_small : ml0 + addl < rvlErrorVal - 16 := by
          have hsz := (hsrc_valid hsrcPos).1
          rw [hrvl_len] at hcle
          unfold rvlErrorVal; omega
        refine wp_det det_if ?_
        have hev_ml3 := ev_loc_of_getElem? hL3 (x := 5462) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_neg1 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
            (.Vlong (Wrd.repr 64 (-1))) :=
          ev_cast (ev_unop (.esr_val _ _) rfl) rfl
        have hev_16 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
              (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17)
            (.Vint (Wrd.repr 32 16)) :=
          ev_binop (.esr_val _ _) (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl
        have hev_lim16 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
              (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
                (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                  (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17) T8)
            (.Vlong (Wrd.repr 64 ((rvlErrorVal - 16 : Nat) : Int))) :=
          ev_binop hev_neg1 hev_16 (sem_u64_sub_neg1 ge.genvCenv (k := 16) (by omega) m3)
        have hml_sum_lt64 : ml0 + addl < 2 ^ 64 := by unfold rvlErrorVal at hml_sum_small; omega
        have hev_ovf : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .One
              (.Ebinop .Ogt (.Evalof (.Evar 5462 T8) T8)
                (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                  (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
                    (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                      (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17) T8) T17)
              (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
            (Val.ofBool false) := by
          have hgt := semGt_u64 ge.genvCenv (a := ml0 + addl) (b := rvlErrorVal - 16)
            hml_sum_lt64 (by unfold rvlErrorVal; omega) m3
          have hnot : ¬ (rvlErrorVal - 16 < ml0 + addl) := by omega
          simp only [hnot, decide_false] at hgt
          exact ev_binop (ev_binop hev_ml3 hev_lim16 hgt) (.esr_val _ _)
            (semNe_ofBool_zero ge.genvCenv false m3)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ovf) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        have hdecML : DecodeLen x.srcBytes ml0 ipAfterOff (ml0 + addl) (ipAfterOff + consumed) := by
          unfold DecodeLen
          simp only [hml15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
          exact ⟨addl, consumed, readVarLenSpec_of_take hrvl_spec, rfl, rfl⟩
        refine hafter_ml_ext m3 (ml0 + addl) (ipAfterOff + consumed) _ hipML_lt (by omega)
          hdecML (by unfold rvlErrorVal at hml_sum_small; omega)
          hHist3 hSrc3 hW3 hConsts3 hK3 hwf3 hnext3 hL3 ?_
        intro i v hv
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
          17 | 18 | 19 | 20 | 21 | 22 | 23 => exact hv
        | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
        | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 =>
          cases hv
        | _ + 61 => cases hv
  · -- `ml0 < 15`: skip `if (ml == 15)`, directly call `hafter_ml_ext`!
    have hml_lt15 : ml0 < 15 := by
      have : ml0 ≠ 15 := of_decide_eq_false hshort
      omega
    refine wp_det det_skip_seq ?_
    have hdecML : DecodeLen x.srcBytes ml0 ipAfterOff ml0 ipAfterOff := by
      unfold DecodeLen; simp [hml_lt15]
    exact hafter_ml_ext m ml0 ipAfterOff _ hipOff_lt hip0_le hdecML (by omega)
      hHist hSrc hW hConsts hK hwf hnext hL fun _ _ hv => hv

/-! ## Shared helper: `offset = LZ4_readLE16(ip); ip += 2; match = op - offset;` -/

/-- Execute `offset = LZ4_readLE16(ip); ip += 2;` followed by `rest`,
    starting with `ip = srcOff + ipAfterLit` (`ipAfterLit + 2 ≤ srcBytes.length`). -/
theorem step_read_offset_only {S : ExtSpec} (hS : LocalStore.ExtHides S) (hC : Libc S)
    {x : Decompress64kArgs} {e : CEnv} {m₀ m : Mem} {rest : Statement} {k : Cont} {n : Nat}
    {vs : List (Option Val)} {ipAfterLit opCur : Nat}
    {mid lits : List UInt8}
    (hValid : Decompress64kValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hwf : Mem.Wf m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hnext : m₀.nextblock + 61 ≤ m.nextblock)
    (hConsts : Lz4Consts m)
    (hSrc : BytesIn m x.bSrc x.srcOff x.srcBytes)
    (hHist : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits))
    (hW : Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true)
    (hip2 : ipAfterLit + 2 ≤ x.srcBytes.length)
    (hop_eq : opCur = x.dstOff + (mid ++ lits).length)
    (_hop_le : (mid ++ lits).length ≤ outCap x)
    (hvs_ip : vs[11]? = some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit)))))
    (hcont : ∀ m3,
      let b0 := x.srcBytes[ipAfterLit]'(by omega)
      let b1 := x.srcBytes[ipAfterLit + 1]'(by omega)
      let offset := readLE16Nat b0 b1
      let vs3 := ((vs.set 22 (some (.Vlong (Wrd.repr 64 offset)))).set
          11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2))))))
      offset < 2 ^ 16 →
      65535 ≤ opCur →
      BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) →
      BytesIn m3 x.bSrc x.srcOff x.srcBytes →
      Mem.rangePerm m3 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true →
      Lz4Consts m3 →
      PermsGe (fun _ _ => True) m₀ m3 →
      Mem.Wf m3 →
      m₀.nextblock + 61 ≤ m3.nextblock →
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3 vs3 →
      Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_generic rest k e m3)) :
    Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
      (.State fn_LZ4_decompress_generic
        (.Ssequence
          (.Sdo (.Eassign (.Evar 100100273112 T8)
            (.Ecall (.Evalof (.Evar 5166975125284867034991 T27) T27)
              (.Econs (.Evalof (.Evar 5714 T3) T3) .Enil) T20) T8))
          (.Ssequence
            (.Sdo (.Eassignop .Oadd (.Evar 5714 T3) (.Eval (.Vint (Wrd.repr 32 2)) T17) T3 T3))
            rest))
        k e m) := by
  obtain ⟨hConsts0, _, _, _, _, _, _, _, h64, hpre_len, hpre0, hsrc_valid, hout_valid, _⟩ := hValid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let b0 := x.srcBytes[ipAfterLit]'(by omega)
  let b1 := x.srcBytes[ipAfterLit + 1]'(by omega)
  have h2bytes : BytesIn m x.bSrc ((x.srcOff + ipAfterLit : Nat) : Int) [b0, b1] := by
    have hw := bytesIn_window hSrc ipAfterLit 2 (by omega)
    have htake : (x.srcBytes.drop ipAfterLit).take 2 = [b0, b1] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rcases (by simp at hi2; omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [b0]
        · simp [b1]
    rw [htake] at hw
    have hoff : (x.srcOff : Int) + (ipAfterLit : Int) = ((x.srcOff + ipAfterLit : Nat) : Int) := by
      omega
    rwa [hoff] at hw
  have hoff_eq : readLE16Nat b0 b1 = le16 b0 b1 := rfl
  have hoff_lt : readLE16Nat b0 b1 < 2 ^ 16 := by
    unfold readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
  -- 1. `offset = LZ4_readLE16(ip);`
  refine wp_det det_seq (wp_det det_do ?_)
  csp_call (LZ4_readLE16_ok S hS hC)
  refine ⟨⟨x.bSrc, x.srcOff + ipAfterLit, b0, b1⟩, ?_, ?_⟩
  · spec_open
    exact ⟨rfl, h2bytes, by omega⟩
  · intro t v m1 hpost _
    apply wp_mem_wf; intro hwf1
    rcases hpost with ⟨rfl, rfl, hpure1⟩
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hpure1
    have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext hpure1.unch.nextblock
    have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 vs :=
      loc_pure hL hpure1
    have hConsts1 : Lz4Consts m1 := by
      obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · exact load_unchanged hpure1.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts.inc32 i hi)
      · exact load_unchanged hpure1.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) (hConsts.dec64 i hi)
      · exact load_unchanged hpure1.unch (by simp [Mem.validBlock]; bomega) (fun _ _ _ => trivial) hConsts.rvlErr
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hpure1.bytesIn hwf hSrc fun _ _ _ => trivial
    have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hpure1.bytesIn hwf hHist fun _ _ _ => trivial
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
      hpure1.rangePerm hwf hW fun _ _ _ => trivial
    have hcast_off : semCast (.Vint (Wrd.repr 32 (le16 b0 b1))) T20 T8 m1 =
        some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1))) := by
      rw [← hoff_eq]; exact semCast_u16_to_u64 _ hoff_lt m1
    refine wp_set_loc_at' (C := id) rfl hL1 (x := 100100273112) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) hcast_off rfl fun m2 hL2 hst2 => ?_
    have hlink2 := local_store_link hst2
    have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
    have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
    have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
    have hConsts2 : Lz4Consts m2 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
    have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
    have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
    have hW2 : Mem.rangePerm m2 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
      hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- 2. `ip += 2;`
    refine wp_det det_seq (wp_det det_do ?_)
    have hvs2_ip : (vs.set 22 (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1)))))[11]? =
        some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit)))) := by
      rw [List.getElem?_set_ne (by decide)]; exact hvs_ip
    have hadd2 : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit))) T3 (.Vint (Wrd.repr 32 2)) T17 m2 =
        some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2)))) := by
      have h := semAdd_T3_int ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterLit : Nat) : Int))
        (d := 2) ⟨by omega, by omega⟩ m2
      have heq : ((x.srcOff + ipAfterLit : Nat) : Int) + 2 = ((x.srcOff + (ipAfterLit + 2) : Nat) : Int) := by
        omega
      rwa [heq] at h
    refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5714) (by decide) rfl rfl rfl rfl
      hvs2_ip (.esr_val _ _) hadd2 rfl fun m3 hL3 hst3 => ?_
    have hlink3 := local_store_link hst3
    have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
    have hnext3 : m₀.nextblock + 61 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
    have hConsts3 : Lz4Consts m3 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
    have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
    have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
    have hW3 : Mem.rangePerm m3 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
      hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    exact hcont m3 hoff_lt (by omega) hHist3 hSrc3 hW3 hConsts3 hK3 hwf3 hnext3 hL3

/-- Execute `offset = LZ4_readLE16(ip); ip += 2; match = (dict == noDict) ? NULL : (op - offset);`
    followed by `rest`, starting with `ip = srcOff + ipAfterLit` (`ipAfterLit + 2 ≤ srcBytes.length`)
    and `op = dstOff + curOut.length`. -/
theorem step_read_offset {S : ExtSpec} (hS : LocalStore.ExtHides S) (hC : Libc S)
    {x : Decompress64kArgs} {e : CEnv} {m₀ m : Mem} {rest : Statement} {k : Cont} {n : Nat}
    {vs : List (Option Val)} {ipAfterLit opCur : Nat}
    {mid lits : List UInt8}
    (hValid : Decompress64kValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hwf : Mem.Wf m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hnext : m₀.nextblock + 61 ≤ m.nextblock)
    (hConsts : Lz4Consts m)
    (hSrc : BytesIn m x.bSrc x.srcOff x.srcBytes)
    (hHist : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits))
    (hW : Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true)
    (hip2 : ipAfterLit + 2 ≤ x.srcBytes.length)
    (hop_eq : opCur = x.dstOff + (mid ++ lits).length)
    (_hop_le : (mid ++ lits).length ≤ outCap x)
    (hvs_ip : vs[11]? = some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit)))))
    (hvs_op : vs[13]? = some (some (.Vptr x.bDst (Ptrofs.repr opCur))))
    (hvs_dict : vs[5]? = some (some (.Vint (Wrd.repr 32 1))))
    (hcont : ∀ m4,
      let b0 := x.srcBytes[ipAfterLit]'(by omega)
      let b1 := x.srcBytes[ipAfterLit + 1]'(by omega)
      let offset := readLE16Nat b0 b1
      let matchCur := opCur - offset
      let vs4 := (((vs.set 22 (some (.Vlong (Wrd.repr 64 offset)))).set
          11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2)))))).set
          21 (some (.Vptr x.bDst (Ptrofs.repr matchCur))))
      offset < 2 ^ 16 →
      65535 ≤ opCur →
      BytesIn m4 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) →
      BytesIn m4 x.bSrc x.srcOff x.srcBytes →
      Mem.rangePerm m4 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true →
      Lz4Consts m4 →
      PermsGe (fun _ _ => True) m₀ m4 →
      Mem.Wf m4 →
      m₀.nextblock + 61 ≤ m4.nextblock →
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4 vs4 →
      Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_generic rest k e m4)) :
    Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
      (.State fn_LZ4_decompress_generic
        (.Ssequence
          (.Sdo (.Eassign (.Evar 100100273112 T8)
            (.Ecall (.Evalof (.Evar 5166975125284867034991 T27) T27)
              (.Econs (.Evalof (.Evar 5714 T3) T3) .Enil) T20) T8))
          (.Ssequence
            (.Sdo (.Eassignop .Oadd (.Evar 5714 T3) (.Eval (.Vint (Wrd.repr 32 2)) T17) T3 T3))
            (.Ssequence
              (.Sdo (.Eassign (.Evar 1362219670 T3)
                (.Econdition
                  (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
                  (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13)
                  (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3) T13) T3))
              rest)))
        k e m) := by
  have hValid0 := hValid
  obtain ⟨hConsts0, _, _, _, _, _, _, _, h64, hpre_len, hpre0, hsrc_valid, hout_valid, _⟩ := hValid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  refine step_read_offset_only hS hC hValid0 hsrcPos houtPos hL hwf hK hnext hConsts hSrc hHist hW
    hip2 hop_eq _hop_le hvs_ip fun m3 hoff_lt hop64 hHist3 hSrc3 hW3 hConsts3 hK3 hwf3 hnext3 hL3 => ?_
  let b0 := x.srcBytes[ipAfterLit]'(by omega)
  let b1 := x.srcBytes[ipAfterLit + 1]'(by omega)
  -- 3. `match = (dict == noDict) ? NULL : (op - offset);`
  refine wp_det det_seq (wp_det det_do ?_)
  have hvs3_dict : ((vs.set 22 (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1))))).set
      11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2))))))[5]? =
      some (some (.Vint (Wrd.repr 32 1))) := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hvs_dict
  have hvs3_op : ((vs.set 22 (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1))))).set
      11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2))))))[13]? =
      some (some (.Vptr x.bDst (Ptrofs.repr opCur))) := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact hvs_op
  have hvs3_off : ((vs.set 22 (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1))))).set
      11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLit + 2))))))[22]? =
      some (some (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1)))) := by
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self]
    rw [hL.frame.len]; decide
  have hev_dict3 := ev_loc_of_getElem? hL3 (x := 24429709) (by decide) rfl rfl rfl rfl rfl hvs3_dict
  have hev_op := ev_loc_of_getElem? hL3 (x := 5720) (by decide) rfl rfl rfl rfl rfl hvs3_op
  have hev_off := ev_loc_of_getElem? hL3 (x := 100100273112) (by decide) rfl rfl rfl rfl rfl hvs3_off
  have hsub_match : semBinaryOperation ge.genvCenv .Osub
      (.Vptr x.bDst (Ptrofs.repr opCur)) T3
      (.Vlong (Wrd.repr 64 (readLE16Nat b0 b1))) T8 m3 =
      some (.Vptr x.bDst (Ptrofs.repr ((opCur - readLE16Nat b0 b1 : Nat) : Int))) := by
    have hoff_lt' : readLE16Nat b0 b1 < 2 ^ 16 := hoff_lt
    have hop64' : 65535 ≤ opCur := hop64
    have h := semSub_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur)
      (u := readLE16Nat b0 b1) (by omega) m3
    have heq : (opCur : Int) - ((readLE16Nat b0 b1 : Nat) : Int) =
        ((opCur - readLE16Nat b0 b1 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_condition_at (C := fun r => .Eassign (.Evar 1362219670 T3) r T3) (b := false) rfl
    (ev_binop hev_dict3 (.esr_val _ _) rfl) rfl ?_
  refine wp_paren_at (C := fun r => .Eassign (.Evar 1362219670 T3) r T3) rfl
    (ev_binop hev_op hev_off hsub_match) rfl ?_
  refine wp_set_loc_at' (C := id) rfl hL3 (x := 1362219670) (by decide) rfl rfl rfl rfl
    (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => ?_
  have hlink4 := local_store_link hst4
  have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
  have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
  have hnext4 : m₀.nextblock + 61 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts4 : Lz4Consts m4 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist4 : BytesIn m4 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW4 : Mem.rangePerm m4 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  exact hcont m4 hoff_lt (by omega) hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4

/-! ## Step 6 `then`-branch: two-stage shortcut (`ll < 15`, `ip < shortiend`, `op <= shortoend`) -/

/-- Exact statement of the `then`-branch of `safe[6]` (the two-stage shortcut). -/
abbrev sSafeShortcut : Statement :=
  match headSeq 6 sSafeLoopBody with
  | .Sifthenelse _ s1 _ => s1
  | _ => .Sskip

/-- Exact statement of the `else`-branch of `safe[6]` (general literal length / last literals / wildCopy8). -/
abbrev sSafeElse : Statement :=
  match headSeq 6 sSafeLoopBody with
  | .Sifthenelse _ _ s2 => s2
  | _ => .Sskip

/-- Verification of the two-stage shortcut branch (`sSafeShortcut`) followed by `dropSeq 7 sSafeLoopBody`. -/
theorem safeShortcutBranch_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hValid : Decompress64kValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    {ip0 op0 ipRel : Nat} {mid : List UInt8} {lim : SafeLimits x ip0 op0}
    (tok : UInt8)
    (hip0_le : ip0 ≤ x.srcOff + ipRel)
    (hip_lt : ipRel < x.srcBytes.length)
    (hll_lt15 : tok.toNat / 16 < 15)
    (hip_short : x.srcOff + (ipRel + 1) < lim.si)
    (hop_short : x.dstOff + mid.length ≤ lim.so)
    (htok_eq : x.srcBytes[ipRel]'hip_lt = tok)
    {k : Cont} {N : Nat}
    (hk : callCont k = .Kstop)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hC_k : Conts (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀))
    {m : Mem} {vs : List (Option Val)}
    (hSeq : SeqMemInv x m₀ m ipRel mid)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hvs_sub : ∀ (i : Nat) (v : Val),
      (frame64k x
        (some (x.srcOff + (ipRel + 1))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none none)[i]? = some (some v) → vs[i]? = some (some v))
    (hvs_tok : vs[54]? = some (some (.Vint (Wrd.repr 32 tok.toNat))))
    (hvs_ll : vs[55]? = some (some (.Vlong (Wrd.repr 64 (tok.toNat / 16))))) :
    WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N E0
      (.State fn_LZ4_decompress_generic sSafeShortcut (.Kseq (dropSeq 7 sSafeLoopBody) k) e m) := by
  have hValid0 := hValid
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  have hvs_len : vs.length = 61 := hL.frame.len
  have hvs_ip0 : vs[11]? = some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipRel + 1))))) :=
    hvs_sub 11 _ rfl
  have hvs_op0 : vs[13]? = some (some (.Vptr x.bDst (Ptrofs.repr (x.dstOff + mid.length)))) :=
    hvs_sub 13 _ rfl
  have hvs_dict0 : vs[5]? = some (some (.Vint (Wrd.repr 32 1))) := hvs_sub 5 _ rfl
  obtain ⟨hsi_16, hso_32⟩ := lim.hsi_safe (x.srcOff + (ipRel + 1)) (by omega) hip_short
  let ll := tok.toNat / 16
  let ipAfterTok := ipRel + 1
  let ipAfterLit := ipAfterTok + ll
  let opCur := x.dstOff + mid.length
  let opAfterLit := opCur + ll
  let iendCur := x.srcOff + x.srcBytes.length
  let oendCur := x.dstOff + outCap x
  let lits := (x.srcBytes.drop ipAfterTok).take ll
  have hlits_len : lits.length = ll := by simp [lits]; omega
  let copy16 := (x.srcBytes.drop ipAfterTok).take 16
  have hcopy16_len : copy16.length = 16 := by simp [copy16]; omega
  have hcopy16_in : BytesIn m x.bSrc ((x.srcOff + ipAfterTok : Nat) : Int) copy16 := by
    have hw := bytesIn_window hSrc ipAfterTok 16 (by omega)
    have hoff : (x.srcOff : Int) + (ipAfterTok : Int) = ((x.srcOff + ipAfterTok : Nat) : Int) := by
      omega
    rwa [hoff] at hw
  intro n hn
  -- 1. `LZ4_memcpy(op, ip, 16);`
  refine wp_det det_seq (wp_det det_do ?_)
  csp_call (memcpy_ok S hC)
  refine ⟨⟨x.bDst, opCur, x.bSrc, x.srcOff + ipAfterTok, copy16⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hcopy16_len]; step_val, hcopy16_in,
      rangePerm_sub hW (by omega) (by rw [hcopy16_len]; omega),
      weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega),
      ?_, by rw [hcopy16_len]; omega, by rw [hcopy16_len]; omega⟩
    rcases hdisj hsrcPos houtPos with hne | hle | hge
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by rw [hcopy16_len]; omega))
    · exact Or.inr (Or.inr (by rw [hcopy16_len]; omega))
  · intro t v m1 hpost _
    apply wp_mem_wf; intro hwf1
    dsimp only [memcpySpec] at hpost
    rcases hpost with ⟨rfl, -, hcop16, hmod1⟩
    rw [hcopy16_len] at hmod1
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hmod1
    have hnext1 : m₀.nextblock + 61 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
    have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 vs :=
      (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
        fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
    have hConsts1 : Lz4Consts m1 := consts_of_modif_dst hwf hConsts hmod1 hbInc hbDec hbRvl
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
      hmod1.bytesIn hwf hSrc fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
        rcases hdisj hsrcPos houtPos with hne | hle | hge
        · exact hne hb
        · omega
        · omega
    have hHistPrev1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
      hmod1.bytesIn hwf hHist fun i h1 h2 ⟨_, hlo, _⟩ => by
        simp only [List.length_append, hpre_len] at h2; omega
    have hlits_in1 : BytesIn m1 x.bDst opCur lits := by
      have htk := bytesIn_window hcop16 0 ll (by rw [hcopy16_len]; omega)
      have heq : (copy16.drop 0).take ll = lits := by
        simp only [List.drop_zero, copy16, lits, List.take_take, Nat.min_eq_left (by omega : ll ≤ 16)]
      rw [heq] at htk
      simpa using htk
    have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) := by
      simpa [List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev1 hlits_in1
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hmod1.rangePerm hwf hW fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- 2. `op += ll;`
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_ll1 := ev_loc_of_getElem? hL1 (x := 1123804501) (ty := T8) (by decide) rfl rfl rfl rfl rfl hvs_ll
    have hadd_op : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll)) T8 m1 =
        some (.Vptr x.bDst (Ptrofs.repr opAfterLit)) := by
      have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ll) (by omega) m1
      have heq : (opCur : Int) + (ll : Int) = (opAfterLit : Int) := by omega
      rwa [heq] at h
    refine wp_assignop_loc_at' (C := id) rfl hL1 (x := 5720) (by decide) rfl rfl rfl rfl hvs_op0
      hev_ll1 hadd_op rfl fun m2 hL2 hst2 => ?_
    have hlink2 := local_store_link hst2
    have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
    have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
    have hnext2 : m₀.nextblock + 61 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
    have hConsts2 : Lz4Consts m2 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
    have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
    have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
    have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- 3. `ip += ll;`
    refine wp_det det_seq (wp_det det_do ?_)
    have hvs2_ll : (vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit))))[55]? =
        some (some (.Vlong (Wrd.repr 64 ll))) := by
      rw [List.getElem?_set_ne (by decide)]; exact hvs_ll
    have hvs2_ip : (vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit))))[11]? =
        some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterTok)))) := by
      rw [List.getElem?_set_ne (by decide)]; exact hvs_ip0
    have hev_ll2 := ev_loc_of_getElem? hL2 (x := 1123804501) (ty := T8) (by decide) rfl rfl rfl rfl rfl hvs2_ll
    have hadd_ip : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterTok))) T3 (.Vlong (Wrd.repr 64 ll)) T8 m2 =
        some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit))) := by
      have h := semAdd_T3_u64 ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterTok : Nat) : Int))
        (u := ll) (by omega) m2
      have heq : ((x.srcOff + ipAfterTok : Nat) : Int) + (ll : Int) =
          ((x.srcOff + ipAfterLit : Nat) : Int) := by omega
      rwa [heq] at h
    refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5714) (by decide) rfl rfl rfl rfl hvs2_ip
      hev_ll2 hadd_ip rfl fun m3 hL3 hst3 => ?_
    have hlink3 := local_store_link hst3
    have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
    have hnext3 : m₀.nextblock + 61 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
    have hConsts3 : Lz4Consts m3 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
    have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
    have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
    have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- 4. `offset = LZ4_readLE16(ip); ip += 2;`
    have hvs3_ip : ((vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit)))).set
        11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit)))))[11]? =
        some (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit)))) := by
      rw [List.getElem?_set_self]; simp [hvs_len]
    refine step_read_offset_only (opCur := opAfterLit) hS hC hValid0 hsrcPos houtPos hL3 hwf3 hK3 hnext3 hConsts3 hSrc3 hHist3 hW3
      (by omega) (by dsimp only [opAfterLit, opCur]; rw [List.length_append, hlits_len]; omega)
      (by rw [List.length_append, hlits_len]; omega)
      hvs3_ip fun m4 hoff_lt hop64 hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4 => ?_
    let b0 := x.srcBytes[ipAfterLit]'(by omega)
    let b1 := x.srcBytes[ipAfterLit + 1]'(by omega)
    let offset := readLE16Nat b0 b1
    have hoff_lt' : offset < 2 ^ 16 := hoff_lt
    let matchCur := opAfterLit - offset
    let ipAfterOff := ipAfterLit + 2
    -- 5. `ml = token & ((1U << 4) - 1);` (slot 23)
    refine wp_det det_seq (wp_det det_do ?_)
    have hvs4_tok : ((((vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit)))).set
        11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit))))).set
        22 (some (.Vlong (Wrd.repr 64 offset)))).set
        11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterOff)))))[54]? =
        some (some (.Vint (Wrd.repr 32 tok.toNat))) := by
      rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
      exact hvs_tok
    have hev_tok4 := ev_loc_of_getElem? hL4 (x := 294598638913053) (ty := T0)
      (by decide) rfl rfl rfl rfl rfl hvs4_tok
    have hev_mask15 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
    have hev_ml0 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .Oand (.Evalof (.Evar 294598638913053 T0) T0)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
        (.Vint (Wrd.repr 32 (tok.toNat % 16))) :=
      ev_binop hev_tok4 hev_mask15 (sem_and15_u32 ge.genvCenv tok m4)
    have hml0_lt16 : tok.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hml0_lt32 : tok.toNat % 16 < 2 ^ 32 := Nat.lt_trans hml0_lt16 (by decide)
    refine wp_set_loc_at' (C := id) rfl hL4 (x := 5462) (by decide) rfl rfl rfl rfl
      hev_ml0 (semCast_u32_to_u64 _ hml0_lt32 m4) rfl fun m5 hL5_raw hst5 => ?_
    have hlink5 := local_store_link hst5
    have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
    have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hlink5
    have hnext5 : m₀.nextblock + 61 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
    have hConsts5 : Lz4Consts m5 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
    have hSrc5 : BytesIn m5 x.bSrc x.srcOff x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
    have hHist5 : BytesIn m5 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
    have hW5 : Mem.rangePerm m5 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Collapse `hL5_raw` to clean `frame64k` once (with `match = none` until fall-through!)
    have hop_len_eq : opAfterLit = x.dstOff + (mid ++ lits).length := by
      simp [opAfterLit, opCur, hlits_len]; omega
    have hL5 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
        (frame64k x
          (some (x.srcOff + ipAfterOff)) (some iendCur)
          (some opAfterLit) (some oendCur)
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          none (some offset) (some (tok.toNat % 16)) none) := by
      have hL5' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
          (((((vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit)))).set
            11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLit))))).set
            22 (some (.Vlong (Wrd.repr 64 offset)))).set
            11 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterOff))))).set
            23 (some (.Vlong (Wrd.repr 64 (tok.toNat % 16))))) := hL5_raw
      refine loc_weaken_vals hL5' rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 14 | 15 | 16 |
        17 | 18 | 19 | 20 =>
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide)]
        exact hvs_sub _ _ hv
      | 11 =>
        rw [List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by simp only [List.length_set, hvs_len]; decide)]
        simpa [frame64k, ipAfterOff, ipAfterLit, ipAfterTok] using hv
      | 13 =>
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by simp only [hvs_len]; decide)]
        simpa [frame64k] using hv
      | 21 => cases hv
      | 22 =>
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by simp only [List.length_set, hvs_len]; decide)]
        simpa [frame64k, offset] using hv
      | 23 =>
        rw [List.getElem?_set_self (by simp only [List.length_set, hvs_len]; decide)]
        simpa [frame64k] using hv
      | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
      | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 =>
        cases hv
      | _ + 61 => cases hv
    -- Helper: execute `match = (dict == noDict) ? NULL : (op - offset);` and hand off to `safeAfterOffset_triple`.
    let handoff_to_after_offset :
        Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
          (.State fn_LZ4_decompress_generic .Sskip
            (.Kseq (.Sdo (.Eassign (.Evar 1362219670 T3)
              (.Econdition
                (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
                (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13)
                (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3) T13) T3))
              (.Kseq (dropSeq 7 sSafeLoopBody) k)) e m5) := by
      refine wp_det det_skip_seq (wp_det det_do ?_)
      have hev_dict5h := ev_loc_of_getElem? hL5 (x := 24429709) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_op5h := ev_loc_of_getElem? hL5 (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_off5h := ev_loc_of_getElem? hL5 (x := 100100273112) (by decide) rfl rfl rfl rfl rfl rfl
      have hsub5h : semBinaryOperation ge.genvCenv .Osub
          (.Vptr x.bDst (Ptrofs.repr opAfterLit)) T3 (.Vlong (Wrd.repr 64 offset)) T8 m5 =
          some (.Vptr x.bDst (Ptrofs.repr matchCur)) := by
        have h := semSub_T3_u64 ge.genvCenv (b := x.bDst) (s := opAfterLit) (u := offset) (by omega) m5
        have heq : (opAfterLit : Int) - (offset : Int) = (matchCur : Int) := by omega
        rwa [heq] at h
      refine wp_condition_at (C := fun r => .Eassign (.Evar 1362219670 T3) r T3) (b := false) rfl
        (ev_binop hev_dict5h (.esr_val _ _) rfl) rfl ?_
      refine wp_paren_at (C := fun r => .Eassign (.Evar 1362219670 T3) r T3) rfl
        (ev_binop hev_op5h hev_off5h hsub5h) rfl ?_
      refine wp_set_loc_at' (C := id) rfl hL5 (x := 1362219670) (by decide) rfl rfl rfl rfl
        (.esr_val _ _) rfl rfl fun m5m hL5m hst5m => ?_
      have hlink5m := local_store_link hst5m
      have hwf5m : Mem.Wf m5m := Mem.wf_store_of_success hwf5 hst5m
      have hK5m : PermsGe (fun _ _ => True) m₀ m5m := pk_link hK5 hlink5m
      have hnext5m : m₀.nextblock + 61 ≤ m5m.nextblock := Nat.le_trans hnext5 hlink5m.unch.nextblock
      have hConsts5m : Lz4Consts m5m :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst5m
      have hSrc5m : BytesIn m5m x.bSrc x.srcOff x.srcBytes := hlink5m.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
      have hHist5m : BytesIn m5m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
        hlink5m.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
      have hW5m : Mem.rangePerm m5m x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hlink5m.rangePerm hwf5 hW5 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      have hdecLL : DecodeLen x.srcBytes ll ipAfterTok ll ipAfterTok := by
        unfold DecodeLen; simp [ll, hll_lt15]
      refine safeAfterOffset_triple S hS hC x e m₀ hValid0 k N hk hLbl hC_k E0 m5m ?_ n hn
      refine ⟨rfl, hsrcPos, houtPos, ipRel, ipAfterTok, mid, tok, ll, b0, b1, ip0, op0, lim,
        hip_lt, by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        by rw [List.length_append, show ((x.srcBytes.drop ipAfterTok).take ll).length = ll from hlits_len]; omega,
        hsteps, hHist5m, hSrc5m, hW5m, hConsts5m, hK5m, hwf5m, hnext5m, by omega,
        _, hL5m, fun i v hv => ?_⟩
      have hmid_eq : x.dstOff + (mid ++ lits).length = opAfterLit := hop_len_eq.symm
      rw [hmid_eq] at hv
      have hidx21 : idx fn_LZ4_decompress_generic 1362219670 = 21 := by decide
      rw [hidx21]
      by_cases hi21 : i = 21
      · subst hi21
        rw [List.getElem?_set_self (by rw [frame64k_length]; decide)]
        exact hv
      · rw [List.getElem?_set_ne (Ne.symm hi21)]
        have hne_f : (frame64k x
            (some (x.srcOff + ipAfterOff)) (some iendCur)
            (some opAfterLit) (some oendCur)
            (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            none (some offset) (some (tok.toNat % 16)) none)[i]? =
          (frame64k x
            (some (x.srcOff + ipAfterOff)) (some iendCur)
            (some opAfterLit) (some oendCur)
            (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            (some (opAfterLit - readLE16Nat b0 b1)) (some (readLE16Nat b0 b1)) (some (tok.toNat % 16)) none)[i]? := by
          cases i with
          | zero => rfl
          | succ i =>
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
            | 20 => exact absurd rfl hi21
            | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40
            | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 => rfl
            | _ + 60 => rfl
        rw [hne_f]; exact hv
    -- 6. `if ((ml != 15) && (offset >= 8) && (dict == 1 || offset <= (size_t)(op - lowPrefix)))`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_ml5 := ev_loc_of_getElem? hL5 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_mask15_5 : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
    have hev_ml_ne15 : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .One (.Evalof (.Evar 5462 T8) T8)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
        (Val.ofBool (decide (tok.toNat % 16 ≠ 15))) :=
      ev_binop hev_ml5 hev_mask15_5 (sem_u64_ne_u32 ge.genvCenv (by omega) (by decide) m5)
    by_cases hml15 : tok.toNat % 16 = 15
    · -- `ml == 15`: first `Eseqand` short-circuits to false!
      have hb1 : decide (tok.toNat % 16 ≠ 15) = false := by simp [hml15]
      rw [hb1] at hev_ml_ne15
      refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl hev_ml_ne15 (b := false) rfl ?_
      refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
      refine wp_det (det_val_if (b := false) rfl) handoff_to_after_offset
    · -- `ml ≠ 15`: first check true; evaluate `offset >= 8`
      have hb1 : decide (tok.toNat % 16 ≠ 15) = true := by simp [hml15]
      rw [hb1] at hev_ml_ne15
      refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl hev_ml_ne15 (b := true) rfl ?_
      have hev_off5 := ev_loc_of_getElem? hL5 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_off_ge8 : Cstrategy.EvalSimpleRvalue ge e m5
          (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 8)) T17) T17)
          (Val.ofBool (decide (8 ≤ offset))) :=
        ev_binop hev_off5 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m5)
      by_cases hoff8 : 8 ≤ offset
      · -- `offset >= 8`: evaluate `dict == 1 || match >= lowPrefix` -> `dict == 1` is true!
        have hb2 : decide (8 ≤ offset) = true := by simp [hoff8]
        rw [hb2] at hev_off_ge8
        refine wp_paren_at (C := fun r => .Eseqand r _ T17) rfl hev_off_ge8 rfl ?_
        refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := true) rfl ?_
        have hev_dict5 := ev_loc_of_getElem? hL5 (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_dict_eq1 : Cstrategy.EvalSimpleRvalue ge e m5
            (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
            (.Vint (Wrd.repr 32 1)) :=
          ev_binop hev_dict5 (.esr_val _ _) rfl
        refine wp_seqor_at (C := fun r => .Eparen r typeBool T17) rfl hev_dict_eq1 (b := true) rfl ?_
        refine wp_paren_at (C := id) rfl (.esr_val _ _) rfl ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        -- Stage 2: `LZ4_copy18(op, match); op += ml + 4; continue;`
        let curOut := mid ++ lits
        have hcur_eq : opAfterLit = x.dstOff + curOut.length := by
          simp [curOut, opAfterLit, opCur, hlits_len]; omega
        have hHist5' : BytesIn m5 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) := by
          simpa [curOut, List.append_assoc] using hHist5
        have hhist_len : (x.prefix64k ++ curOut).length = 65535 + curOut.length := by simp [hpre_len]
        let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
        have hpref_len : prefSlice.length = offset := by
          simp only [prefSlice, List.length_drop, hhist_len]; omega
        have hpref_in : BytesIn m5 x.bDst matchCur prefSlice := by
          have hw := bytesIn_window hHist5' (65535 + curOut.length - offset) offset (by
            rw [hhist_len]; omega)
          have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
              prefSlice := by
            simp only [prefSlice, hhist_len]
            exact List.take_of_length_le (by simp [hhist_len]; omega)
          rw [htake] at hw
          have hoff_m : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
              (matchCur : Int) := by omega
          rwa [hoff_m] at hw
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_op5c := ev_loc_of_getElem? hL5 (x := 5720) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_off5c := ev_loc_of_getElem? hL5 (x := 100100273112) (by decide) rfl rfl rfl rfl rfl rfl
        have hsub5c : semBinaryOperation ge.genvCenv .Osub
            (.Vptr x.bDst (Ptrofs.repr opAfterLit)) T3 (.Vlong (Wrd.repr 64 offset)) T8 m5 =
            some (.Vptr x.bDst (Ptrofs.repr matchCur)) := by
          have h := semSub_T3_u64 ge.genvCenv (b := x.bDst) (s := opAfterLit) (u := offset) (by omega) m5
          have heq : (opAfterLit : Int) - (offset : Int) = (matchCur : Int) := by omega
          rwa [heq] at h
        have hargs18 : Cstrategy.EvalSimpleList ge e m5
            (.Econs (.Evalof (.Evar 5720 T3) T3)
              (.Econs (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 100100273112 T8) T8) T3) .Enil))
            [T3, T3]
            [.Vptr x.bDst (Ptrofs.repr opAfterLit), .Vptr x.bDst (Ptrofs.repr matchCur)] :=
          evl_cons hev_op5c rfl (evl_cons (ev_binop hev_op5c hev_off5c hsub5c) rfl evl_nil)
        have hev_c18 : Cstrategy.EvalSimpleRvalue ge e m5
            (.Evalof (.Evar 1297469445215113071 T41) T41) (.Vptr LZ4_copy18_blk Ptrofs.zero) :=
          ev_ref (lv_global (hL5.get_none (by decide)) symb_LZ4_copy18) rfl rfl rfl
        refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_copy18) (sp := copy18OverlapSpec)
          (C := id) rfl rfl hev_c18 hargs18 (findFunct_ptr fptr_LZ4_copy18) rfl
          (LZ4_copy18_overlap_ok S hS hC)
          ⟨⟨x.bDst, opAfterLit, matchCur, prefSlice⟩,
           by
             dsimp only [copy18OverlapSpec]
             exact ⟨rfl, by omega, by omega, hpref_in,
               rangePerm_sub hW5 (by omega) (by omega), by omega⟩,
           fun t v m6 hpost _ => ?_⟩
        · apply wp_mem_wf; intro hwf6
          dsimp only [copy18OverlapSpec] at hpost
          rcases hpost with ⟨rfl, -, hcop18, hmod6⟩
          have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hmod6
          have hnext6 : m₀.nextblock + 61 ≤ m6.nextblock := Nat.le_trans hnext5 hmod6.unch.nextblock
          have hL6 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m6 _ :=
            (loc_modifies hL5 hmod6.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
              fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
          have hConsts6 : Lz4Consts m6 := consts_of_modif_dst hwf5 hConsts5 hmod6 hbInc hbDec hbRvl
          have hSrc6 : BytesIn m6 x.bSrc x.srcOff x.srcBytes :=
            hmod6.bytesIn hwf5 hSrc5 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact hne hb
              · omega
              · omega
          have hHistPrev6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
            hmod6.bytesIn hwf5 hHist5' fun i h1 h2 ⟨_, hlo, _⟩ => by
              simp only [List.length_append, hpre_len] at h2; omega
          let mlFull := tok.toNat % 16 + 4
          have hmlFull_le18 : mlFull ≤ 18 := by omega
          have hmatch_in6 : BytesIn m6 x.bDst opAfterLit
              (applyMatch (x.prefix64k ++ curOut) offset mlFull) := by
            have hcop_am : BytesIn m6 x.bDst opAfterLit
                (applyMatch (x.prefix64k ++ curOut) offset 18) := by
              have hcm : copyMatchOut prefSlice 18 = applyMatch (x.prefix64k ++ curOut) offset 18 := by
                unfold applyMatch; simp [show offset ≠ 0 by omega, prefSlice]
              rw [← hcm]; exact hcop18
            have htk := bytesIn_window hcop_am 0 mlFull (by rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
            rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) hmlFull_le18] at htk
            have h0 : (opAfterLit : Int) + ((0 : Nat) : Int) = (opAfterLit : Int) := by omega
            rwa [h0] at htk
          have hHist6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int)
              (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset mlFull)) :=
            bytesIn_prefix_extend h64 hpre_len hHistPrev6 (by rw [← hcur_eq]; exact hmatch_in6)
          have hW6 : Mem.rangePerm m6 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hmod6.rangePerm hwf5 hW5 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `op += ml + 4;`
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_ml6 := ev_loc_of_getElem? hL6 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_ml4 : Cstrategy.EvalSimpleRvalue ge e m6
              (.Ebinop .Oadd (.Evalof (.Evar 5462 T8) T8) (.Eval (.Vint (Wrd.repr 32 4)) T17) T8)
              (.Vlong (Wrd.repr 64 mlFull)) := by
            refine ev_binop hev_ml6 (.esr_val _ _) ?_
            exact semAdd_u64_i32 ge.genvCenv (a := tok.toNat % 16) (k := 4) (by omega) (by omega) m6
          have hadd_op6 : semBinaryOperation ge.genvCenv .Oadd
              (.Vptr x.bDst (Ptrofs.repr opAfterLit)) T3 (.Vlong (Wrd.repr 64 mlFull)) T8 m6 =
              some (.Vptr x.bDst (Ptrofs.repr (opAfterLit + mlFull))) := by
            have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opAfterLit) (u := mlFull) (by omega) m6
            have heq : (opAfterLit : Int) + (mlFull : Int) = ((opAfterLit + mlFull : Nat) : Int) := by omega
            rwa [heq] at h
          refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5720) (by decide) rfl rfl rfl rfl rfl
            hev_ml4 hadd_op6 rfl fun m7 hL7 hst7 => ?_
          have hlink7 := local_store_link hst7
          have hwf7 : Mem.Wf m7 := Mem.wf_store_of_success hwf6 hst7
          have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hlink7
          have hnext7 : m₀.nextblock + 61 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
          have hConsts7 : Lz4Consts m7 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
          have hSrc7 : BytesIn m7 x.bSrc x.srcOff x.srcBytes := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
          have hHist7 : BytesIn m7 x.bDst ((x.dstOff - 65535 : Nat) : Int)
              (x.prefix64k ++ (curOut ++ applyMatch (x.prefix64k ++ curOut) offset mlFull)) :=
            hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
          have hW7 : Mem.rangePerm m7 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `continue;` -> propagate out of both `Kseq`s into `hC_k.cont`!
          refine wp_det det_continue_seq (wp_det det_continue_seq ?_)
          let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset mlFull
          have hnewOut_len : newOut.length = curOut.length + mlFull := by
            dsimp only [newOut]
            rw [List.length_append, applyMatch_length (by rw [hhist_len]; omega)]
          have hnewOp_eq : opAfterLit + mlFull = x.dstOff + newOut.length := by
            rw [hnewOut_len, hcur_eq]; omega
          have hL_loop : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m7
              (frame64k x
                (some (x.srcOff + ipAfterOff)) (some iendCur)
                (some (x.dstOff + newOut.length)) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none none) := by
            refine loc_weaken_vals hL7 rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 |
              17 | 18 | 19 | 20 => exact hv
            | 13 =>
              have hv' : v = .Vptr x.bDst (Ptrofs.repr (opAfterLit + mlFull)) := by
                have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
              subst hv'; rfl
            | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 |
              36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45
            | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 => cases hv
            | _ + 61 => cases hv
          have hdecLL : DecodeLen x.srcBytes ll ipAfterTok ll ipAfterTok := by
            unfold DecodeLen; simp [ll, hll_lt15]
          have hdecML : DecodeLen x.srcBytes (tok.toNat % 16) ipAfterOff (mlFull - 4) ipAfterOff := by
            unfold DecodeLen; simp [mlFull, show tok.toNat % 16 < 15 by omega]
          have hstep1 : Lz4SeqStep x.prefix64k x.srcBytes ipRel mid ipAfterOff newOut :=
            ⟨tok, ll, ipAfterTok, b0, b1, mlFull, ipAfterOff,
              hip_lt, by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
              hdecML, by omega, by omega,
              by simp only [List.length_append, hpre_len]; omega,
              rfl, by simp [newOut, curOut, lits, offset, List.append_assoc]⟩
          exact hC_k.cont E0 m7 ⟨rfl, hsrcPos, houtPos, ipAfterOff, newOut, ip0, op0, lim,
            ⟨by omega, by rw [hnewOut_len]; simp [curOut, hlits_len]; omega,
              .step hsteps hstep1, hHist7, hSrc7, hW7, hConsts7, hK7, hwf7, hnext7⟩,
            by omega, by omega, hL_loop⟩ n hn
      · -- `offset < 8`: second `Eseqand` false -> hand off to `safeAfterOffset_triple`!
        have hb2 : decide (8 ≤ offset) = false := by simp [hoff8]
        rw [hb2] at hev_off_ge8
        refine wp_paren_at (C := fun r => .Eseqand r _ T17) rfl hev_off_ge8 rfl ?_
        refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
        refine wp_det (det_val_if (b := false) rfl) handoff_to_after_offset

end Decompress64k
end Lz4Proof
