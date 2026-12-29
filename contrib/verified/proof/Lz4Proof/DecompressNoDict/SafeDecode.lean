import Lz4Proof.DecompressNoDict.SafeLoop

/-!
# Full `safe_decode` loop verification for `LZ4_decompress_generic` (`withPrefix64k`)

Completes the ProofCert verification of the entire `safe_decode` loop and its two entry labels:
- `safeElseBranch_triple`: step 6 `else`-branch (`ll == RUN_MASK` via `read_variable_length`,
  last-literals validation + `memmove` + `break` / `_dst_too_small` / `_output_error`,
  `LZ4_wildCopy8`, `offset = LZ4_readLE16(ip)`, `ml = token & ML_MASK` → `safeAfterOffset_triple`).
- `safeLoopBody_triple`: full 17-step body `sSafeLoopBody` of `while (1)`.
- `safeWhile_triple`: `TripleG` for `sSafeWhile` via `tripleG_while`.
- `label_safeMatchCopyBody_ok`: `LabelOK` for `safe_match_copy_body:`.
- `label_safeDecode_ok`: `LabelOK` for `safe_decode:` (clamped limits initialization + `safeWhile_triple`).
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
  consts_of_modif_dst
  sem_shr4_u32 sem_and15_u32 semCast_u32_to_u64 semCast_u16_to_u64
  sem_u64_add sem_u64_eq sem_u64_ne sem_u64_le
  sem_u64_eq_u32 sem_u64_ne_u32 sem_u64_ge_i32 sem_u64_lt_i32 sem_u64_ge_u32 sem_u64_sub_neg1
  sem_i64_ge_i32 sem_i64_lt_i32
  semAdd_T3_int sem_and_ofBool sem_or_ofBool sem_ne0_ofBool
  ip_cell_of_loc loc_of_rvl_ip step_read_token wildCopyLen8_bounds
  Decompress64kArgs DecompressPartial64kArgs Decompress64kValid Decompress64kPost
  decompressSafeWithPrefix64kSpec decompressSafePartialWithPrefix64kSpec
  LZ4_decompress_safe_withPrefix64k_ok LZ4_decompress_safe_partial_withPrefix64k_ok)

/-! ## Step 6 `else`-branch: general literal length, last literals, and `LZ4_wildCopy8` -/

set_option maxHeartbeats 800000 in
/-- Verification of the general literal branch (`sSafeElse`) followed by `dropSeq 7 sSafeLoopBody`. -/
theorem safeElseBranch_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    {ip0 op0 ipRel : Nat} {mid : List UInt8} {lim : SafeLimits x ip0 op0}
    (tok : UInt8)
    (hip0_le : ip0 ≤ x.srcOff + ipRel)
    (hip_lt : ipRel < x.srcBytes.length)
    (htok_eq : x.srcBytes[ipRel]'hip_lt = tok)
    {k : Cont} {N : Nat}
    (hk : callCont k = .Kstop)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hC_k : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀))
    {m : Mem} {vs : List (Option Val)}
    (hSeq : SeqMemInv x m₀ m ipRel mid)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hvs_sub : ∀ (i : Nat) (v : Val),
      (frameNoDict x
        (some (x.srcOff + (ipRel + 1))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none)[i]? = some (some v) → vs[i]? = some (some v))
    (hvs_tok : vs[29]? = some (some (.Vint (Wrd.repr 32 tok.toNat))))
    (hvs_ll : vs[30]? = some (some (.Vlong (Wrd.repr 64 (tok.toNat / 16))))) :
    WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N E0
      (.State fn_LZ4_decompress_generic sSafeElse (.Kseq (dropSeq 7 sSafeLoopBody) k) e m) := by
  have hValid0 := hValid
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, hpre_le, hpre0,
    hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hL.wf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  have hvs_len : vs.length = 36 := hL.frame.len
  let ll0 := tok.toNat / 16
  have hll0_lt16 : ll0 < 16 := by have := tok.toNat_lt; dsimp [ll0]; omega
  let ipAfterTok := ipRel + 1
  let opCur := x.dstOff + mid.length
  let iendCur := x.srcOff + x.srcBytes.length
  let oendCur := x.dstOff + outCap x
  intro n hn
  -- Shared continuation after `if (ll == RUN_MASK)` with decoded `(ll, ipAfterLL)`.
  have hafter_ll :
      ∀ (m_ : Mem) (ll ipAfterLL : Nat) (vs_ : List (Option Val)),
        ipAfterTok ≤ ipAfterLL →
        ipAfterLL ≤ x.srcBytes.length →
        DecodeLen x.srcBytes ll0 ipAfterTok ll ipAfterLL →
        ll + 12 < 2 ^ 64 →
        BytesIn m_ x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) →
        BytesIn m_ x.bSrc x.srcOff x.srcBytes →
        Mem.rangePerm m_ x.bDst x.dstOff oendCur .Cur .Writable = true →
        Lz4Consts m_ →
        PermsGe (fun _ _ => True) m₀ m_ →
        Mem.Wf m_ →
        m₀.nextblock + 36 ≤ m_.nextblock →
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_ vs_ →
        (∀ (i : Nat) (v : Val),
          (frameNoDict x
            (some (x.srcOff + ipAfterLL)) (some iendCur)
            (some opCur) (some oendCur)
            (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            none none none)[i]? = some (some v) → vs_[i]? = some (some v)) →
        vs_[29]? = some (some (.Vint (Wrd.repr 32 tok.toNat))) →
        vs_[30]? = some (some (.Vlong (Wrd.repr 64 ll))) →
        Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
          (.State fn_LZ4_decompress_generic
            (dropSeq 1 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k) e m_) := by
    intro m_ ll ipAfterLL vs_ hip_ge hip_le hdecLL hll_bound
      hHist_ hSrc_ hW_ hConsts_ hK_ hwf_ hnext_ hL_ hsub_ htok_ hll_
    have hvs_len_ : vs_.length = 36 := hL_.frame.len
    let remOut := outCap x - mid.length
    let remIn := x.srcBytes.length - ipAfterLL
    have hremOut_eq : (oendCur : Int) - (opCur : Int) = (remOut : Int) := by omega
    have hremIn_eq : (iendCur : Int) - ((x.srcOff : Int) + (ipAfterLL : Int)) = (remIn : Int) := by omega
    have hremOut_lt : remOut < 2 ^ 64 := by omega
    have hremIn_lt : remIn < 2 ^ 64 := by omega
    -- Helper to evaluate `(size_t)(oend - op)` and `(size_t)(iend - ip)`
    have hev_remOut : Cstrategy.EvalSimpleRvalue ge e m_
        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
        (.Vlong (Wrd.repr 64 remOut)) := by
      have ho := ev_loc_of_getElem? hL_ (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl (hsub_ 14 _ rfl)
      have hop := ev_loc_of_getElem? hL_ (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl (hsub_ 13 _ rfl)
      have hsub := semSub_T3 ge.genvCenv m_ x.bDst oendCur opCur
      rw [hremOut_eq] at hsub
      exact ev_cast (ev_binop ho hop hsub) rfl
    have hev_remIn : Cstrategy.EvalSimpleRvalue ge e m_
        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
        (.Vlong (Wrd.repr 64 remIn)) := by
      have hi := ev_loc_of_getElem? hL_ (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl (hsub_ 12 _ rfl)
      have hip := ev_loc_of_getElem? hL_ (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl (hsub_ 11 _ rfl)
      have hsub := semSub_T3 ge.genvCenv m_ x.bSrc iendCur ((x.srcOff : Int) + (ipAfterLL : Int))
      rw [hremIn_eq] at hsub
      exact ev_cast (ev_binop hi hip hsub) rfl
    have hev_ll_ := ev_loc_of_getElem? hL_ (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl hll_
    -- Check `if ((ll + 12 > (size_t)(oend - op)) || (ll + ((2 + 1) + 5) > (size_t)(iend - ip)))`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_c1 : Cstrategy.EvalSimpleRvalue ge e m_
        (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 12)) T17) T8)
          (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
        (Val.ofBool (decide (remOut < ll + 12))) :=
      ev_binop (ev_binop hev_ll_ (.esr_val _ _) (semAdd_u64_i32 ge.genvCenv (a := ll) (k := 12) (by omega) (by omega) m_))
        hev_remOut (semGt_u64 ge.genvCenv (by omega) hremOut_lt m_)
    have hev_c2 : Cstrategy.EvalSimpleRvalue ge e m_
        (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8)
          (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 2)) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T8)
          (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
        (Val.ofBool (decide (remIn < ll + 8))) :=
      ev_binop
        (ev_binop hev_ll_ (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl)
          (semAdd_u64_i32 ge.genvCenv (a := ll) (k := 8) (by omega) (by omega) m_))
        hev_remIn (semGt_u64 ge.genvCenv (by omega) hremIn_lt m_)
    -- Shared continuation after all `ll` literals have been copied (`dropSeq 2 sSafeElse`):
    -- `offset = LZ4_readLE16(ip); ip += 2; match = op - offset; ml = token & 15;` -> `safeAfterOffset_triple`
    have hAfterLits :
        ∀ (m4 : Mem),
          ipAfterLL + ll + 2 < x.srcBytes.length →
          mid.length + ll ≤ outCap x →
          BytesIn m4 x.bDst (lowPrefixOff x)
            (x.prefixBytes ++ mid ++ (x.srcBytes.drop ipAfterLL).take ll) →
          BytesIn m4 x.bSrc x.srcOff x.srcBytes →
          Mem.rangePerm m4 x.bDst x.dstOff oendCur .Cur .Writable = true →
          Lz4Consts m4 →
          PermsGe (fun _ _ => True) m₀ m4 →
          Mem.Wf m4 →
          m₀.nextblock + 36 ≤ m4.nextblock →
          Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4
            ((frameNoDict x
              (some (x.srcOff + (ipAfterLL + ll))) (some iendCur)
              (some (opCur + ll)) (some oendCur)
              (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
              none none none).set
              29 (some (.Vint (Wrd.repr 32 tok.toNat)))) →
          Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
            (.State fn_LZ4_decompress_generic (dropSeq 2 sSafeElse)
              (.Kseq (dropSeq 7 sSafeLoopBody) k) e m4) := by
      intro m4 hip_rem hmid_ll hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4
      let lits := (x.srcBytes.drop ipAfterLL).take ll
      have hlits_len : lits.length = ll := by simp [lits]; omega
      let opAfterLit := opCur + ll
      refine step_read_offset hS hC hValid0 hsrcPos houtPos hL4 hwf4 hK4 hnext4 hConsts4 hSrc4 hHist4 hW4
        (by omega) (by rw [List.length_append, hlits_len]; omega) (by rw [List.length_append, hlits_len]; omega)
        rfl rfl rfl fun m5 hoff_lt hHist5 hSrc5 hW5 hConsts5 hK5 hwf5 hnext5 hL5 => ?_
      let b0 := x.srcBytes[ipAfterLL + ll]'(by omega)
      let b1 := x.srcBytes[ipAfterLL + ll + 1]'(by omega)
      let offset := readLE16Nat b0 b1
      let matchCur := opAfterLit - offset
      let ipAfterOff := ipAfterLL + ll + 2
      -- `ml = token & ((1U << 4) - 1);`
      refine wp_det det_do ?_
      have hev_tok5 := ev_loc_of_getElem? hL5 (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_mask15 : Cstrategy.EvalSimpleRvalue ge e m5
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
          (.Vint (Wrd.repr 32 15)) :=
        ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
      have hev_ml0 : Cstrategy.EvalSimpleRvalue ge e m5
          (.Ebinop .Oand (.Evalof (.Evar 1463371293 T0) T0)
            (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
              (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
          (.Vint (Wrd.repr 32 (tok.toNat % 16))) :=
        ev_binop hev_tok5 hev_mask15 (sem_and15_u32 ge.genvCenv tok m5)
      have hml0_lt32 : tok.toNat % 16 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      refine wp_set_loc_at' (C := id) rfl hL5 (x := 5462) (by decide) rfl rfl rfl rfl
        hev_ml0 (semCast_u32_to_u64 _ hml0_lt32 m5) rfl fun m6 hL6 hst6 => ?_
      have hlink6 := local_store_link hst6
      have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
      have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
      have hnext6 : m₀.nextblock + 36 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
      have hConsts6 : Lz4Consts m6 :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
      have hSrc6 : BytesIn m6 x.bSrc x.srcOff x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
      have hHist6 : BytesIn m6 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) :=
        hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
      have hW6 : Mem.rangePerm m6 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      have hop_len_eq : opAfterLit = x.dstOff + (mid ++ lits).length := by
        simp [opAfterLit, opCur, hlits_len]; omega
      refine safeAfterOffset_triple S hS hC x e m₀ hValid0 k N hk hLbl hC_k E0 m6 ?_ n hn
      refine ⟨rfl, hsrcPos, houtPos, ipRel, ipAfterLL, mid, tok, ll, b0, b1, ip0, op0, lim,
        hip_lt, by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        by rw [List.length_append, show ((x.srcBytes.drop ipAfterLL).take ll).length = ll from hlits_len]; omega,
        hsteps, hHist6, hSrc6, hW6, hConsts6, hK6, hwf6, hnext6, by omega,
        _, hL6, fun i v hv => ?_⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 |
        17 | 18 | 19 | 20 | 22 | 23 => exact hv
      | 13 =>
        have hmid_eq : x.dstOff + (mid ++ lits).length = opAfterLit := hop_len_eq.symm
        rw [hmid_eq] at hv; exact hv
      | 21 =>
        have hmid_eq : x.dstOff + (mid ++ lits).length = opAfterLit := hop_len_eq.symm
        rw [hmid_eq] at hv; exact hv
      | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 =>
        cases hv
      | _ + 36 => cases hv
    -- Shared proof of the `then` branch (last literals / near end)
    have hlast_branch :
        Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
          (.State fn_LZ4_decompress_generic
            (match headSeq 1 sSafeElse with | .Sifthenelse _ s1 _ => s1 | _ => .Sskip)
            (.Kseq (dropSeq 2 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k)) e m_) := by
      -- 1. `if (incompleteInput) goto _incomplete;` -> false (`incompleteInput == 0`)
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_inc := ev_loc_of_getElem? hL_ (x := 1808068370485178052319954386) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl (hsub_ 9 _ rfl)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- Shared tail after `if (partialDecoding) ... else if (...) ...`:
      -- `LZ4_memmove(op, ip, ll'); ip += ll'; op += ll'; if (!partialDecoding || op == oend || iend - ip <= 2) break;`
      have hAfterClamp :
          ∀ (ll' : Nat) (m_c : Mem),
            ll' ≤ remIn →
            ll' ≤ remOut →
            ((x.partialDecode = false ∧ ll' = ll ∧ ll = remIn) ∨
             (x.partialDecode = true ∧ ll' = min (min ll remIn) remOut)) →
            BytesIn m_c x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) →
            BytesIn m_c x.bSrc x.srcOff x.srcBytes →
            Mem.rangePerm m_c x.bDst x.dstOff oendCur .Cur .Writable = true →
            Lz4Consts m_c →
            PermsGe (fun _ _ => True) m₀ m_c →
            Mem.Wf m_c →
            m₀.nextblock + 36 ≤ m_c.nextblock →
            Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_c
              (((frameNoDict x
                (some (x.srcOff + ipAfterLL)) (some iendCur)
                (some opCur) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none).set 29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
                30 (some (.Vlong (Wrd.repr 64 ll')))) →
            Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
              (.State fn_LZ4_decompress_generic
                (dropSeq 2 (match headSeq 1 sSafeElse with | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
                (.Kseq (dropSeq 2 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k)) e m_c) := by
        intro ll' m_c hll'_in hll'_out hll'_case hHist_c hSrc_c hW_c hConsts_c hK_c hwf_c hnext_c hL_mm
        let lastLits := (x.srcBytes.drop ipAfterLL).take ll'
        have hlast_len : lastLits.length = ll' := by simp [lastLits]; omega
        have hlast_in : BytesIn m_c x.bSrc ((x.srcOff + ipAfterLL : Nat) : Int) lastLits := by
          have hw := bytesIn_window hSrc_c ipAfterLL ll' (by omega)
          have hoff : (x.srcOff : Int) + (ipAfterLL : Int) = ((x.srcOff + ipAfterLL : Nat) : Int) := by omega
          rwa [hoff] at hw
        refine wp_det det_seq (wp_det det_do ?_)
        csp_call (memmove_ok S hC)
        refine ⟨⟨x.bDst, opCur, x.bSrc, x.srcOff + ipAfterLL, lastLits⟩, ?_, ?_⟩
        · spec_open
          exact ⟨by rw [hlast_len], hlast_in,
            rangePerm_sub hW_c (by omega) (by rw [hlast_len]; omega),
            weakValid_of_rangePerm_le hW_c (by omega) (by omega) (by omega),
            weakValid_of_bytesIn hSrc_c (by omega) (by omega) (by omega),
            by rw [hlast_len]; omega, by rw [hlast_len]; omega⟩
        · intro t' v' m1 hpost1 _
          apply wp_mem_wf; intro hwf1
          dsimp only [memmoveSpec] at hpost1
          rcases hpost1 with ⟨rfl, -, hcop_last, hmod1⟩
          rw [hlast_len] at hmod1
          have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK_c hmod1
          have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext_c hmod1.unch.nextblock
          have hConsts1 : Lz4Consts m1 := consts_of_modif_dst hwf_c hConsts_c hmod1 hbInc hbDec hbRvl
          have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
            hmod1.bytesIn hwf_c hSrc_c fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact hne hb
              · omega
              · omega
          have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hmod1.rangePerm hwf_c hW_c fun _ _ _ => trivial
          have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
            (loc_modifies hL_mm hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
              fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
          have hHistPrev1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
            hmod1.bytesIn hwf_c hHist_c fun i h1 h2 ⟨_, hlo, _⟩ => by
              simp only [List.length_append] at h2
              dsimp only [lowPrefixOff, opCur] at h2 hlo; omega
          have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ (mid ++ lastLits)) :=
            bytesIn_prefix_extend hpre_le hHistPrev1 hcop_last
          have hOut1 : BytesIn m1 x.bDst x.dstOff (mid ++ lastLits) := by
            have hw := bytesIn_window hHist1 x.prefixBytes.length (mid ++ lastLits).length (by simp)
            have hdrop : ((x.prefixBytes ++ (mid ++ lastLits)).drop x.prefixBytes.length).take (mid ++ lastLits).length =
                mid ++ lastLits := by
              rw [List.drop_left, List.take_length]
            rw [hdrop] at hw
            have hoff : (lowPrefixOff x : Int) + (x.prefixBytes.length : Int) = (x.dstOff : Int) := by
              dsimp only [lowPrefixOff]; omega
            rwa [hoff] at hw
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `ip += ll';`
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_ll1 := ev_loc_of_getElem? hL1 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hadd_ip1 : semBinaryOperation ge.genvCenv .Oadd
              (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLL))) T3 (.Vlong (Wrd.repr 64 ll')) T8 m1 =
              some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLL + ll')))) := by
            have h := semAdd_T3_u64 ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterLL : Nat) : Int))
              (u := ll') (by omega) m1
            have heq : ((x.srcOff + ipAfterLL : Nat) : Int) + (ll' : Int) =
                ((x.srcOff + (ipAfterLL + ll') : Nat) : Int) := by omega
            rwa [heq] at h
          refine wp_assignop_loc_at' (C := id) rfl hL1 (x := 5714) (by decide) rfl rfl rfl rfl rfl
            hev_ll1 hadd_ip1 rfl fun m2 hL2 hst2 => ?_
          have hlink2 := local_store_link hst2
          have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
          have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
          have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
          have hConsts2 : Lz4Consts m2 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
          have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
          have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ (mid ++ lastLits)) :=
            hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
          have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
          have hOut2 : BytesIn m2 x.bDst x.dstOff (mid ++ lastLits) :=
            hlink2.bytesIn hwf1 hOut1 fun _ _ _ => hbDst_lt
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `op += ll';`
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_ll2 := ev_loc_of_getElem? hL2 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hadd_op2 : semBinaryOperation ge.genvCenv .Oadd
              (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll')) T8 m2 =
              some (.Vptr x.bDst (Ptrofs.repr (opCur + ll'))) := by
            have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ll') (by omega) m2
            have heq : (opCur : Int) + (ll' : Int) = ((opCur + ll' : Nat) : Int) := by omega
            rwa [heq] at h
          refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5720) (by decide) rfl rfl rfl rfl rfl
            hev_ll2 hadd_op2 rfl fun m3 hL3 hst3 => ?_
          have hlink3 := local_store_link hst3
          have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
          have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
          have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
          have hConsts3 : Lz4Consts m3 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
          have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
          have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ (mid ++ lastLits)) :=
            hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
          have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
          have hOut3 : BytesIn m3 x.bDst x.dstOff (mid ++ lastLits) :=
            hlink3.bytesIn hwf2 hOut2 fun _ _ _ => hbDst_lt
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- `if (!partialDecoding || (op == oend) || ((size_t)(iend - ip) <= 2)) break;`
          refine wp_det det_if ?_
          have hev_p3 := ev_loc_of_getElem? hL3 (x := 1554462362287295468211122841) (ty := T17)
            (by decide) rfl rfl rfl rfl rfl rfl
          have hfinal_len : (mid ++ lastLits).length ≤ outCap x := by
            rw [List.length_append, hlast_len]; omega
          have hcast_op3 : ((x.dstOff : Int) + ((mid ++ lastLits).length : Int)) =
              ((opCur + ll' : Nat) : Int) := by
            rw [List.length_append, hlast_len]; omega
          rcases hll'_case with ⟨hpd_f, hll'_eq, hll_eq_in⟩ | ⟨hpd_t, hll'_min⟩
          · -- `partialDecode = false`: `!0 = 1` -> `break;`
            have hev_notp : Cstrategy.EvalSimpleRvalue ge e m3
                (.Eunop .Onotbool (.Evalof (.Evar 1554462362287295468211122841 T17) T17) T17)
                (.Vint (Wrd.repr 32 1)) :=
              ev_unop hev_p3 (by rw [partialInt, hpd_f]; rfl)
            refine wp_seqor_at (C := fun r => .Eseqor r _ T17) rfl hev_notp (b := true) rfl ?_
            refine wp_seqor_at (C := id) rfl (.esr_val _ _) (b := true) rfl ?_
            refine wp_det (det_val_if (b := true) rfl) ?_
            refine wp_det det_break_seq (wp_det det_break_seq ?_)
            have hdec : DecodesSpec x (mid ++ lastLits) := by
              unfold DecodesSpec; rw [hpd_f]; simp only [Bool.false_eq_true, ite_false]
              exact ⟨ipRel, mid, hsteps, tok, ll, ipAfterLL, hip_lt,
                by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega,
                by simp [lastLits, hll'_eq]⟩
            exact hC_k.brk E0 m3 ⟨rfl, hsrcPos, houtPos, mid ++ lastLits, hfinal_len, hdec, hOut3,
              hK3, hwf3, hnext3, _, hL3, rfl, by rw [hcast_op3]; rfl⟩ n hn
          · -- `partialDecode = true`: `!1 = 0` -> check `(op == oend)` then `((size_t)(iend - ip) <= 2)`
            have hev_notp : Cstrategy.EvalSimpleRvalue ge e m3
                (.Eunop .Onotbool (.Evalof (.Evar 1554462362287295468211122841 T17) T17) T17)
                (.Vint (Wrd.repr 32 0)) :=
              ev_unop hev_p3 (by rw [partialInt, hpd_t]; rfl)
            refine wp_seqor_at (C := fun r => .Eseqor r _ T17) rfl hev_notp (b := false) rfl ?_
            have hev_op3 := ev_loc_of_getElem? hL3 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hev_oend3 := ev_loc_of_getElem? hL3 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            have hw_op3 : Mem.weakValidPointer m3 x.bDst (opCur + ll') = true :=
              weakValid_of_rangePerm_le hW3 (by omega) (by omega) (by omega)
            have hw_oend3 : Mem.weakValidPointer m3 x.bDst oendCur = true :=
              weakValid_of_rangePerm_le hW3 (by omega) (by omega) (by omega)
            have hev_opeq : Cstrategy.EvalSimpleRvalue ge e m3
                (.Ebinop .Oeq (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 20280216 T3) T3) T17)
                (Val.ofBool (decide (((opCur + ll' : Nat) : Int) = (oendCur : Int)))) :=
              ev_binop hev_op3 hev_oend3
                (semEq_T3 ge.genvCenv (m := m3) (b := x.bDst)
                  (x := ((opCur + ll' : Nat) : Int)) (y := (oendCur : Int))
                  ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_op3 hw_oend3)
            by_cases hop_full : ((opCur + ll' : Nat) : Int) = (oendCur : Int)
            · -- `op == oend` -> `break;`
              rw [show decide (((opCur + ll' : Nat) : Int) = (oendCur : Int)) = true by simp [hop_full]] at hev_opeq
              refine wp_paren_at (C := fun r => .Eseqor r _ T17) rfl hev_opeq rfl ?_
              refine wp_seqor_at (C := id) rfl (.esr_val _ _) (b := true) rfl ?_
              refine wp_det (det_val_if (b := true) rfl) ?_
              refine wp_det det_break_seq (wp_det det_break_seq ?_)
              have hdec : DecodesSpec x (mid ++ lastLits) := by
                unfold DecodesSpec; rw [hpd_t]; simp only [ite_true]
                refine Or.inr ⟨ipRel, mid, hsteps, Or.inl ⟨tok, ll, ipAfterLL, hip_lt,
                  by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega, ?_, ?_⟩⟩
                · simp only [remIn, remOut] at hll'_min; rw [← hll'_min]
                · simp only [remIn, remOut] at hll'_min; rw [← hll'_min]; left
                  simp only [opCur, oendCur] at hop_full; omega
              exact hC_k.brk E0 m3 ⟨rfl, hsrcPos, houtPos, mid ++ lastLits, hfinal_len, hdec, hOut3,
                hK3, hwf3, hnext3, _, hL3, rfl, by rw [hcast_op3]; rfl⟩ n hn
            · -- `op != oend` -> evaluate `(size_t)(iend - ip) <= 2`
              rw [show decide (((opCur + ll' : Nat) : Int) = (oendCur : Int)) = false from decide_eq_false hop_full] at hev_opeq
              refine wp_paren_at (C := fun r => .Eseqor r _ T17) rfl hev_opeq rfl ?_
              refine wp_seqor_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
              have hev_iend3 := ev_loc_of_getElem? hL3 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
              have hev_ip3 := ev_loc_of_getElem? hL3 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
              let remIn3 := x.srcBytes.length - (ipAfterLL + ll')
              have hsub3 : (iendCur : Int) - ((x.srcOff + (ipAfterLL + ll') : Nat) : Int) = (remIn3 : Int) := by
                omega
              have hev_rem3 : Cstrategy.EvalSimpleRvalue ge e m3
                  (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
                  (.Vlong (Wrd.repr 64 remIn3)) :=
                ev_cast (ev_binop hev_iend3 hev_ip3 (by
                  have h := semSub_T3 ge.genvCenv m3 x.bSrc (iendCur : Int) ((x.srcOff + (ipAfterLL + ll') : Nat) : Int)
                  rwa [hsub3] at h)) rfl
              have hev_le2 : Cstrategy.EvalSimpleRvalue ge e m3
                  (.Ebinop .Ole
                    (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
                    (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
                  (Val.ofBool (decide (remIn3 ≤ 2))) :=
                ev_binop hev_rem3 (.esr_val _ _) (by
                  dsimp only [semBinaryOperation, Expr.typeof]
                  unfold semCmp
                  rw [show classifyCmp T8 T17 = CmpCase.default from rfl]
                  unfold semBinarith
                  rw [show classifyBinarith T8 T17 = BinarithCase.l .Unsigned from rfl]
                  dsimp only [binarithType]
                  have hc1 : semCast (.Vlong (Wrd.repr 64 remIn3)) T8 (.Tlong .Unsigned noattr) m3 =
                      some (.Vlong (Wrd.repr 64 remIn3)) := rfl
                  have hc2 : semCast (.Vint (Wrd.repr 32 2)) T17 (.Tlong .Unsigned noattr) m3 =
                      some (.Vlong (Wrd.repr 64 2)) := rfl
                  rw [hc1, hc2]; dsimp only
                  have h := sem_u64_le ge.genvCenv (a := remIn3) (b := 2) (by omega) (by decide) m3
                  exact h)
              by_cases hle2 : remIn3 ≤ 2
              · -- `iend - ip <= 2` -> `break;`
                rw [show decide (remIn3 ≤ 2) = true by simp [hle2]] at hev_le2
                refine wp_paren_at (C := id) rfl hev_le2 rfl ?_
                refine wp_det (det_val_if (b := true) rfl) ?_
                refine wp_det det_break_seq (wp_det det_break_seq ?_)
                have hdec : DecodesSpec x (mid ++ lastLits) := by
                  unfold DecodesSpec; rw [hpd_t]; simp only [ite_true]
                  refine Or.inr ⟨ipRel, mid, hsteps, Or.inl ⟨tok, ll, ipAfterLL, hip_lt,
                    by rw [List.getElem?_eq_getElem hip_lt, htok_eq], hdecLL, by omega, ?_, ?_⟩⟩
                  · simp only [remIn, remOut] at hll'_min; rw [← hll'_min]
                  · simp only [remIn, remOut] at hll'_min; rw [← hll'_min]; right; omega
                exact hC_k.brk E0 m3 ⟨rfl, hsrcPos, houtPos, mid ++ lastLits, hfinal_len, hdec, hOut3,
                  hK3, hwf3, hnext3, _, hL3, rfl, by rw [hcast_op3]; rfl⟩ n hn
              · -- `op < oend` AND `iend - ip > 2` -> `ll' = ll`, continue to `step_read_offset`!
                rw [show decide (remIn3 ≤ 2) = false by simp [hle2]] at hev_le2
                refine wp_paren_at (C := id) rfl hev_le2 rfl ?_
                refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
                have hll'_eq_ll : ll' = ll := by omega
                have hL3_clean : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3
                    ((frameNoDict x
                      (some (x.srcOff + (ipAfterLL + ll))) (some iendCur)
                      (some (opCur + ll)) (some oendCur)
                      (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                      none none none).set
                      29 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
                  subst hll'_eq_ll
                  refine loc_weaken_vals hL3 rfl fun i v hv => ?_
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
                    17 | 18 | 19 | 20 | 21 | 29 => exact hv
                  | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
                  | _ + 36 => cases hv
                refine hAfterLits m3 (by omega) (by omega)
                  (by subst hll'_eq_ll; simpa [lastLits, List.append_assoc] using hHist3)
                  hSrc3 hW3 hConsts3 hK3 hwf3 hnext3 hL3_clean
      -- Helper: collapse `hL_` into clean `frameNoDict + tok + ll`
      have hL_base : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_
          (((frameNoDict x
            (some (x.srcOff + ipAfterLL)) (some iendCur)
            (some opCur) (some oendCur)
            (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
            none none none).set 29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
            30 (some (.Vlong (Wrd.repr 64 ll)))) := by
        refine loc_weaken_vals hL_ rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
          17 | 18 | 19 | 20 | 21 =>
          rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)] at hv
          exact hsub_ _ _ hv
        | 29 =>
          rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by rw [frameNoDict_length]; decide)] at hv
          have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact htok_
        | 30 =>
          rw [List.getElem?_set_self (by simp only [List.length_set, frameNoDict_length]; decide)] at hv
          have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact hll_
        | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 31 | 32 | 33 | 34 | 35 =>
          rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)] at hv; cases hv
        | _ + 36 =>
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hv; cases hv
      -- 2. `if (partialDecoding) { ll = MIN(ll, remIn); ll = MIN(ll, remOut); } else if ((ll != remIn) || (ll > remOut)) { ... }`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_part := ev_loc_of_getElem? hL_ (x := 1554462362287295468211122841) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl (hsub_ 4 _ rfl)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_part) ?_
      cases hpd : x.partialDecode with
      | true =>
        -- `partialDecoding != 0`: clamp `ll = MIN(ll, remIn); ll = MIN(ll, remOut);`
        have hbv_t : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m_ = some true := by
          rw [partialInt, hpd]; rfl
        refine wp_det (det_val_if (b := true) hbv_t) ?_
        -- 2a. `ll = (ll < remIn) ? ll : remIn;`
        refine wp_det det_seq (wp_det det_do ?_)
        let ll1 := min ll remIn
        have hev_lt_in : Cstrategy.EvalSimpleRvalue ge e m_
            (.Ebinop .Olt (.Evalof (.Evar 5461 T8) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (ll < remIn))) :=
          ev_binop hev_ll_ hev_remIn (semLt_u64 ge.genvCenv (by omega) hremIn_lt m_)
        -- Shared continuation after step 2a (`ll = ll1` in `m_a`)
        have hAfterMin1 :
            ∀ (m_a : Mem),
              BytesIn m_a x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) →
              BytesIn m_a x.bSrc x.srcOff x.srcBytes →
              Mem.rangePerm m_a x.bDst x.dstOff oendCur .Cur .Writable = true →
              Lz4Consts m_a →
              PermsGe (fun _ _ => True) m₀ m_a →
              Mem.Wf m_a →
              m₀.nextblock + 36 ≤ m_a.nextblock →
              Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_a
                (((frameNoDict x
                  (some (x.srcOff + ipAfterLL)) (some iendCur)
                  (some opCur) (some oendCur)
                  (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                  none none none).set 29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
                  30 (some (.Vlong (Wrd.repr 64 ll1)))) →
              Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
                (.State fn_LZ4_decompress_generic
                  (.Sdo (.Eassign (.Evar 5461 T8)
                    (.Econdition
                      (.Ebinop .Olt (.Evalof (.Evar 5461 T8) T8)
                        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
                      (.Evalof (.Evar 5461 T8) T8)
                      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T8) T8))
                  (.Kseq (dropSeq 2 (match headSeq 1 sSafeElse with | .Sifthenelse _ s1 _ => s1 | _ => .Sskip))
                    (.Kseq (dropSeq 2 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k))) e m_a) := by
          intro m_a hHist_a hSrc_a hW_a hConsts_a hK_a hwf_a hnext_a hL_a
          refine wp_det det_do ?_
          have hev_ll_a := ev_loc_of_getElem? hL_a (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_oend_a := ev_loc_of_getElem? hL_a (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_op_a := ev_loc_of_getElem? hL_a (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_remOut_a : Cstrategy.EvalSimpleRvalue ge e m_a
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
              (.Vlong (Wrd.repr 64 remOut)) :=
            ev_cast (ev_binop hev_oend_a hev_op_a (by
              have h := semSub_T3 ge.genvCenv m_a x.bDst oendCur opCur
              rwa [hremOut_eq] at h)) rfl
          have hev_lt_out : Cstrategy.EvalSimpleRvalue ge e m_a
              (.Ebinop .Olt (.Evalof (.Evar 5461 T8) T8)
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
              (Val.ofBool (decide (ll1 < remOut))) :=
            ev_binop hev_ll_a hev_remOut_a (semLt_u64 ge.genvCenv (by omega) hremOut_lt m_a)
          let ll2 := min ll1 remOut
          by_cases hlt2 : ll1 < remOut
          · rw [show decide (ll1 < remOut) = true by simp [hlt2]] at hev_lt_out
            have hll2_eq : ll2 = ll1 := by omega
            refine wp_condition_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_lt_out (b := true) rfl ?_
            refine wp_paren_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_ll_a rfl ?_
            refine wp_set_loc_at' (C := id) rfl hL_a (x := 5461) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m_b hL_b hst_b => ?_
            have hlink_b := local_store_link hst_b
            have hwf_b : Mem.Wf m_b := Mem.wf_store_of_success hwf_a hst_b
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            exact hAfterClamp ll2 m_b (by omega) (by omega) (Or.inr ⟨hpd, rfl⟩)
              (hlink_b.bytesIn hwf_a hHist_a fun _ _ _ => hbDst_lt)
              (hlink_b.bytesIn hwf_a hSrc_a fun _ _ _ => hbSrc_lt)
              (hlink_b.rangePerm hwf_a hW_a fun _ _ _ => trivial)
              (consts_of_local_store hL.wf₀ hConsts0 hConsts_a (Nat.le_trans (Nat.le_add_right _ _) hnext_a) hst_b)
              (pk_link hK_a hlink_b) hwf_b (Nat.le_trans hnext_a hlink_b.unch.nextblock)
              (by
                rw [show idx fn_LZ4_decompress_generic 5461 = 30 from rfl, List.set_set, ← hll2_eq] at hL_b
                exact hL_b)
          · rw [show decide (ll1 < remOut) = false by simp [hlt2]] at hev_lt_out
            have hll2_eq : ll2 = remOut := by omega
            refine wp_condition_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_lt_out (b := false) rfl ?_
            refine wp_paren_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_remOut_a rfl ?_
            refine wp_set_loc_at' (C := id) rfl hL_a (x := 5461) (by decide) rfl rfl rfl rfl
              (.esr_val _ _) rfl rfl fun m_b hL_b hst_b => ?_
            have hlink_b := local_store_link hst_b
            have hwf_b : Mem.Wf m_b := Mem.wf_store_of_success hwf_a hst_b
            refine wp_det det_val_do (wp_det det_skip_seq ?_)
            exact hAfterClamp ll2 m_b (by omega) (by omega) (Or.inr ⟨hpd, rfl⟩)
              (hlink_b.bytesIn hwf_a hHist_a fun _ _ _ => hbDst_lt)
              (hlink_b.bytesIn hwf_a hSrc_a fun _ _ _ => hbSrc_lt)
              (hlink_b.rangePerm hwf_a hW_a fun _ _ _ => trivial)
              (consts_of_local_store hL.wf₀ hConsts0 hConsts_a (Nat.le_trans (Nat.le_add_right _ _) hnext_a) hst_b)
              (pk_link hK_a hlink_b) hwf_b (Nat.le_trans hnext_a hlink_b.unch.nextblock)
              (by
                rw [show idx fn_LZ4_decompress_generic 5461 = 30 from rfl, List.set_set, ← hll2_eq] at hL_b
                exact hL_b)
        by_cases hlt1 : ll < remIn
        · rw [show decide (ll < remIn) = true by simp [hlt1]] at hev_lt_in
          have hll1_eq : ll1 = ll := by omega
          refine wp_condition_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_lt_in (b := true) rfl ?_
          refine wp_paren_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_ll_ rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL_base (x := 5461) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m_a hL_a hst_a => ?_
          have hlink_a := local_store_link hst_a
          have hwf_a : Mem.Wf m_a := Mem.wf_store_of_success hwf_ hst_a
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          exact hAfterMin1 m_a
            (hlink_a.bytesIn hwf_ hHist_ fun _ _ _ => hbDst_lt)
            (hlink_a.bytesIn hwf_ hSrc_ fun _ _ _ => hbSrc_lt)
            (hlink_a.rangePerm hwf_ hW_ fun _ _ _ => trivial)
            (consts_of_local_store hL.wf₀ hConsts0 hConsts_ (Nat.le_trans (Nat.le_add_right _ _) hnext_) hst_a)
            (pk_link hK_ hlink_a) hwf_a (Nat.le_trans hnext_ hlink_a.unch.nextblock)
            (by
              rw [show idx fn_LZ4_decompress_generic 5461 = 30 from rfl, List.set_set, ← hll1_eq] at hL_a
              exact hL_a)
        · rw [show decide (ll < remIn) = false by simp [hlt1]] at hev_lt_in
          have hll1_eq : ll1 = remIn := by omega
          refine wp_condition_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_lt_in (b := false) rfl ?_
          refine wp_paren_at (C := fun a => .Eassign (.Evar 5461 T8) a T8) rfl hev_remIn rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL_base (x := 5461) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m_a hL_a hst_a => ?_
          have hlink_a := local_store_link hst_a
          have hwf_a : Mem.Wf m_a := Mem.wf_store_of_success hwf_ hst_a
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          exact hAfterMin1 m_a
            (hlink_a.bytesIn hwf_ hHist_ fun _ _ _ => hbDst_lt)
            (hlink_a.bytesIn hwf_ hSrc_ fun _ _ _ => hbSrc_lt)
            (hlink_a.rangePerm hwf_ hW_ fun _ _ _ => trivial)
            (consts_of_local_store hL.wf₀ hConsts0 hConsts_ (Nat.le_trans (Nat.le_add_right _ _) hnext_) hst_a)
            (pk_link hK_ hlink_a) hwf_a (Nat.le_trans hnext_ hlink_a.unch.nextblock)
            (by
              rw [show idx fn_LZ4_decompress_generic 5461 = 30 from rfl, List.set_set, ← hll1_eq] at hL_a
              exact hL_a)
      | false =>
        have hbv_f : boolVal (.Vint (Wrd.repr 32 (partialInt x))) T17 m_ = some false := by
          rw [partialInt, hpd]; rfl
        refine wp_det (det_val_if (b := false) hbv_f) ?_
        -- `else if ((ll != remIn) || (ll > remOut))`
        refine wp_det det_if ?_
        have hev_ne_in : Cstrategy.EvalSimpleRvalue ge e m_
            (.Ebinop .One (.Evalof (.Evar 5461 T8) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (ll ≠ remIn))) :=
          ev_binop hev_ll_ hev_remIn (sem_u64_ne ge.genvCenv (by omega) (by omega) m_)
        have hev_gt_out : Cstrategy.EvalSimpleRvalue ge e m_
            (.Ebinop .Ogt (.Evalof (.Evar 5461 T8) T8)
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17)
            (Val.ofBool (decide (remOut < ll))) :=
          ev_binop hev_ll_ hev_remOut (semGt_u64 ge.genvCenv (by omega) (by omega) m_)
        -- Error body: `if (ll <= remIn && ll + 12 > remOut) goto _dst_too_small; goto _output_error;`
        have herr_body :
            ∀ s_rest : Statement,
            Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
              (.State fn_LZ4_decompress_generic
                (.Ssequence
                  (.Sifthenelse
                    (.Eseqand
                      (.Ebinop .Ole (.Evalof (.Evar 5461 T8) T8)
                        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
                      (.Ebinop .Ogt (.Ebinop .Oadd (.Evalof (.Evar 5461 T8) T8) (.Eval (.Vint (Wrd.repr 32 12)) T17) T8)
                        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8) T17) T17)
                    (.Sgoto lblDstTooSmall) .Sskip)
                  (.Sgoto lblOutputError))
                (.Kseq s_rest (.Kseq (dropSeq 2 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k))) e m_) := by
          intro s_rest
          have hgoto_out :
              Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
                (.State fn_LZ4_decompress_generic (.Sgoto lblOutputError)
                  (.Kseq s_rest (.Kseq (dropSeq 2 sSafeElse) (.Kseq (dropSeq 7 sSafeLoopBody) k))) e m_) :=
            wp_goto_lbl (lbl := lblOutputError) (by simpa [callCont] using hk) hn hLbl
              findLabel_outputError
              (by
                simp only [labelInv, show lblOutputError ≠ lblSafeDecode by decide,
                  show lblOutputError ≠ lblSafeMatchCopy by decide,
                  show lblOutputError ≠ lblSafeMatchCopyBody by decide, ite_false, ite_true]
                exact ⟨rfl, _, hL_, hsub_ 9 _ rfl, hK_, hwf_, hnext_⟩)
          refine wp_det det_seq (wp_det det_if ?_)
          have hev_le_in : Cstrategy.EvalSimpleRvalue ge e m_
              (.Ebinop .Ole (.Evalof (.Evar 5461 T8) T8)
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8) T17)
              (Val.ofBool (decide (ll ≤ remIn))) :=
            ev_binop hev_ll_ hev_remIn (sem_u64_le ge.genvCenv (by omega) (by omega) m_)
          by_cases hle_in : ll ≤ remIn
          · rw [show decide (ll ≤ remIn) = true by simp [hle_in]] at hev_le_in
            refine wp_seqand_at (C := id) rfl hev_le_in (b := true) rfl ?_
            by_cases hgt12 : remOut < ll + 12
            · rw [show decide (remOut < ll + 12) = true by simp [hgt12]] at hev_c1
              refine wp_paren_at (C := id) rfl hev_c1 rfl ?_
              refine wp_det (det_val_if (b := true) rfl) ?_
              exact wp_goto_lbl (lbl := lblDstTooSmall) (by simpa [callCont] using hk) hn hLbl
                findLabel_dstTooSmall
                (by
                  simp only [labelInv, show lblDstTooSmall ≠ lblSafeDecode by decide,
                    show lblDstTooSmall ≠ lblSafeMatchCopy by decide,
                    show lblDstTooSmall ≠ lblSafeMatchCopyBody by decide,
                    show lblDstTooSmall ≠ lblOutputError by decide, ite_false, ite_true]
                  exact ⟨rfl, _, hL_, hsub_ 9 _ rfl, hK_, hwf_, hnext_⟩)
            · rw [show decide (remOut < ll + 12) = false by simp [hgt12]] at hev_c1
              refine wp_paren_at (C := id) rfl hev_c1 rfl ?_
              refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hgoto_out)
          · rw [show decide (ll ≤ remIn) = false by simp [hle_in]] at hev_le_in
            refine wp_seqand_at (C := id) rfl hev_le_in (b := false) rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hgoto_out)
        by_cases hne_in : ll ≠ remIn
        · rw [show decide (ll ≠ remIn) = true by simp [hne_in]] at hev_ne_in
          refine wp_seqor_at (C := id) rfl hev_ne_in (b := true) rfl ?_
          refine wp_det (det_val_if (b := true) rfl) (herr_body _)
        · rw [show decide (ll ≠ remIn) = false by simp [hne_in]] at hev_ne_in
          refine wp_seqor_at (C := id) rfl hev_ne_in (b := false) rfl ?_
          by_cases hgt_out : remOut < ll
          · rw [show decide (remOut < ll) = true by simp [hgt_out]] at hev_gt_out
            refine wp_paren_at (C := id) rfl hev_gt_out rfl ?_
            refine wp_det (det_val_if (b := true) rfl) (herr_body _)
          · -- Valid last literals: `ll == remIn` and `ll ≤ remOut`!
            have hll_eq_in : ll = remIn := Classical.not_not.mp hne_in
            have hll_le_out : ll ≤ remOut := Nat.le_of_not_lt hgt_out
            rw [show decide (remOut < ll) = false by simp [hgt_out]] at hev_gt_out
            refine wp_paren_at (C := id) rfl hev_gt_out rfl ?_
            refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
            exact hAfterClamp ll m_ (by omega) hll_le_out (Or.inl ⟨hpd, rfl, hll_eq_in⟩)
              hHist_ hSrc_ hW_ hConsts_ hK_ hwf_ hnext_ hL_base
    by_cases hc1 : remOut < ll + 12
    · rw [show decide (remOut < ll + 12) = true by simp [hc1]] at hev_c1
      refine wp_seqor_at (C := id) rfl hev_c1 (b := true) rfl ?_
      refine wp_det (det_val_if (b := true) rfl) hlast_branch
    · rw [show decide (remOut < ll + 12) = false by simp [hc1]] at hev_c1
      refine wp_seqor_at (C := id) rfl hev_c1 (b := false) rfl ?_
      by_cases hc2 : remIn < ll + 8
      · rw [show decide (remIn < ll + 8) = true by simp [hc2]] at hev_c2
        refine wp_paren_at (C := id) rfl hev_c2 rfl ?_
        refine wp_det (det_val_if (b := true) rfl) hlast_branch
      · -- General case: `ll + 12 ≤ remOut` AND `ll + 8 ≤ remIn` -> `LZ4_wildCopy8`!
        have hll12_le : ll + 12 ≤ remOut := Nat.le_of_not_lt hc1
        have hll8_le : ll + 8 ≤ remIn := Nat.le_of_not_lt hc2
        rw [show decide (remIn < ll + 8) = false by simp [hc2]] at hev_c2
        refine wp_paren_at (C := id) rfl hev_c2 rfl ?_
        refine wp_det (det_val_if (b := false) rfl) ?_
        -- 1. `cpy = op + ll;` (slot 39, `403020`)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_op_ := ev_loc_of_getElem? hL_ (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl (hsub_ 13 _ rfl)
        let opAfterLit := opCur + ll
        have hadd_cpy : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll)) T8 m_ =
            some (.Vptr x.bDst (Ptrofs.repr opAfterLit)) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ll) (by omega) m_
          have heq : (opCur : Int) + (ll : Int) = (opAfterLit : Int) := by omega
          rwa [heq] at h
        refine wp_set_loc_at' (C := id) rfl hL_ (x := 403020) (by decide) rfl rfl rfl rfl
          (ev_binop hev_op_ hev_ll_ hadd_cpy) rfl rfl fun m1 hL1 hst1 => ?_
        have hlink1 := local_store_link hst1
        have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf_ hst1
        have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK_ hlink1
        have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext_ hlink1.unch.nextblock
        have hConsts1 : Lz4Consts m1 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts_ (Nat.le_trans (Nat.le_add_right _ _) hnext_) hst1
        have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf_ hSrc_ fun _ _ _ => hbSrc_lt
        have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
          hlink1.bytesIn hwf_ hHist_ fun _ _ _ => hbDst_lt
        have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink1.rangePerm hwf_ hW_ fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- 2. `LZ4_wildCopy8(op, ip, cpy);`
        let wcLen := wildCopyLen 8 opCur opAfterLit
        obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen8_bounds opCur ll
        have hwc_ge' : ll ≤ wcLen := hwc_ge
        have hwc_le' : wcLen ≤ ll + 8 := hwc_le
        let wcBytes := (x.srcBytes.drop ipAfterLL).take wcLen
        have hwc_len : wcBytes.length = wcLen := by simp [wcBytes]; omega
        have hwc_in : BytesIn m1 x.bSrc ((x.srcOff + ipAfterLL : Nat) : Int) wcBytes := by
          have hw := bytesIn_window hSrc1 ipAfterLL wcLen (by omega)
          have hoff : (x.srcOff : Int) + (ipAfterLL : Int) = ((x.srcOff + ipAfterLL : Nat) : Int) := by omega
          rwa [hoff] at hw
        have hL1_wc : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
            ((((frameNoDict x
              (some (x.srcOff + ipAfterLL)) (some iendCur)
              (some opCur) (some oendCur)
              (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
              none none none).set
              29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
              30 (some (.Vlong (Wrd.repr 64 ll)))).set
              33 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit)))) := by
          have hL1' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
              (vs_.set 33 (some (.Vptr x.bDst (Ptrofs.repr opAfterLit)))) := hL1
          refine loc_weaken_vals hL1' rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
            17 | 18 | 19 | 20 | 21 =>
            rw [List.getElem?_set_ne (by decide)]
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_set_ne (by decide)] at hv
            exact hsub_ _ _ hv
          | 29 =>
            rw [List.getElem?_set_ne (by decide)]
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_set_self (by rw [frameNoDict_length]; decide)] at hv
            have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact htok_
          | 30 =>
            rw [List.getElem?_set_ne (by decide)]
            rw [List.getElem?_set_ne (by decide),
              List.getElem?_set_self (by simp only [List.length_set, frameNoDict_length]; decide)] at hv
            have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact hll_
          | 33 =>
            rw [List.getElem?_set_self (by omega)]
            rw [List.getElem?_set_self (by simp only [List.length_set, frameNoDict_length]; decide)] at hv
            exact hv
          | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 31 | 32 | 34 | 35 =>
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_set_ne (by decide)] at hv; cases hv
          | _ + 36 =>
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega)] at hv; cases hv
        refine wp_det det_seq (wp_det det_do ?_)
        csp_call (LZ4_wildCopy8_disjoint_ok S hS hC)
        refine ⟨⟨x.bDst, opCur, x.bSrc, x.srcOff + ipAfterLL, opAfterLit, wcBytes⟩, ?_, ?_⟩
        · spec_open
          refine ⟨rfl, hwc_len, hwc_in,
            rangePerm_sub hW1 (by omega) (by rw [hwc_len]; omega),
            weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
            ?_, by rw [hwc_len]; omega, by rw [hwc_len]; omega, by omega⟩
          rcases hdisj hsrcPos houtPos with hne | hle | hge
          · exact Or.inl hne
          · exact Or.inr (Or.inl (by rw [hwc_len]; omega))
          · exact Or.inr (Or.inr (by rw [hwc_len]; omega))
        · intro t2 v2 m2 hpost2 _
          apply wp_mem_wf; intro hwf2
          dsimp only [wildCopyDisjointSpec] at hpost2
          rcases hpost2 with ⟨rfl, -, hcop_wc, hmod2⟩
          rw [hwc_len] at hmod2
          have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
          have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
          have hL2 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2 _ :=
            (loc_modifies hL1_wc hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
              fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
          have hConsts2 : Lz4Consts m2 := consts_of_modif_dst hwf1 hConsts1 hmod2 hbInc hbDec hbRvl
          have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes :=
            hmod2.bytesIn hwf1 hSrc1 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
              rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact hne hb
              · omega
              · omega
          have hHistPrev2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
            hmod2.bytesIn hwf1 hHist1 fun i h1 h2 ⟨_, hlo, _⟩ => by
              simp only [List.length_append] at h2
              dsimp only [lowPrefixOff, opCur] at h2 hlo; omega
          let lits := (x.srcBytes.drop ipAfterLL).take ll
          have hlits_len : lits.length = ll := by simp [lits]; omega
          have hlits_in2 : BytesIn m2 x.bDst opCur lits := by
            have htk := bytesIn_window hcop_wc 0 ll (by rw [hwc_len]; omega)
            have heq : (wcBytes.drop 0).take ll = lits := by
              simp only [List.drop_zero, wcBytes, lits, List.take_take, Nat.min_eq_left hwc_ge']
            rw [heq] at htk
            have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
            rwa [h0] at htk
          have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) := by
            simpa [List.append_assoc] using bytesIn_prefix_extend hpre_le hHistPrev2 hlits_in2
          have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- 3. `ip += ll;`
          refine wp_det det_seq (wp_det det_do ?_)
          have hev_ll2 := ev_loc_of_getElem? hL2 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hadd_ip2 : semBinaryOperation ge.genvCenv .Oadd
              (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLL))) T3 (.Vlong (Wrd.repr 64 ll)) T8 m2 =
              some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLL + ll)))) := by
            have h := semAdd_T3_u64 ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterLL : Nat) : Int))
              (u := ll) (by omega) m2
            have heq : ((x.srcOff + ipAfterLL : Nat) : Int) + (ll : Int) =
                ((x.srcOff + (ipAfterLL + ll) : Nat) : Int) := by omega
            rwa [heq] at h
          refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5714) (by decide) rfl rfl rfl rfl rfl
            hev_ll2 hadd_ip2 rfl fun m3 hL3 hst3 => ?_
          have hlink3 := local_store_link hst3
          have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
          have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
          have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
          have hConsts3 : Lz4Consts m3 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
          have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
          have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) :=
            hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
          have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- 4. `op = cpy;`
          refine wp_det det_do ?_
          have hev_cpy3 := ev_loc_of_getElem? hL3 (x := 403020) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          refine wp_set_loc_at' (C := id) rfl hL3 (x := 5720) (by decide) rfl rfl rfl rfl
            hev_cpy3 rfl rfl fun m4 hL4_raw hst4 => ?_
          have hlink4 := local_store_link hst4
          have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
          have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
          have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
          have hConsts4 : Lz4Consts m4 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
          have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
          have hHist4 : BytesIn m4 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) :=
            hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
          have hW4 : Mem.rangePerm m4 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- Collapse `hL4_raw` to clean `frameNoDict + tok`
          have hL4 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4
              ((frameNoDict x
                (some (x.srcOff + (ipAfterLL + ll))) (some iendCur)
                (some opAfterLit) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none).set
                29 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
            refine loc_weaken_vals hL4_raw rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
              17 | 18 | 19 | 20 | 21 | 29 => exact hv
            | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
            | _ + 36 => cases hv
          -- 5. Hand off to `hAfterLits` (`offset = LZ4_readLE16(ip); ip += 2; match = op - offset; ml = token & 15;`)
          exact hAfterLits m4 (by omega) (by omega) hHist4 hSrc4 hW4 hConsts4 hK4 hwf4 hnext4 hL4
  -- Step 0 of `sSafeElse`: `if (ll == RUN_MASK)`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ll0 := ev_loc_of_getElem? hL (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl hvs_ll
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_ll_eq15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 5461 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
      (Val.ofBool (decide (ll0 = 15))) :=
    ev_binop hev_ll0 hev_15 (sem_u64_eq_u32 ge.genvCenv (a := ll0) (u := 15) (by omega) (by decide) m)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ll_eq15) ?_
  cases hll_case : decide (ll0 = 15) with
  | false =>
    have hll_lt15 : ll0 < 15 := by have : ll0 ≠ 15 := of_decide_eq_false hll_case; omega
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    have hdecLL : DecodeLen x.srcBytes ll0 ipAfterTok ll0 ipAfterTok := by
      unfold DecodeLen; simp [hll_lt15]
    exact hafter_ll m ll0 ipAfterTok vs (Nat.le_refl _) (by omega) hdecLL (by omega)
      hHist hSrc hW hConsts hK hwf hnext hL hvs_sub hvs_tok hvs_ll
  | true =>
    have hll15 : ll0 = 15 := of_decide_eq_true hll_case
    refine wp_det (det_val_if (b := true) rfl) ?_
    -- `size_t const addl = read_variable_length(&ip, iendRvlLit);` (slot 41, `22336330`)
    refine wp_det det_seq (wp_det det_do ?_)
    obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc hL (hvs_sub 11 _ rfl)
    let rvlSlice := (x.srcBytes.drop ipAfterTok).take (lim.rl - (x.srcOff + ipAfterTok))
    have hrvl_len : rvlSlice.length = lim.rl - (x.srcOff + ipAfterTok) := by
      simp only [rvlSlice, List.length_take, List.length_drop]; have := lim.hrl_hi; omega
    have hrvl_in : BytesIn m x.bSrc ((x.srcOff + ipAfterTok : Nat) : Int) rvlSlice := by
      have hw := bytesIn_window hSrc ipAfterTok (lim.rl - (x.srcOff + ipAfterTok)) (by
        have := lim.hrl_hi; omega)
      have hoff : (x.srcOff : Int) + (ipAfterTok : Int) = ((x.srcOff + ipAfterTok : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hw_ip : Mem.weakValidPointer m x.bSrc (x.srcOff + ipAfterTok) = true :=
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega)
    have hw_rl : Mem.weakValidPointer m x.bSrc lim.rl = true :=
      weakValid_of_bytesIn hSrc (by have := lim.hrl_lo; omega) (by have := lim.hrl_hi; omega) (by omega)
    have hrvl_blk_ne : m₀.nextblock + 11 ≠ rvl_error_blk := by
      obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
    have hrvl_src_ne : m₀.nextblock + 11 ≠ x.bSrc := by bomega
    have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
      rw [hrvl_len]; have := lim.hrl_hi; have hsz := (hsrc_valid hsrcPos).1
      unfold rvlErrorVal; omega
    have hL_rvl : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (((frameNoDict x
          (some (x.srcOff + ipAfterTok)) (some iendCur)
          (some opCur) (some oendCur)
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          none none none).set
          29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
          30 (some (.Vlong (Wrd.repr 64 ll0)))) := by
      refine loc_weaken_vals hL rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
        17 | 18 | 19 | 20 | 21 =>
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)] at hv
        exact hvs_sub _ _ hv
      | 29 =>
        rw [List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by rw [frameNoDict_length]; decide)] at hv
        have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact hvs_tok
      | 30 =>
        rw [List.getElem?_set_self (by simp only [List.length_set, frameNoDict_length]; decide)] at hv
        have hv' := Option.some.inj (Option.some.inj hv); subst hv'; exact hvs_ll
      | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 31 | 32 | 33 | 34 | 35 =>
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)] at hv; cases hv
      | _ + 36 =>
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hv; cases hv
    csp_call (read_variable_length_ok S hS)
    refine ⟨⟨m₀.nextblock + 11, 0, x.bSrc, x.srcOff + ipAfterTok, lim.rl, rvlSlice⟩, ?_, ?_⟩
    · spec_open
      exact ⟨rfl, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts.rvlErr, hrvl_in, hrvl_len,
        hw_ip, hw_rl, by omega, by omega, by have := lim.hrl_hi; omega, hrvl_bound⟩
    · intro t' v' m1 hpost1 _
      apply wp_mem_wf; intro hwf1
      dsimp only [readVarLenSpecC] at hpost1
      rcases hpost1 with ⟨rfl, hmod1, hres⟩
      have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hmod1
      have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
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
      have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
        hmod1.bytesIn hwf hHist fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod1.rangePerm hwf hW fun _ _ _ => trivial
      cases hrvl_spec : readVarLenSpec rvlSlice with
      | none =>
        -- `read_variable_length` returned `rvl_error` -> `goto _output_error;`
        rw [hrvl_spec] at hres
        rcases hres with ⟨rfl, hip_ld1⟩
        have hip_ld1' : Mem.load .Mptr m1 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr ((max (x.srcOff + ipAfterTok) lim.rl : Nat) : Int))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld1
          have hm : max ((x.srcOff : Int) + (ipAfterTok : Int)) (lim.rl : Int) =
              ((max (x.srcOff + ipAfterTok) lim.rl : Nat) : Int) := by omega
          rw [← hm]; exact hip_ld1
        have hL1 := loc_of_rvl_ip hL_rvl hmod1 hip_ld1'
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a2 := ev_loc_of_getElem? hL2 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL2 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m2 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts2.rvlErr)
        have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oeq (.Evalof (.Evar 22336330 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool true) := by
          have h := sem_u64_eq ge.genvCenv (a := rvlErrorVal) (b := rvlErrorVal)
            (by unfold rvlErrorVal; omega) (by unfold rvlErrorVal; omega) m2
          simpa using ev_binop hev_a2 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact wp_goto_lbl (lbl := lblOutputError) (by simpa [callCont] using hk) hn hLbl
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
        have hrl_gt : x.srcOff + ipAfterTok < lim.rl := by omega
        have hrl_le15 : lim.rl ≤ iendCur - 15 := by
          rcases lim.hrl_eq with h | h
          · exact h
          · exfalso; omega
        have hipLL_le : ipAfterTok + consumed ≤ x.srcBytes.length := by omega
        have haddl_bound : addl < rvlErrorVal := by rw [hrvl_len] at hcle; omega
        have hip_ld1' : Mem.load .Mptr m1 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterTok + consumed)))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld1
          simpa [Int.add_assoc] using hip_ld1
        have hL1 := loc_of_rvl_ip hL_rvl hmod1 hip_ld1'
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 22336330) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
          hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl__2 == rvl_error)` -> false
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a2 := ev_loc_of_getElem? hL2 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL2 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m2 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts2.rvlErr)
        have hev_ne_err : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oeq (.Evalof (.Evar 22336330 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool false) := by
          have h := sem_u64_eq ge.genvCenv (a := addl) (b := rvlErrorVal)
            (by unfold rvlErrorVal at haddl_bound; omega) (by unfold rvlErrorVal; omega) m2
          have hne : decide (addl = rvlErrorVal) = false := by simp; omega
          rw [hne] at h
          exact ev_binop hev_a2 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ne_err) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `ll += addl__2;` (slot 38)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_a2_2 := ev_loc_of_getElem? hL2 (x := 22336330) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_assignop_loc_at' (C := id) rfl hL2 (x := 5461) (by decide) rfl rfl rfl rfl rfl
          hev_a2_2 (sem_u64_add ge.genvCenv m2) rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
          hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if ((ll > ((size_t)(-1) - 12)) != 0) goto _output_error;` -> false!
        have hll_sum_small : ll0 + addl < rvlErrorVal - 12 := by
          have hsz := (hsrc_valid hsrcPos).1
          rw [hrvl_len] at hcle
          unfold rvlErrorVal; omega
        refine wp_det det_if ?_
        have hev_ll3 := ev_loc_of_getElem? hL3 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_max12 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
              (.Eval (.Vint (Wrd.repr 32 12)) T17) T8)
            (.Vlong (Wrd.repr 64 ((rvlErrorVal - 12 : Nat) : Int))) :=
          ev_binop (ev_cast (ev_unop (.esr_val _ _) rfl) rfl) (.esr_val _ _)
            (sem_u64_sub_neg1 ge.genvCenv (k := 12) (by decide) m3)
        have hev_ovf : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .One (.Ebinop .Ogt (.Evalof (.Evar 5461 T8) T8)
              (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                (.Eval (.Vint (Wrd.repr 32 12)) T17) T8) T17)
              (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
            (.Vint (Wrd.repr 32 0)) := by
          have hgt := semGt_u64 ge.genvCenv (a := ll0 + addl) (b := rvlErrorVal - 12)
            (by unfold rvlErrorVal at hll_sum_small; omega)
            (by unfold rvlErrorVal; omega) m3
          have hf : decide (rvlErrorVal - 12 < ll0 + addl) = false := by simp; omega
          rw [hf] at hgt
          exact ev_binop (ev_binop hev_ll3 hev_max12 hgt) (.esr_val _ _) rfl
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ovf) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        have hdecLL : DecodeLen x.srcBytes ll0 ipAfterTok (ll0 + addl) (ipAfterTok + consumed) := by
          unfold DecodeLen
          simp only [hll15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
          exact ⟨addl, consumed, readVarLenSpec_of_take hrvl_spec, rfl, rfl⟩
        refine hafter_ll m3 (ll0 + addl) (ipAfterTok + consumed) _ (by omega) hipLL_le hdecLL
          (by unfold rvlErrorVal at hll_sum_small; omega)
          hHist3 hSrc3 hW3 hConsts3 hK3 hwf3 hnext3 hL3 ?_ rfl rfl
        intro i v hv
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
          17 | 18 | 19 | 20 | 21 => exact hv
        | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
        | _ + 36 => cases hv

/-! ## Step 1 handoff: 64 KB prefix reached → delegate to `LZ4_decompress_safe[_partial]_withPrefix64k` -/

private theorem semCast_i64_to_i32 {d : Nat} (hd : d < 2 ^ 31) (m : Mem) :
    semCast (.Vlong (Wrd.repr 64 d)) T15 T17 m = some (.Vint (Wrd.repr 32 d)) := by
  change some (Val.Vint (castIntInt .I32 .Signed
    (Wrd.repr 32 (Wrd.unsigned (Wrd.repr 64 (d : Int)))))) = some (Val.Vint (Wrd.repr 32 (d : Int)))
  congr 2
  dsimp only [castIntInt]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
  omega

private theorem semLt_i32_zero (ce : CompositeEnv) {r : Int}
    (hr_lo : -2 ^ 31 ≤ r) (hr_hi : r < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Olt (.Vint (Wrd.repr 32 r)) T17 (.Vint (Wrd.repr 32 0)) T17 m =
      some (Val.ofBool (decide (r < 0))) := by
  unfold semBinaryOperation semCmp
  rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
  dsimp only [binarithType]
  change some (Val.ofBool (Wrd.cmp .Clt (Wrd.repr 32 r) (Wrd.repr 32 0))) =
    some (Val.ofBool (decide (r < 0)))
  congr 2
  simp only [Wrd.cmp, Wrd.lt,
    LibMem.signed_repr32 (z := r) hr_lo (by omega),
    LibMem.signed_repr32 (z := 0) (by omega) (by omega)]

private theorem semAdd_i32_safe (ce : CompositeEnv) {a b : Int} (m : Mem) :
    semBinaryOperation ce .Oadd (.Vint (Wrd.repr 32 a)) T17 (.Vint (Wrd.repr 32 b)) T17 m =
      some (.Vint (Wrd.repr 32 (a + b))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T17 T17 = AddCase.default from rfl]
  unfold semBinarith
  rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
  dsimp only [binarithType]
  change some (Val.Vint (Wrd.add (Wrd.repr 32 a) (Wrd.repr 32 b))) =
    some (Val.Vint (Wrd.repr 32 (a + b)))
  congr 2
  rw [add_repr]

/-- Execute the 64 KB handoff branch in `safe_decode` (step 1 of `sSafeLoopBody`),
    delegating the remainder of the block to `LZ4_decompress_safe[_partial]_withPrefix64k_ok`. -/
private theorem safeHandoff64k_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ m : Mem)
    {ipRel ip0 op0 : Nat} {mid : List UInt8} {lim : SafeLimits x ip0 op0}
    {k : Cont} {n : Nat}
    (hk : callCont k = .Kstop)
    (hValid : DecompressNoDictValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hSeq : SeqMemInv x m₀ m ipRel mid)
    (hip_lt : ipRel < x.srcBytes.length)
    (h64k : 65536 ≤ x.prefixBytes.length + mid.length)
    (hrem64 : 64 ≤ outCap x - mid.length)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
      (frameNoDict x
        (some (x.srcOff + ipRel)) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none)) :
    Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
      (.State fn_LZ4_decompress_generic
        (match headSeq 1 sSafeLoopBody with | .Sifthenelse _ s _ => s | s => s)
        (.Kseq (dropSeq 2 sSafeLoopBody) k) e m) := by
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, hsrc_hi, _, hout_hi, hpre_le, _,
    hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hwf₀ := hL.wf₀
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hwf₀ (hout_valid houtPos).1 (by omega)).2
  have hsrc_len_eq : x.srcBytes.length = x.srcSize.toNat := (hsrc_valid hsrcPos).1
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let remIn := x.srcBytes.length - ipRel
  let remOut := outCap x - mid.length
  let opCur := x.dstOff + mid.length
  let pref64k := (x.prefixBytes ++ mid).drop ((x.prefixBytes ++ mid).length - 65535)
  have hhist_len : (x.prefixBytes ++ mid).length = x.prefixBytes.length + mid.length := List.length_append
  have hpref64k_len : pref64k.length = 65535 := by simp [pref64k, hhist_len]; omega
  have hpref64k_in : BytesIn m x.bDst ((opCur - 65535 : Nat) : Int) pref64k := by
    have hw := bytesIn_window hHist ((x.prefixBytes ++ mid).length - 65535) 65535 (by rw [hhist_len]; omega)
    have htake : ((x.prefixBytes ++ mid).drop ((x.prefixBytes ++ mid).length - 65535)).take 65535 = pref64k :=
      List.take_of_length_le (by simp [hhist_len]; omega)
    rw [htake] at hw
    have hoff : (lowPrefixOff x : Int) + (((x.prefixBytes ++ mid).length - 65535 : Nat) : Int) =
        ((opCur - 65535 : Nat) : Int) := by
      rw [hhist_len]; dsimp only [lowPrefixOff, opCur]; omega
    rwa [hoff] at hw
  have hremSrc_in : BytesIn m x.bSrc ((x.srcOff + ipRel : Nat) : Int) (x.srcBytes.drop ipRel) := by
    have hw := bytesIn_window hSrc ipRel remIn (by dsimp only [remIn]; omega)
    have htake : (x.srcBytes.drop ipRel).take remIn = x.srcBytes.drop ipRel :=
      List.take_of_length_le (by simp [remIn])
    rw [htake] at hw
    rwa [show (x.srcOff : Int) + (ipRel : Int) = ((x.srcOff + ipRel : Nat) : Int) by omega] at hw
  let x64 : Decompress64kArgs :=
    { bSrc := x.bSrc
      srcOff := x.srcOff + ipRel
      srcSize := (remIn : Int)
      srcBytes := x.srcBytes.drop ipRel
      bDst := x.bDst
      dstOff := opCur
      outputSize := (remOut : Int)
      prefix64k := pref64k
      partialDecode := x.partialDecode }
  have hcap_lt : outCap x < 2 ^ 31 := by rw [hcap_eq]; omega
  have hsrc_lt : x.srcBytes.length < 2 ^ 31 := by rw [hsrc_len_eq]; omega
  have h64_dst : 65535 ≤ opCur := by dsimp only [opCur]; omega
  have hremIn_hi : (remIn : Int) < 2 ^ 31 := by dsimp only [remIn]; omega
  have hremOut_hi : (remOut : Int) < 2 ^ 31 := by dsimp only [remOut]; omega
  have hValid64 : Decompress64kValid m x64 := by
    dsimp only [Decompress64kValid, x64]
    refine ⟨hConsts, hbInc, hbDec, hbRvl,
      by omega, hremIn_hi, by omega, hremOut_hi,
      h64_dst, hpref64k_len, hpref64k_in,
      fun _ => ⟨by dsimp only [remIn]; rw [List.length_drop, Int.toNat_natCast], hremSrc_in,
        by rw [List.length_drop]; omega⟩,
      fun _ => ⟨by
        have heq : ((opCur : Nat) : Int) + (((remOut : Int).toNat : Nat) : Int) =
            ((x.dstOff + outCap x : Nat) : Int) := by dsimp only [opCur, remOut]; omega
        rw [heq]; exact rangePerm_sub hW (by dsimp only [opCur]; omega) (by omega),
        by dsimp only [opCur, remOut]; omega⟩,
      weakValid_of_bytesIn hSrc (by omega) (by omega) (by omega),
      weakValid_of_rangePerm_le hW (by dsimp only [opCur]; omega) (by dsimp only [opCur]; omega) (by omega),
      fun _ _ => ?_, by omega, by dsimp only [opCur]; omega⟩
    dsimp only [opCur, remOut]
    rcases hdisj hsrcPos houtPos with hne | hle | hge
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by rw [List.length_drop]; omega))
    · exact Or.inr (Or.inr (by rw [← hcap_eq] at hge; omega))
  have hcap64 : Decompress64k.outCap x64 = remOut := by
    unfold Decompress64k.outCap; dsimp only [x64]
    have hpos : (0 : Int) < (remOut : Int) := by dsimp only [remOut]; omega
    rw [ite_eq_left hpos]; exact Int.toNat_natCast _
  have hAfterCall : ∀ (m1 : Mem) (v1 : Val),
      Decompress64kPost x64 m m1 E0 v1 →
      Mem.Wf m1 →
      Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
        (.ExprState fn_LZ4_decompress_generic
          (.Eassign (.Evar 353179 T17) (.Eval v1 T17) T17)
          (.Kdo (.Kseq
            (.Sreturn (some (.Econdition
              (.Ebinop .Olt (.Evalof (.Evar 353179 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
              (.Evalof (.Evar 353179 T17) T17)
              (.Ebinop .Oadd
                (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
                  (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15) T17)
                (.Evalof (.Evar 353179 T17) T17) T17) T17)))
            (.Kseq (dropSeq 2 sSafeLoopBody) k))) e m1) := by
    intro m1 v1 hpost1 hwf1
    rcases hpost1 with ⟨-, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod1⟩
    have hmod1' : Modif (rng x.bDst opCur (x.dstOff + outCap x)) m m1 := by
      have hf : Decompress64k.outFootprint x64 = rng x.bDst opCur (x.dstOff + outCap x) := by
        unfold Decompress64k.outFootprint
        rw [hcap64]
        dsimp only [x64]
        have hhi : (opCur : Int) + (remOut : Int) = (x.dstOff : Int) + (outCap x : Int) := by
          change ((x.dstOff + mid.length : Nat) : Int) + ((outCap x - mid.length : Nat) : Int) =
            (x.dstOff : Int) + (outCap x : Int)
          exact_mod_cast (show x.dstOff + mid.length + (outCap x - mid.length) = x.dstOff + outCap x by
            rw [Nat.add_assoc, Nat.add_sub_of_le hmid_le])
        rw [hhi]
      rwa [hf] at hmod1
    have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
      (loc_modifies hL hmod1'.unch fun _ _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
        fun _ _ h => by rcases h with h | ⟨hEq, h1, h2⟩; exact h; exact ⟨hEq, by dsimp [opCur] at h1; omega, h2⟩
    have hK1 := pk_link hK hmod1'
    have hMid1 : BytesIn m1 x.bDst x.dstOff mid := by
      have hMid0 : BytesIn m x.bDst x.dstOff mid := by
        have hw := bytesIn_window hHist x.prefixBytes.length mid.length (by rw [hhist_len]; omega)
        have hd : ((x.prefixBytes ++ mid).drop x.prefixBytes.length).take mid.length = mid := by
          rw [List.drop_left, List.take_length]
        rw [hd] at hw
        rwa [show (lowPrefixOff x : Int) + (x.prefixBytes.length : Int) = (x.dstOff : Int) by
          dsimp only [lowPrefixOff]; omega] at hw
      exact hmod1'.bytesIn hwf hMid0 fun _ _ ho2 ⟨_, h1, _⟩ => by dsimp only [opCur] at h1; omega
    refine wp_set_loc_at' (C := id) rfl hL1 (x := 353179) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
    have hlink2 := local_store_link hst2
    have hwf2 := Mem.wf_store_of_success hwf1 hst2
    have hK2 := pk_link hK1 hlink2
    have hMid2 := hlink2.bytesIn hwf1 hMid1 fun _ _ _ => hbDst_lt
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_rem2 := ev_loc_of_getElem? hL2 (x := 353179) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_lt0 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Olt (.Evalof (.Evar 353179 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (ret < 0))) :=
      ev_binop hev_rem2 (.esr_val _ _) (semLt_i32_zero ge.genvCenv hret_lo hret_hi m2)
    by_cases hneg : ret < 0
    · simp only [hneg, decide_true] at hev_lt0
      refine wp_condition_at (C := id) rfl hev_lt0 (b := true) rfl ?_
      refine wp_paren_at (C := id) rfl hev_rem2 rfl ?_
      apply wp_ret_loc' hL2 (by simpa [callCont] using hk) rfl
      intro m' hu' hu''
      exact ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun h => by omega⟩, ret_modif hL2 hK2 hu' hu''⟩
    · simp only [hneg, decide_false] at hev_lt0
      obtain ⟨hret_le, remOutBytes, hremLen, hdec64, hremIn1⟩ := hret_ok (by omega)
      rw [hcap64] at hret_le
      have hremIn2 : BytesIn m2 x.bDst opCur remOutBytes :=
        hlink2.bytesIn hwf1 hremIn1 fun _ _ _ => hbDst_lt
      have hTotIn2 : BytesIn m2 x.bDst x.dstOff (mid ++ remOutBytes) := by
        have h1 : BytesIn m2 x.bDst ((x.dstOff : Int) + (mid.length : Int)) remOutBytes := by
          have heq : (x.dstOff : Int) + (mid.length : Int) = (opCur : Int) := by dsimp only [opCur]; omega
          rw [heq]; exact hremIn2
        exact bytesIn_append hMid2 h1
      refine wp_condition_at (C := id) rfl hev_lt0 (b := false) rfl ?_
      have hev_op2 := ev_loc_of_getElem? hL2 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_dst2 := ev_loc_of_getElem? hL2 (x := 382733) (ty := T19) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_midLen : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
            (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15) T17)
          (.Vint (Wrd.repr 32 (mid.length : Int))) := by
        have hsub : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
              (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15)
            (.Vlong (Wrd.repr 64 (mid.length : Int))) := by
          refine ev_binop hev_op2 (ev_cast hev_dst2 rfl) ?_
          have h := semSub_T3 ge.genvCenv m2 x.bDst ((x.dstOff + mid.length : Nat) : Int) (x.dstOff : Int)
          rwa [show ((x.dstOff + mid.length : Nat) : Int) - (x.dstOff : Int) = (mid.length : Int) by omega] at h
        have hmid_lt31 : mid.length < 2 ^ 31 := by omega
        exact ev_cast hsub (semCast_i64_to_i32 hmid_lt31 m2)
      have hev_sum : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Oadd
            (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
              (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15) T17)
            (.Evalof (.Evar 353179 T17) T17) T17)
          (.Vint (Wrd.repr 32 ((mid.length : Int) + ret))) :=
        ev_binop hev_midLen hev_rem2 (semAdd_i32_safe ge.genvCenv m2)
      refine wp_paren_at (C := id) rfl hev_sum rfl ?_
      apply wp_ret_loc' hL2 (by simpa [callCont] using hk) rfl
      intro m' hu' hu''
      have hmod' := ret_modif hL2 hK2 hu' hu''
      have hlink' := ret_link hwf2 hu''
      have hTotIn' : BytesIn m' x.bDst x.dstOff (mid ++ remOutBytes) :=
        hlink'.bytesIn hwf2 hTotIn2 fun _ _ _ => Or.inl hbDst_lt
      have h64_hist : 65535 ≤ (x.prefixBytes ++ mid).length := by rw [hhist_len]; omega
      have hmid_lt_cap : mid.length < outCap x :=
        Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (by decide) hrem64)
      have hdecFull : DecodesSpec x (mid ++ remOutBytes) := by
        unfold DecodesSpec
        unfold Decompress64k.DecodesSpec at hdec64
        cases hpd : x.partialDecode with
        | false =>
          have hpd64 : x64.partialDecode = false := hpd
          simp only [Bool.false_eq_true, ite_false]
          rw [ite_eq_right (by rw [hpd64]; decide)] at hdec64
          dsimp only [x64, pref64k] at hdec64
          exact lz4DecodesBlock_handoff64k hsteps h64_hist hdec64
        | true =>
          have hpd64 : x64.partialDecode = true := hpd
          simp only [ite_true]
          rw [ite_eq_left hpd64, hcap64] at hdec64
          dsimp only [x64, pref64k, remOut] at hdec64
          exact lz4DecodesPartialBlock_handoff64k hsteps h64_hist hmid_lt_cap hdec64
      have htot_hi : (mid.length : Int) + ret < 2 ^ 31 := by
        have hle : ret ≤ ((outCap x - mid.length : Nat) : Int) := hret_le
        omega
      have htot_le : (mid.length : Int) + ret ≤ (outCap x : Int) := by
        have hle : ret ≤ ((outCap x - mid.length : Nat) : Int) := hret_le
        omega
      refine ⟨rfl, ⟨(mid.length : Int) + ret, by omega, htot_hi, rfl, fun _ => ?_⟩, hmod'⟩
      exact ⟨htot_le, mid ++ remOutBytes, by simp [hremLen]; omega, hdecFull, hTotIn'⟩
  dsimp only [headSeq, dropSeq, sSafeLoopBody, sSafeWhile]
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_pd := ev_loc_of_getElem? hL (x := 1554462362287295468211122841) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_iend := ev_loc_of_getElem? hL (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_oend := ev_loc_of_getElem? hL (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_remIn : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T17)
      (.Vint (Wrd.repr 32 (remIn : Int))) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
        (.Vlong (Wrd.repr 64 (remIn : Int))) := by
      refine ev_binop hev_iend hev_ip ?_
      have h := semSub_T3 ge.genvCenv m x.bSrc ((x.srcOff + x.srcBytes.length : Nat) : Int) ((x.srcOff + ipRel : Nat) : Int)
      rwa [show ((x.srcOff + x.srcBytes.length : Nat) : Int) - ((x.srcOff + ipRel : Nat) : Int) =
          (remIn : Int) by dsimp [remIn]; omega] at h
    exact ev_cast hsub (semCast_i64_to_i32 (by dsimp [remIn]; omega) m)
  have hev_remOut : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T17)
      (.Vint (Wrd.repr 32 (remOut : Int))) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
        (.Vlong (Wrd.repr 64 (remOut : Int))) := by
      refine ev_binop hev_oend hev_op ?_
      have h := semSub_T3 ge.genvCenv m x.bDst ((x.dstOff + outCap x : Nat) : Int) (opCur : Int)
      rwa [show ((x.dstOff + outCap x : Nat) : Int) - (opCur : Int) =
          (remOut : Int) by dsimp [opCur, remOut]; omega] at h
    exact ev_cast hsub (semCast_i64_to_i32 (by dsimp [remOut]; omega) m)
  cases hpd : x.partialDecode with
  | true =>
    have hev_pd1 : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Evar 1554462362287295468211122841 T17) T17) (.Vint (Wrd.repr 32 1)) := by
      simpa [partialInt, hpd] using hev_pd
    refine wp_condition_at (C := fun r => .Eassign (.Evar 353179 T17) r T17) rfl hev_pd1 (b := true) rfl ?_
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Evar 148528393878047924351784128638964210053881242626373042207656557645873565551 T46) T46)
        (.Vptr LZ4_decompress_safe_partial_withPrefix64k_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL.get_none (by decide)) symb_LZ4_decompress_safe_partial_withPrefix64k) rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_partial_withPrefix64k)
      (sp := decompressSafePartialWithPrefix64kSpec)
      (C := fun r => .Eassign (.Evar 353179 T17) (.Eparen r T17 T17) T17) rfl rfl hev_fn
      (evl_cons (ev_cast hev_ip rfl) rfl (evl_cons (ev_cast hev_op rfl) rfl
        (evl_cons hev_remIn rfl (evl_cons hev_remOut rfl (evl_cons hev_remOut rfl evl_nil)))))
      (findFunct_ptr fptr_LZ4_decompress_safe_partial_withPrefix64k) rfl
      (LZ4_decompress_safe_partial_withPrefix64k_ok S hS hC) ?_
    let y64 : DecompressPartial64kArgs :=
      { bSrc := x.bSrc, srcOff := x.srcOff + ipRel, srcSize := (remIn : Int), srcBytes := x.srcBytes.drop ipRel,
        bDst := x.bDst, dstOff := opCur, targetOutputSize := (remOut : Int), dstCapacity := (remOut : Int),
        prefix64k := pref64k }
    have hy64_eq : y64.toGeneric = x64 := by
      simp [y64, x64, DecompressPartial64kArgs.toGeneric, hpd]
    refine ⟨y64, ?_, ?_⟩
    · dsimp only [decompressSafePartialWithPrefix64kSpec]
      refine ⟨rfl, by dsimp [y64, remOut]; omega, by dsimp [y64, remOut]; omega,
        by dsimp [y64, remOut]; omega, by dsimp [y64, remOut]; omega, ?_⟩
      rw [hy64_eq]; exact hValid64
    · intro t1 v1 m1 hpost1 _
      apply wp_mem_wf; intro hwf1
      dsimp only [decompressSafePartialWithPrefix64kSpec] at hpost1
      rw [hy64_eq] at hpost1
      rcases hpost1 with ⟨rfl, h1, h2⟩
      rcases h1 with ⟨ret, hlo, hhi, rfl, hok⟩
      refine wp_paren_at (C := fun r => .Eassign (.Evar 353179 T17) r T17) rfl (.esr_val _ _) rfl ?_
      exact hAfterCall m1 _ ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, h2⟩ hwf1
  | false =>
    have hev_pd0 : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Evar 1554462362287295468211122841 T17) T17) (.Vint (Wrd.repr 32 0)) := by
      simpa [partialInt, hpd] using hev_pd
    refine wp_condition_at (C := fun r => .Eassign (.Evar 353179 T17) r T17) rfl hev_pd0 (b := false) rfl ?_
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Evar 527678856620809442119167897567830464804217895191657173241711 T47) T47)
        (.Vptr LZ4_decompress_safe_withPrefix64k_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL.get_none (by decide)) symb_LZ4_decompress_safe_withPrefix64k) rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_withPrefix64k)
      (sp := decompressSafeWithPrefix64kSpec)
      (C := fun r => .Eassign (.Evar 353179 T17) (.Eparen r T17 T17) T17) rfl rfl hev_fn
      (evl_cons (ev_cast hev_ip rfl) rfl (evl_cons (ev_cast hev_op rfl) rfl
        (evl_cons hev_remIn rfl (evl_cons hev_remOut rfl evl_nil))))
      (findFunct_ptr fptr_LZ4_decompress_safe_withPrefix64k) rfl
      (LZ4_decompress_safe_withPrefix64k_ok S hS hC) ?_
    refine ⟨x64, ?_, ?_⟩
    · dsimp only [decompressSafeWithPrefix64kSpec]
      exact ⟨by simp [x64, hpd], rfl, hValid64⟩
    · intro t1 v1 m1 hpost1 _
      apply wp_mem_wf; intro hwf1
      dsimp only [decompressSafeWithPrefix64kSpec] at hpost1
      rcases hpost1 with ⟨rfl, h1, h2⟩
      rcases h1 with ⟨ret, hlo, hhi, rfl, hok⟩
      refine wp_paren_at (C := fun r => .Eassign (.Evar 353179 T17) r T17) rfl (.esr_val _ _) rfl ?_
      exact hAfterCall m1 _ ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, h2⟩ hwf1

/-! ## Full `safe_decode` loop body (`sSafeLoopBody`) and `while (1)` (`sSafeWhile`) -/

/-- Steps 2..9 of `sSafeLoopBody` (after the 64 KB handoff check is false). -/
private theorem safeLoopBody_afterStep1 (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ m : Mem)
    {ipRel ip0 op0 : Nat} {mid : List UInt8} {lim : SafeLimits x ip0 op0}
    {k : Cont} {N n : Nat}
    (hn : n ≤ N) (hk : callCont k = .Kstop)
    (hValid : DecompressNoDictValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hC_k : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀))
    (hSeq : SeqMemInv x m₀ m ipRel mid)
    (hip_lt : ipRel < x.srcBytes.length) (hip0_le : ip0 ≤ x.srcOff + ipRel)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
      (frameNoDict x
        (some (x.srcOff + ipRel)) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none)) :
    Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
      (.State fn_LZ4_decompress_generic (dropSeq 2 sSafeLoopBody) k e m) := by
  have hValid0 := hValid
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, hpre_le, hpre0, hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hL.wf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  -- Step 2: `seqIp = ip;` (slot 24, `1504813980`)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_ip0 := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL (x := 1504813980) (by decide) rfl rfl rfl rfl
    hev_ip0 rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 3: `seqOp = op;` (slot 25, `1506386844`)
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 1506386844) (by decide) rfl rfl rfl rfl
    hev_op1 rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 : Lz4Consts m2 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
  have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
    hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
  have hW2 : Mem.rangePerm m2 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 4: `token = *ip++;` (slot 37, `1463371293`)
  refine wp_det det_seq ?_
  refine step_read_token rfl hL2 hwf2 hbSrc_lt hSrc2 hip_lt hsrcBound rfl
    (tokVar := 1463371293) (by decide) rfl rfl fun m3 m4 hst3 hst4 hL4 => ?_
  have hlink3 := local_store_link hst3
  have hlink4 := local_store_link hst4
  have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
  have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
  have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
  have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
  have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts3 : Lz4Consts m3 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hConsts4 : Lz4Consts m4 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
    hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hHist4 : BytesIn m4 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
    hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW3 : Mem.rangePerm m3 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  have hW4 : Mem.rangePerm m4 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_skip_seq ?_
  -- Step 5: `ll = token >> 4;` (slot 38, `5461`)
  let tok := x.srcBytes[ipRel]'hip_lt
  let ll0 := tok.toNat / 16
  have hll0_lt32 : ll0 < 2 ^ 32 := by have := tok.toNat_lt; dsimp [ll0]; omega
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
  have hnext5 : m₀.nextblock + 36 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
  have hConsts5 : Lz4Consts m5 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
  have hSrc5 : BytesIn m5 x.bSrc x.srcOff x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
  have hHist5 : BytesIn m5 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
    hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
  have hW5 : Mem.rangePerm m5 x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true :=
    hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
  have hSeq5 : SeqMemInv x m₀ m5 ipRel mid :=
    ⟨by omega, hmid_le, hsteps, hHist5, hSrc5, hW5, hConsts5, hK5, hwf5, hnext5⟩
  -- Collapse `hL5_raw` to clean `frameNoDict + tok + ll0`
  have hL5 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
      (((frameNoDict x
        (some (x.srcOff + (ipRel + 1))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none).set
        29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
        30 (some (.Vlong (Wrd.repr 64 ll0)))) := by
    refine loc_weaken_vals hL5_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
      17 | 18 | 19 | 20 | 21 | 29 | 30 => exact hv
    | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 31 | 32 | 33 | 34 | 35 => cases hv
    | _ + 36 => cases hv
  have hsub5 : ∀ (i : Nat) (v : Val),
      (frameNoDict x
        (some (x.srcOff + (ipRel + 1))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none)[i]? = some (some v) →
      (((frameNoDict x
        (some (x.srcOff + (ipRel + 1))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + mid.length)) (some (x.dstOff + outCap x))
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        none none none).set
        29 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
        30 (some (.Vlong (Wrd.repr 64 ll0))))[i]? = some (some v) := by
    intro i v hv
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
      17 | 18 | 19 | 20 | 21 => exact hv
    | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
    | _ + 36 => cases hv
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 6: `if ((ll != 15) && (((ip < shortiend) & (op <= shortoend)) != 0))`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ll5 := ev_loc_of_getElem? hL5 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_ll_ne15 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .One (.Evalof (.Evar 5461 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
      (Val.ofBool (decide (ll0 ≠ 15))) :=
    ev_binop hev_ll5 hev_15 (sem_u64_ne_u32 ge.genvCenv (by omega) (by decide) m5)
  by_cases hll15 : ll0 = 15
  · -- `ll == 15` -> `Eseqand` short-circuits false -> `safeElseBranch_triple`!
    rw [show decide (ll0 ≠ 15) = false by simp [hll15]] at hev_ll_ne15
    refine wp_seqand_at (C := id) rfl hev_ll_ne15 (b := false) rfl ?_
    refine wp_det (det_val_if (b := false) rfl) ?_
    exact safeElseBranch_triple S hS hC x e m₀ hValid0 hsrcPos houtPos tok
      hip0_le hip_lt rfl hk hLbl hC_k hSeq5 hL5 hsub5 rfl rfl n hn
  · -- `ll < 15`: evaluate `((ip < shortiend) & (op <= shortoend)) != 0`
    have hll_lt15 : ll0 < 15 := by have := tok.toNat_lt; dsimp [ll0] at hll15 ⊢; omega
    rw [show decide (ll0 ≠ 15) = true by simp [hll15]] at hev_ll_ne15
    refine wp_seqand_at (C := id) rfl hev_ll_ne15 (b := true) rfl ?_
    have hev_ip5 := ev_loc_of_getElem? hL5 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_si5 := ev_loc_of_getElem? hL5 (x := 21775710170219612) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op5 := ev_loc_of_getElem? hL5 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_so5 := ev_loc_of_getElem? hL5 (x := 21775716612670556) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hw_ip5 : Mem.weakValidPointer m5 x.bSrc (x.srcOff + (ipRel + 1)) = true :=
      weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega)
    have hw_si5 : Mem.weakValidPointer m5 x.bSrc lim.si = true :=
      weakValid_of_bytesIn hSrc5 (by have := lim.hsi_lo; omega) (by have := lim.hsi_hi; omega) (by omega)
    have hw_op5 : Mem.weakValidPointer m5 x.bDst (x.dstOff + mid.length) = true :=
      weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega)
    have hw_so5 : Mem.weakValidPointer m5 x.bDst lim.so = true :=
      weakValid_of_rangePerm_le hW5 (by have := lim.hso_lo; omega) (by have := lim.hso_hi; omega) (by omega)
    have hsi_u : UR 64 lim.si := ⟨by omega, by have := lim.hsi_hi; omega⟩
    have hso_u : UR 64 lim.so := ⟨by omega, by have := lim.hso_hi; omega⟩
    have hev_lt : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 21775710170219612 T3) T3) T17)
        (Val.ofBool (decide (((x.srcOff + (ipRel + 1) : Nat) : Int) < (lim.si : Int)))) :=
      ev_binop hev_ip5 hev_si5 (semLt_T3 ge.genvCenv ⟨by omega, by omega⟩ hsi_u hw_ip5 hw_si5)
    have hev_le : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Ole (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 21775716612670556 T3) T3) T17)
        (Val.ofBool (decide (((x.dstOff + mid.length : Nat) : Int) ≤ (lim.so : Int)))) :=
      ev_binop hev_op5 hev_so5 (semLe_T3 ge.genvCenv ⟨by omega, by omega⟩ hso_u hw_op5 hw_so5)
    let bCond := decide (((x.srcOff + (ipRel + 1) : Nat) : Int) < (lim.si : Int)) &&
                 decide (((x.dstOff + mid.length : Nat) : Int) ≤ (lim.so : Int))
    have hev_both : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .One
          (.Ebinop .Oand
            (.Ebinop .Olt (.Evalof (.Evar 5714 T3) T3) (.Evalof (.Evar 21775710170219612 T3) T3) T17)
            (.Ebinop .Ole (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 21775716612670556 T3) T3) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool bCond) :=
      ev_binop (ev_binop hev_lt hev_le (sem_and_ofBool ge.genvCenv _ _ m5))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m5)
    cases hbc : bCond with
    | true =>
      rw [hbc] at hev_both
      have hshort : x.srcOff + (ipRel + 1) < lim.si ∧ x.dstOff + mid.length ≤ lim.so := by
        have h12 := Bool.and_eq_true_iff.mp hbc
        exact ⟨by have := of_decide_eq_true h12.1; omega,
               by have := of_decide_eq_true h12.2; omega⟩
      refine wp_paren_at (C := id) rfl hev_both rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      exact safeShortcutBranch_triple S hS hC x e m₀ hValid0 hsrcPos houtPos tok
        hip0_le hip_lt hll_lt15 hshort.1 hshort.2 rfl hk hLbl hC_k hSeq5 hL5 hsub5 rfl rfl n hn
    | false =>
      rw [hbc] at hev_both
      refine wp_paren_at (C := id) rfl hev_both rfl ?_
      refine wp_det (det_val_if (b := false) rfl) ?_
      exact safeElseBranch_triple S hS hC x e m₀ hValid0 hsrcPos houtPos tok
        hip0_le hip_lt rfl hk hLbl hC_k hSeq5 hL5 hsub5 rfl rfl n hn

/-- `TripleG` for the entire `safe_decode` loop body `sSafeLoopBody` (including 64 KB handoff). -/
theorem safeLoopBody_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) :
    TripleG (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀)
      (SafeLoopInv x e m₀) sSafeLoopBody
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀) := by
  intro k N hk hLbl hC_k t m hInv
  rcases hInv with ⟨rfl, hsrcPos, houtPos, ipRel, mid, ip0, op0, lim, hSeq, hip_lt, hip0_le, hL⟩
  have hValid0 := hValid
  have hSeq0 := hSeq
  obtain ⟨_, _, _, _, _, _, _, _, hpre_le, _, _, hout_valid, _⟩ := hValid
  obtain ⟨_, hmid_le, _, _, _, _, _, _, _, _⟩ := hSeq
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  intro n hn
  -- Step 0: `(void)0` (`assert`)
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 1: `if ((dict != 1) && (incompleteInput == 0) && ((size_t)(op - lowPrefix) >= 65536) && ((oend - op) >= 64))`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_dict := ev_loc_of_getElem? hL (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dict_ne1 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
      (.Vint (Wrd.repr 32 1)) :=
    ev_binop hev_dict (.esr_val _ _) rfl
  refine wp_seqand_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17)
    rfl hev_dict_ne1 (b := true) rfl ?_
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_inc_eq0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oeq (.Evalof (.Evar 1808068370485178052319954386 T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (.Vint (Wrd.repr 32 1)) :=
    ev_binop hev_inc (.esr_val _ _) rfl
  refine wp_paren_at (C := fun r => .Eseqand (.Eseqand r _ T17) _ T17) rfl hev_inc_eq0 rfl ?_
  refine wp_seqand_at (C := fun r => .Eseqand r _ T17) rfl (.esr_val _ _) (b := true) rfl ?_
  have hev_op := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low := ev_loc_of_getElem? hL (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_histLen : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
      (.Vlong (Wrd.repr 64 (x.prefixBytes.length + mid.length : Nat))) := by
    have hsub : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15)
        (.Vlong (Wrd.repr 64 (x.prefixBytes.length + mid.length : Nat))) := by
      refine ev_binop hev_op hev_low ?_
      have h := semSub_T3 ge.genvCenv m x.bDst ((x.dstOff + mid.length : Nat) : Int) (lowPrefixOff x)
      rwa [show ((x.dstOff + mid.length : Nat) : Int) - (lowPrefixOff x : Int) =
          ((x.prefixBytes.length + mid.length : Nat) : Int) by dsimp [lowPrefixOff]; omega] at h
    exact ev_cast hsub rfl
  have hev_65536 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
        (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
      (.Vint (Wrd.repr 32 65536)) :=
    ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl
  have hev_ge64k : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One (.Ebinop .Oge
        (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3) (.Evalof (.Evar 27383283869156885 T3) T3) T15) T8)
        (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (65536 ≤ x.prefixBytes.length + mid.length))) :=
    ev_binop (ev_binop hev_histLen hev_65536
      (sem_u64_ge_i32 ge.genvCenv (a := x.prefixBytes.length + mid.length) (k := 65536) (by omega) (by omega) m))
      (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m)
  by_cases h64k : 65536 ≤ x.prefixBytes.length + mid.length
  · simp only [h64k, decide_true] at hev_ge64k
    refine wp_paren_at (C := fun r => .Eseqand r _ T17) rfl hev_ge64k rfl ?_
    refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := true) rfl ?_
    have hev_oend := ev_loc_of_getElem? hL (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_remO : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
        (.Vlong (Wrd.repr 64 ((outCap x - mid.length : Nat) : Int))) := by
      refine ev_binop hev_oend hev_op ?_
      have h := semSub_T3 ge.genvCenv m x.bDst ((x.dstOff + outCap x : Nat) : Int) ((x.dstOff + mid.length : Nat) : Int)
      rwa [show ((x.dstOff + outCap x : Nat) : Int) - ((x.dstOff + mid.length : Nat) : Int) =
          ((outCap x - mid.length : Nat) : Int) by omega] at h
    have hev_ge64 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oge (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
          (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
        (Val.ofBool (decide (64 ≤ ((outCap x - mid.length : Nat) : Int)))) :=
      ev_binop hev_remO (.esr_val _ _)
        (sem_i64_ge_i32 ge.genvCenv (d := ((outCap x - mid.length : Nat) : Int)) (k := 64)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ m)
    by_cases hrem64 : 64 ≤ outCap x - mid.length
    · have hrem64' : (64 : Int) ≤ ((outCap x - mid.length : Nat) : Int) := by omega
      simp only [hrem64', decide_true] at hev_ge64
      refine wp_paren_at (C := id) rfl hev_ge64 rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      exact safeHandoff64k_ok S hS hC x e m₀ m hk hValid0 hsrcPos houtPos hSeq0 hip_lt h64k hrem64 hL
    · have hrem64' : ¬ ((64 : Int) ≤ ((outCap x - mid.length : Nat) : Int)) := by omega
      simp only [hrem64', decide_false] at hev_ge64
      refine wp_paren_at (C := id) rfl hev_ge64 rfl ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      exact safeLoopBody_afterStep1 S hS hC x e m₀ m hn hk hValid0 hsrcPos houtPos hLbl hC_k hSeq0 hip_lt hip0_le hL
  · simp only [h64k, decide_false] at hev_ge64k
    refine wp_paren_at (C := fun r => .Eseqand r _ T17) rfl hev_ge64k rfl ?_
    refine wp_seqand_at (C := id) rfl (.esr_val _ _) (b := false) rfl ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    exact safeLoopBody_afterStep1 S hS hC x e m₀ m hn hk hValid0 hsrcPos houtPos hLbl hC_k hSeq0 hip_lt hip0_le hL

/-- `TripleG` for the `safe_decode` `while (1)` loop (`sSafeWhile`). -/
theorem safeWhile_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) :
    TripleG (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀)
      (SafeLoopInv x e m₀) sSafeWhile
      (SafeBreakInv x e m₀) (fun _ _ => False) (fun _ _ => False) := by
  refine tripleG_while
    (Qv := fun v t m => v = .Vint (Wrd.repr 32 1) ∧ SafeLoopInv x e m₀ t m)
    (Pb := SafeLoopInv x e m₀) ?_ ?_ (safeLoopBody_triple S hS hC x e m₀ hValid)
  · intro k n hk t m hI
    exact hk (.Vint (Wrd.repr 32 1)) t m ⟨rfl, hI⟩
  · rintro v t m ⟨rfl, hI⟩
    exact ⟨true, rfl, fun _ => hI, fun h => absurd h (by decide)⟩

/-! ## `LabelOK` for `safe_match_copy_body:` -/

/-- Label proof for `safe_match_copy_body:` (resuming inside `sSafeWhile` at step 9). -/
theorem label_safeMatchCopyBody_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) (N : Nat)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N) :
    ∀ t m, SafeMatchBodyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic sSafeMatchStart
          (.Kwhile2 (.Eval (.Vint (Wrd.repr 32 1)) T17) sSafeLoopBody
            (.Kseq (bodyTail 28) .Kstop)) e m) := by
  intro t m hInv
  have hAfter : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (.Kseq (bodyTail 28) .Kstop) N
      (SafeBreakInv x e m₀) (fun _ _ => False) (fun _ _ => False) :=
    ⟨fun t m h => wpA_det det_skip_seq (safe_after_while_ok S hS x e m₀ hValid N t m h),
      fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have hWhileC : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e
      (.Kwhile2 (.Eval (.Vint (Wrd.repr 32 1)) T17) sSafeLoopBody (.Kseq (bodyTail 28) .Kstop)) N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀) :=
    conts_while2G (safeWhile_triple S hS hC x e m₀ hValid) rfl hLbl hAfter
  exact safeMatchBody_k S hS hC x e m₀ hValid _ N rfl hLbl hWhileC t m hInv

/-! ## Label proof for `safe_decode:` (clamped limits initialization + `sSafeWhile`) -/

set_option maxHeartbeats 600000 in
/-- Label proof for `safe_decode:` (steps 23..27 + return epilogue): initializes the 4 clamped
    limits (`shortiend`, `shortoend`, `iendRvlLit`, `iendRvlMatch`) establishing `SafeLimits`,
    then delegates to `safeWhile_triple` and `safe_after_while_ok`. -/
theorem label_safeDecode_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) (N : Nat)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N) :
    ∀ t m, SafeEntryInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 23))
          (.Kseq (bodyTail 24) .Kstop) e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, ipRel, mid, hSeq, hip_lt, hL⟩ n hn
  have hValid0 := hValid
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, hpre_le, hpre0, hsrc_valid, hout_valid, _, _, _, hdisj, _, _⟩ := hValid
  obtain ⟨_, hmid_le, hsteps, hHist, hSrc, hW, hConsts, hK, hwf, hnext⟩ := hSeq
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_rangePerm hL.wf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let ip0 := x.srcOff + ipRel
  let op0 := x.dstOff + mid.length
  let iendOff := x.srcOff + x.srcBytes.length
  let oendOff := x.dstOff + outCap x
  let remIn := x.srcBytes.length - ipRel
  let remOut := outCap x - mid.length
  have hremIn_eq : (iendOff : Int) - (ip0 : Int) = (remIn : Int) := by omega
  have hremOut_eq : (oendOff : Int) - (op0 : Int) = (remOut : Int) := by omega
  have hremIn_s64 : -2 ^ 63 ≤ (remIn : Int) ∧ (remIn : Int) < 2 ^ 63 := ⟨by omega, by omega⟩
  have hremOut_s64 : -2 ^ 63 ≤ (remOut : Int) ∧ (remOut : Int) < 2 ^ 63 := ⟨by omega, by omega⟩
  -- Compute the 4 clamped offsets
  let siVal := if 16 ≤ remIn ∧ 32 ≤ remOut then iendOff - 16 else ip0
  let soVal := if 32 ≤ remOut then oendOff - 32 else op0
  let rlVal := if 15 ≤ remIn then iendOff - 15 else ip0
  let rmVal := if 6 ≤ remIn then iendOff - 6 else ip0
  -- Step 23: `shortiend = ((iend - ip >= 14 + 2 && oend - op >= 14 + 18) ? (iend - 14) - 2 : ip);`
  refine wp_det det_do ?_
  have hev_iend0 := ev_loc_of_getElem? hL (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ip0 := ev_loc_of_getElem? hL (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_oend0 := ev_loc_of_getElem? hL (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_op0 := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_16 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17)
      (.Vint (Wrd.repr 32 16)) :=
    ev_binop (.esr_val _ _) (.esr_val _ _) rfl
  have hev_32_0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 18)) T17) T17)
      (.Vint (Wrd.repr 32 32)) :=
    ev_binop (.esr_val _ _) (.esr_val _ _) rfl
  have hev_ge16 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oge (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 2)) T17) T17) T17)
      (Val.ofBool (decide ((16 : Int) ≤ (remIn : Int)))) := by
    have hsub := semSub_T3 ge.genvCenv m x.bSrc iendOff ip0
    rw [hremIn_eq] at hsub
    exact ev_binop (ev_binop hev_iend0 hev_ip0 hsub) hev_16
      (sem_i64_ge_i32 ge.genvCenv hremIn_s64 ⟨by omega, by omega⟩ m)
  have hev_ge32_0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oge (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 18)) T17) T17) T17)
      (Val.ofBool (decide ((32 : Int) ≤ (remOut : Int)))) := by
    have hsub := semSub_T3 ge.genvCenv m x.bDst oendOff op0
    rw [hremOut_eq] at hsub
    exact ev_binop (ev_binop hev_oend0 hev_op0 hsub) hev_32_0
      (sem_i64_ge_i32 ge.genvCenv hremOut_s64 ⟨by omega, by omega⟩ m)
  -- Continuation after step 23 stores `siVal` into `shortiend` (slot 17)
  have hafter23 : ∀ m1,
      Mem.store .Mptr m (m₀.nextblock + 17) 0 (.Vptr x.bSrc (Ptrofs.repr siVal)) = some m1 →
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
        (frameNoDict x (some ip0) (some iendOff) (some op0) (some oendOff)
          (some siVal) none none none none none none) →
      Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_generic .Sskip (.Kseq (bodyTail 24) .Kstop) e m1) := by
    intro m1 hst1 hL1
    have hlink1 := local_store_link hst1
    have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
    have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
    have hConsts1 : Lz4Consts m1 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
    have hHist1 : BytesIn m1 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
      hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendOff .Cur .Writable = true :=
      hlink1.rangePerm hwf hW fun _ _ _ => trivial
    refine wp_det det_skip_seq ?_
    -- Step 24: `shortoend = ((oend - op >= 14 + 18) ? (oend - 14) - 18 : op);` (slot 18)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_oend1 := ev_loc_of_getElem? hL1 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_op1 := ev_loc_of_getElem? hL1 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_32_1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 18)) T17) T17)
        (.Vint (Wrd.repr 32 32)) :=
      ev_binop (.esr_val _ _) (.esr_val _ _) rfl
    have hev_ge32_1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oge (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15)
          (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 14)) T17) (.Eval (.Vint (Wrd.repr 32 18)) T17) T17) T17)
        (Val.ofBool (decide ((32 : Int) ≤ (remOut : Int)))) := by
      have hsub := semSub_T3 ge.genvCenv m1 x.bDst oendOff op0
      rw [hremOut_eq] at hsub
      exact ev_binop (ev_binop hev_oend1 hev_op1 hsub) hev_32_1
        (sem_i64_ge_i32 ge.genvCenv hremOut_s64 ⟨by omega, by omega⟩ m1)
    have hafter24 : ∀ m2,
        Mem.store .Mptr m1 (m₀.nextblock + 18) 0 (.Vptr x.bDst (Ptrofs.repr soVal)) = some m2 →
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
          (frameNoDict x (some ip0) (some iendOff) (some op0) (some oendOff)
            (some siVal) (some soVal) none none none none none) →
        Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
          (.State fn_LZ4_decompress_generic .Sskip (.Kseq (bodyTail 25) .Kstop) e m2) := by
      intro m2 hst2 hL2
      have hlink2 := local_store_link hst2
      have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
      have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
      have hConsts2 : Lz4Consts m2 :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
      have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
      have hHist2 : BytesIn m2 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
        hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
      have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendOff .Cur .Writable = true :=
        hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      refine wp_det det_skip_seq ?_
      -- Step 25: `iendRvlLit = (((size_t)(iend - ip) >= 15) ? iend - 15 : ip);` (slot 19)
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_iend2 := ev_loc_of_getElem? hL2 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_ip2 := ev_loc_of_getElem? hL2 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_15_2 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
          (.Vint (Wrd.repr 32 15)) :=
        ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
          (.esr_val _ _) rfl
      have hev_ge15 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Ebinop .Oge (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
            (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
              (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
              (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
          (Val.ofBool (decide (15 ≤ remIn))) := by
        have hsub := semSub_T3 ge.genvCenv m2 x.bSrc iendOff ip0
        rw [hremIn_eq] at hsub
        exact ev_binop (ev_cast (ev_binop hev_iend2 hev_ip2 hsub) rfl) hev_15_2
          (sem_u64_ge_u32 ge.genvCenv (by omega) (by decide) m2)
      have hafter25 : ∀ m3,
          Mem.store .Mptr m2 (m₀.nextblock + 19) 0 (.Vptr x.bSrc (Ptrofs.repr rlVal)) = some m3 →
          Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3
            (frameNoDict x (some ip0) (some iendOff) (some op0) (some oendOff)
              (some siVal) (some soVal) (some rlVal) none none none none) →
          Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
            (.State fn_LZ4_decompress_generic .Sskip (.Kseq (bodyTail 26) .Kstop) e m3) := by
        intro m3 hst3 hL3
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 : BytesIn m3 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
          hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendOff .Cur .Writable = true :=
          hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_skip_seq ?_
        -- Step 26: `iendRvlMatch = ((iend - ip >= 1 + 5) ? iend - (1 + 5) : ip);` (slot 20)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_iend3 := ev_loc_of_getElem? hL3 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_ip3 := ev_loc_of_getElem? hL3 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_6_3 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17)
            (.Vint (Wrd.repr 32 6)) :=
          ev_binop (.esr_val _ _) (.esr_val _ _) rfl
        have hev_ge6 : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Oge (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15)
              (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T17)
            (Val.ofBool (decide ((6 : Int) ≤ (remIn : Int)))) := by
          have hsub := semSub_T3 ge.genvCenv m3 x.bSrc iendOff ip0
          rw [hremIn_eq] at hsub
          exact ev_binop (ev_binop hev_iend3 hev_ip3 hsub) hev_6_3
            (sem_i64_ge_i32 ge.genvCenv hremIn_s64 ⟨by omega, by omega⟩ m3)
        have hafter26 : ∀ m4,
            Mem.store .Mptr m3 (m₀.nextblock + 20) 0 (.Vptr x.bSrc (Ptrofs.repr rmVal)) = some m4 →
            Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4
              (frameNoDict x (some ip0) (some iendOff) (some op0) (some oendOff)
                (some siVal) (some soVal) (some rlVal) (some rmVal) none none none) →
            Wp (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) n E0
              (.State fn_LZ4_decompress_generic .Sskip (.Kseq (bodyTail 27) .Kstop) e m4) := by
          intro m4 hst4 hL4
          have hlink4 := local_store_link hst4
          have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
          have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
          have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
          have hConsts4 : Lz4Consts m4 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
          have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
          have hHist4 : BytesIn m4 x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid) :=
            hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
          have hW4 : Mem.rangePerm m4 x.bDst x.dstOff oendOff .Cur .Writable = true :=
            hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
          refine wp_det det_skip_seq (wp_det det_seq ?_)
          let lim : SafeLimits x ip0 op0 :=
            { si := siVal
              so := soVal
              rl := rlVal
              rm := rmVal
              hsi_lo := by dsimp [siVal]; split <;> omega
              hsi_hi := by dsimp [siVal]; split <;> omega
              hsi_safe := fun ip hip_ge hip => by
                dsimp [siVal, soVal] at hip ⊢
                split at hip
                · rename_i hc; simp only [hc.2, ite_true]; exact ⟨by omega, by omega⟩
                · omega
              hso_lo := by dsimp [soVal]; split <;> omega
              hso_hi := by dsimp [soVal]; split <;> omega
              hrl_lo := by dsimp [rlVal]; split <;> omega
              hrl_hi := by dsimp [rlVal]; split <;> omega
              hrl_eq := by dsimp [rlVal]; split; exact Or.inl (by omega); exact Or.inr rfl
              hrm_lo := by dsimp [rmVal]; split <;> omega
              hrm_hi := by dsimp [rmVal]; split <;> omega
              hrm_eq := by dsimp [rmVal]; split; exact Or.inl (by omega); exact Or.inr rfl }
          have hAfter : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
              fn_LZ4_decompress_generic e (.Kseq (bodyTail 28) .Kstop) N
              (SafeBreakInv x e m₀) (fun _ _ => False) (fun _ _ => False) :=
            ⟨fun t m h => wpA_det det_skip_seq (safe_after_while_ok S hS x e m₀ hValid0 N t m h),
              fun _ _ h => h.elim, fun _ _ h => h.elim⟩
          exact safeWhile_triple S hS hC x e m₀ hValid0 (.Kseq (bodyTail 28) .Kstop) N rfl hLbl hAfter
            E0 m4 ⟨rfl, hsrcPos, houtPos, ipRel, mid, ip0, op0, lim,
              ⟨by omega, hmid_le, hsteps, hHist4, hSrc4, hW4, hConsts4, hK4, hwf4, hnext4⟩,
              hip_lt, Nat.le_refl _, hL4⟩ n hn
        by_cases h6 : 6 ≤ remIn
        · rw [show decide ((6 : Int) ≤ (remIn : Int)) = true by simp; omega] at hev_ge6
          refine wp_condition_at (C := fun r => .Eassign (.Evar 5991105582827239207826 T3) r T3)
            rfl hev_ge6 (b := true) rfl ?_
          have hev_rm : Cstrategy.EvalSimpleRvalue ge e m3
              (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
                (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
              (.Vptr x.bSrc (Ptrofs.repr rmVal)) := by
            refine ev_binop hev_iend3 hev_6_3 ?_
            have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := iendOff) (d := 6) ⟨by omega, by omega⟩ m3
            have heq : (iendOff : Int) - 6 = (rmVal : Int) := by dsimp [rmVal]; simp [h6]; omega
            rwa [heq] at h
          refine wp_paren_at (C := fun r => .Eassign (.Evar 5991105582827239207826 T3) r T3)
            rfl hev_rm rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL3 (x := 5991105582827239207826) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => wp_det det_val_do (hafter26 m4 hst4 hL4)
        · rw [show decide ((6 : Int) ≤ (remIn : Int)) = false by simp; omega] at hev_ge6
          refine wp_condition_at (C := fun r => .Eassign (.Evar 5991105582827239207826 T3) r T3)
            rfl hev_ge6 (b := false) rfl ?_
          have hrm_eq : x.srcOff + ipRel = rmVal := by dsimp [rmVal, ip0]; simp [h6]
          have hev_rm_f : Cstrategy.EvalSimpleRvalue ge e m3
              (.Evalof (.Evar 5714 T3) T3) (.Vptr x.bSrc (Ptrofs.repr rmVal)) := by
            rw [← hrm_eq]; exact hev_ip3
          refine wp_paren_at (C := fun r => .Eassign (.Evar 5991105582827239207826 T3) r T3)
            rfl hev_rm_f rfl ?_
          refine wp_set_loc_at' (C := id) rfl hL3 (x := 5991105582827239207826) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => wp_det det_val_do (hafter26 m4 hst4 hL4)
      by_cases h15 : 15 ≤ remIn
      · rw [show decide (15 ≤ remIn) = true by simp [h15]] at hev_ge15
        refine wp_condition_at (C := fun r => .Eassign (.Evar 1680613796436341650 T3) r T3)
          rfl hev_ge15 (b := true) rfl ?_
        have hev_rl : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
              (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
                (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
                (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T3)
            (.Vptr x.bSrc (Ptrofs.repr rlVal)) := by
          refine ev_binop hev_iend2 hev_15_2 ?_
          have h := semSub_T3_uint ge.genvCenv (b := x.bSrc) (s := iendOff) (u := 15) (by omega) m2
          have heq : (iendOff : Int) - ((15 : Nat) : Int) = (rlVal : Int) := by dsimp [rlVal]; simp [h15]; omega
          rwa [heq] at h
        refine wp_paren_at (C := fun r => .Eassign (.Evar 1680613796436341650 T3) r T3)
          rfl hev_rl rfl ?_
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 1680613796436341650) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m3 hL3 hst3 => wp_det det_val_do (hafter25 m3 hst3 hL3)
      · rw [show decide (15 ≤ remIn) = false by simp [h15]] at hev_ge15
        refine wp_condition_at (C := fun r => .Eassign (.Evar 1680613796436341650 T3) r T3)
          rfl hev_ge15 (b := false) rfl ?_
        have hrl_eq : x.srcOff + ipRel = rlVal := by dsimp [rlVal, ip0]; simp [h15]
        have hev_rl_f : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 5714 T3) T3) (.Vptr x.bSrc (Ptrofs.repr rlVal)) := by
          rw [← hrl_eq]; exact hev_ip2
        refine wp_paren_at (C := fun r => .Eassign (.Evar 1680613796436341650 T3) r T3)
          rfl hev_rl_f rfl ?_
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 1680613796436341650) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m3 hL3 hst3 => wp_det det_val_do (hafter25 m3 hst3 hL3)
    by_cases h32 : 32 ≤ remOut
    · rw [show decide ((32 : Int) ≤ (remOut : Int)) = true by simp; omega] at hev_ge32_1
      refine wp_condition_at (C := fun r => .Eassign (.Evar 21775716612670556 T3) r T3)
        rfl hev_ge32_1 (b := true) rfl ?_
      have hev_so : Cstrategy.EvalSimpleRvalue ge e m1
          (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3)
            (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 18)) T17) T3)
          (.Vptr x.bDst (Ptrofs.repr soVal)) := by
        refine ev_binop (ev_binop hev_oend1 (.esr_val _ _)
          (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m1)) (.esr_val _ _) ?_
        have h := semSub_T3_int ge.genvCenv (b := x.bDst) (s := (oendOff : Int) - 14) (d := 18)
          ⟨by omega, by omega⟩ m1
        have heq : (oendOff : Int) - 14 - 18 = (soVal : Int) := by dsimp [soVal]; simp [h32]; omega
        rwa [heq] at h
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775716612670556 T3) r T3)
        rfl hev_so rfl ?_
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 21775716612670556) (by decide) rfl rfl rfl rfl
        (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => wp_det det_val_do (hafter24 m2 hst2 hL2)
    · rw [show decide ((32 : Int) ≤ (remOut : Int)) = false by simp; omega] at hev_ge32_1
      refine wp_condition_at (C := fun r => .Eassign (.Evar 21775716612670556 T3) r T3)
        rfl hev_ge32_1 (b := false) rfl ?_
      have hso_eq : x.dstOff + mid.length = soVal := by dsimp [soVal, op0]; simp [h32]
      have hev_so_f : Cstrategy.EvalSimpleRvalue ge e m1
          (.Evalof (.Evar 5720 T3) T3) (.Vptr x.bDst (Ptrofs.repr soVal)) := by
        rw [← hso_eq]; exact hev_op1
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775716612670556 T3) r T3)
        rfl hev_so_f rfl ?_
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 21775716612670556) (by decide) rfl rfl rfl rfl
        (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => wp_det det_val_do (hafter24 m2 hst2 hL2)
  -- Evaluate condition `(iend - ip >= 14 + 2) && (oend - op >= 14 + 18)` for step 23
  by_cases h16 : 16 ≤ remIn
  · rw [show decide ((16 : Int) ≤ (remIn : Int)) = true by simp; omega] at hev_ge16
    refine wp_seqand_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) (.Econdition r _ _ T3) T3)
      rfl hev_ge16 (b := true) rfl ?_
    by_cases h32 : 32 ≤ remOut
    · rw [show decide ((32 : Int) ≤ (remOut : Int)) = true by simp; omega] at hev_ge32_0
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) (.Econdition r _ _ T3) T3)
        rfl hev_ge32_0 rfl ?_
      refine wp_condition_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
        rfl (.esr_val _ _) (b := true) rfl ?_
      have hev_si : Cstrategy.EvalSimpleRvalue ge e m
          (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
            (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 2)) T17) T3)
          (.Vptr x.bSrc (Ptrofs.repr siVal)) := by
        refine ev_binop (ev_binop hev_iend0 (.esr_val _ _)
          (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m)) (.esr_val _ _) ?_
        have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := (iendOff : Int) - 14) (d := 2)
          ⟨by omega, by omega⟩ m
        have heq : (iendOff : Int) - 14 - 2 = (siVal : Int) := by dsimp [siVal]; simp [h16, h32]; omega
        rwa [heq] at h
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
        rfl hev_si rfl ?_
      refine wp_set_loc_at' (C := id) rfl hL (x := 21775710170219612) (by decide) rfl rfl rfl rfl
        (.esr_val _ _) rfl rfl fun m1 hL1 hst1 => wp_det det_val_do (hafter23 m1 hst1 hL1)
    · rw [show decide ((32 : Int) ≤ (remOut : Int)) = false by simp; omega] at hev_ge32_0
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) (.Econdition r _ _ T3) T3)
        rfl hev_ge32_0 rfl ?_
      refine wp_condition_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
        rfl (.esr_val _ _) (b := false) rfl ?_
      have hsi_eq : x.srcOff + ipRel = siVal := by dsimp [siVal, ip0]; simp [h32]
      have hev_si_f : Cstrategy.EvalSimpleRvalue ge e m
          (.Evalof (.Evar 5714 T3) T3) (.Vptr x.bSrc (Ptrofs.repr siVal)) := by
        rw [← hsi_eq]; exact hev_ip0
      refine wp_paren_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
        rfl hev_si_f rfl ?_
      refine wp_set_loc_at' (C := id) rfl hL (x := 21775710170219612) (by decide) rfl rfl rfl rfl
        (.esr_val _ _) rfl rfl fun m1 hL1 hst1 => wp_det det_val_do (hafter23 m1 hst1 hL1)
  · rw [show decide ((16 : Int) ≤ (remIn : Int)) = false by simp; omega] at hev_ge16
    refine wp_seqand_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) (.Econdition r _ _ T3) T3)
      rfl hev_ge16 (b := false) rfl ?_
    refine wp_condition_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
      rfl (.esr_val _ _) (b := false) rfl ?_
    have hsi_eq : x.srcOff + ipRel = siVal := by dsimp [siVal, ip0]; simp [h16]
    have hev_si_f : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Evar 5714 T3) T3) (.Vptr x.bSrc (Ptrofs.repr siVal)) := by
      rw [← hsi_eq]; exact hev_ip0
    refine wp_paren_at (C := fun r => .Eassign (.Evar 21775710170219612 T3) r T3)
      rfl hev_si_f rfl ?_
    refine wp_set_loc_at' (C := id) rfl hL (x := 21775710170219612) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl rfl fun m1 hL1 hst1 => wp_det det_val_do (hafter23 m1 hst1 hL1)

/-- All 7 labels of `fn_LZ4_decompress_generic` satisfy `LabelsOK` for `withPrefix64k`! -/
theorem all_labels_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hValid : DecompressNoDictValid m₀ x) (N : Nat) :
    LabelsOK (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N := by
  refine (labels_ok fun lbl s k hfind n hLbl t m hInv => ?_) N
  by_cases h1 : lbl = lblSafeDecode
  · subst h1
    rw [findLabel_safeDecode] at hfind
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfind)
    have hInv' : SafeEntryInv x e m₀ t m := by simpa [labelInv] using hInv
    exact label_safeDecode_ok S hS hC x e m₀ hValid n hLbl t m hInv'
  · by_cases h2 : lbl = lblSafeMatchCopy
    · subst h2
      rw [findLabel_safeMatchCopy] at hfind
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfind)
      have hInv' : SafeMatchCopyInv x e m₀ t m := by simpa [labelInv, h1] using hInv
      exact safeMatchCopy_kseq S hS x e m₀ hValid n hLbl t m hInv'
    · by_cases h3 : lbl = lblSafeMatchCopyBody
      · subst h3
        rw [findLabel_safeMatchCopyBody] at hfind
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfind)
        have hInv' : SafeMatchBodyInv x e m₀ t m := by simpa [labelInv, h1, h2] using hInv
        exact label_safeMatchCopyBody_ok S hS hC x e m₀ hValid n hLbl t m hInv'
      · by_cases h4 : lbl = lblOutputError
        · subst h4
          rw [findLabel_outputError] at hfind
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfind)
          have hInv' : ErrInv x e m₀ t m := by simpa [labelInv, h1, h2, h3] using hInv
          exact label_outputError_ok S hS x e m₀ n t m hInv'
        · by_cases h5 : lbl = lblDstTooSmall
          · subst h5
            rw [findLabel_dstTooSmall] at hfind
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfind)
            have hInv' : ErrInv x e m₀ t m := by simpa [labelInv, h1, h2, h3, h4] using hInv
            exact label_dstTooSmall_ok S hS x e m₀ n t m hInv'
          · exfalso; simp [labelInv, h1, h2, h3, h4, h5] at hInv

end DecompressNoDict
end Lz4Proof
