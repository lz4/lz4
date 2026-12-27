import Lz4Proof.Decompress64k.SafeDecode

/-!
# Fast decode loop (`sFastWhile`) verification for `LZ4_decompress_generic` (`withPrefix64k`)

Verifies the `LZ4_FAST_DEC_LOOP=1` hot loop (`sFastLoopBody`, 22 steps) on **all inputs**
including malicious ones (`offset = 0`, huge lengths, truncated input, etc.):
- `fastMatchCopy_triple`: steps 14..21 (`LZ4_copy18` shortcut, `LZ4_memcpy_using_offset` for
  both `offset = 0` and `1 ≤ offset < 16`, `LZ4_wildCopy64_overlap` for `offset ≥ 64`,
  `LZ4_wildCopy32_overlap` for `16 ≤ offset < 64`).
- `fastAfterOffset_triple`: steps 11..21 (`ml = token & 15`, `if (ml == 15)` via
  `read_variable_length(&ip, iend - 6)`, `ml += 4`, `goto safe_match_copy`, delegation to
  `fastMatchCopy_triple`).
- `fastLoopBody_triple` & `fastWhile_triple`: full fast-loop `while (1)` transitioning cleanly
  to `SafeEntryInv` on `break`, `SafeMatchCopyInv` on `goto safe_match_copy`, or `ErrInv` on
  `goto _output_error`.
-/

namespace Lz4Proof
namespace Decompress64k

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Steps 14..21 of `sFastLoopBody`: match copy far from `oend` (`op + ml < fastOend`) -/

set_option maxHeartbeats 600000 in
/-- Steps 14..21 of `sFastLoopBody` (`op + ml < oend - 64`), handling `LZ4_copy18`,
    `LZ4_memcpy_using_offset` (`offset = 0` and `1 ≤ offset < 16`), `LZ4_wildCopy64` (`offset ≥ 64`),
    and `LZ4_wildCopy32` (`16 ≤ offset < 64`), returning to `FastLoopInv`. -/
theorem fastMatchCopy_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hValid : Decompress64kValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hsrc18 : 18 ≤ x.srcBytes.length) (hout64 : 64 ≤ outCap x)
    {ipBefore ipAfter : Nat} {mid lits : List UInt8} {tok : UInt8} {offset ml : Nat}
    (hip_lt : ipAfter < x.srcBytes.length)
    (hml4 : 4 ≤ ml)
    (hml_tok : tok.toNat % 16 ≠ 15 → ml = tok.toNat % 16 + 4)
    (hfast_end : (mid ++ lits).length + ml + 64 < outCap x)
    (hoff_lt : offset < 65536)
    (hSteps : Lz4Steps x.prefix64k x.srcBytes 0 [] ipBefore mid)
    (hStep : Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid ipAfter
      (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset ml))
    {k : Cont} {N : Nat}
    (hC_k : Conts (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (FastLoopInv x e m₀) (SafeEntryInv x e m₀) (FastLoopInv x e m₀))
    {m : Mem}
    (hHist : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits))
    (hSrc : BytesIn m x.bSrc x.srcOff x.srcBytes)
    (hW : Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true)
    (hConsts : Lz4Consts m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hwf : Mem.Wf m)
    (hnext : m₀.nextblock + 44 ≤ m.nextblock)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
      ((frame64k x
        (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + (mid ++ lits).length)) (some (x.dstOff + outCap x))
        none none none none
        (some (x.dstOff + (mid ++ lits).length - offset)) (some offset) (some ml)
        (some (x.dstOff + outCap x - 64))).set
        28 (some (.Vint (Wrd.repr 32 tok.toNat))))) :
    WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N E0
      (.State fn_LZ4_decompress_generic (dropSeq 14 sFastLoopBody) k e m) := by
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, hdisj, _, _⟩ := hValid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  let opCur := x.dstOff + curOut.length
  let iendCur := x.srcOff + x.srcBytes.length
  let oendCur := x.dstOff + outCap x
  let fastOend := oendCur - 64
  let matchCur := opCur - offset
  have hfast_op : opCur + ml + 64 < oendCur := by dsimp [opCur, curOut, oendCur]; omega
  have hcur_le : curOut.length + ml + 64 < outCap x := hfast_end
  have hoend_lt : oendCur < 2 ^ 64 := hdstBound
  have hop_ge64 : 65535 ≤ opCur := by dsimp [opCur]; omega
  have hHist' : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) := by
    simpa [curOut, List.append_assoc] using hHist
  have hhist_len : (x.prefix64k ++ curOut).length = 65535 + curOut.length := by simp [hpre_len]
  let newOut := curOut ++ applyMatch (x.prefix64k ++ curOut) offset ml
  have hnewOut_len : newOut.length = curOut.length + ml := by
    dsimp only [newOut]
    rw [List.length_append, applyMatch_length (by rw [hhist_len]; omega)]
  have hnewOp_eq : opCur + ml = x.dstOff + newOut.length := by rw [hnewOut_len]; omega
  have hsteps_new : Lz4Steps x.prefix64k x.srcBytes 0 [] ipAfter newOut := by
    refine .step hSteps ?_
    simpa [newOut, curOut, List.append_assoc] using hStep
  intro n hn
  -- Shared continuation for steps 15..21 (when the `LZ4_copy18` shortcut is not taken)
  have hafter_c18 :
      Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
        (.State fn_LZ4_decompress_generic (dropSeq 15 sFastLoopBody) k e m) := by
    -- Step 15: `(void)0` (`assert(op + ml < oend - 64)`)
    refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
    -- Step 16: `if ((dict == 2) ? ... : (checkOffset && ...)) goto _offset_error;`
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
    -- Step 17: `if ((dict == 2) && (match < lowPrefix)) { ... }` -> `dict == 1 ≠ 2`, false!
    refine wp_det det_seq (wp_det det_if ?_)
    refine wp_seqand_at (C := id) rfl hev_dict_ne2 (b := false) rfl ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 18: `cpy = op + ml;` (slot 30, `403020`)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_op0 := ev_loc_of_getElem? hL (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ml0 := ev_loc_of_getElem? hL (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hadd_cpy : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ml)) T8 m =
        some (.Vptr x.bDst (Ptrofs.repr (opCur + ml))) := by
      have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ml) (by omega) m
      have heq : (opCur : Int) + (ml : Int) = ((opCur + ml : Nat) : Int) := by omega
      rwa [heq] at h
    refine wp_set_loc_at' (C := id) rfl hL (x := 403020) (by decide) rfl rfl rfl rfl
      (ev_binop hev_op0 hev_ml0 hadd_cpy) rfl rfl fun m1 hL1 hst1 => ?_
    have hlink1 := local_store_link hst1
    have hwf1 : Mem.Wf m1 := Mem.wf_store_of_success hwf hst1
    have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hlink1
    have hnext1 : m₀.nextblock + 44 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
    have hConsts1 : Lz4Consts m1 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
    have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
    have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
      hlink1.bytesIn hwf hHist' fun _ _ _ => hbDst_lt
    have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink1.rangePerm hwf hW fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Step 19: `(void)0` (`assert(op <= oend && oend - op >= 64)`)
    refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
    -- Shared epilogue after step 20 (match copy wrote `written` bytes covering `ml` bytes of `applyMatch`):
    -- executes step 21 `op = cpy;` and returns via `hC_k.normal` with `FastLoopInv`!
    have hafter_copy :
        ∀ (m2 : Mem) (written : Nat),
          ml ≤ written →
          opCur + written ≤ oendCur →
          Modif (rng x.bDst opCur (opCur + written)) m1 m2 →
          BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) →
          Mem.Wf m2 →
          Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
            (.State fn_LZ4_decompress_generic .Sskip
              (.Kseq (dropSeq 21 sFastLoopBody) k) e m2) := by
      intro m2 written hml_le_w hw_le_oend hmod2 hmatch_in2 hwf2
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
      have hnext2 : m₀.nextblock + 44 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
      have hL2 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2 _ :=
        (loc_modifies hL1 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
          fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
      have hConsts2 : Lz4Consts m2 := consts_of_modif_dst hwf1 hConsts1 hmod2 hbInc hbDec hbRvl
      have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes :=
        hmod2.bytesIn hwf1 hSrc1 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
          rcases hdisj hsrcPos houtPos with hne | hle | hge
          · exact hne hb
          · omega
          · omega
      have hHistPrev2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
        hmod2.bytesIn hwf1 hHist1 fun i h1 h2 ⟨_, hlo, _⟩ => by
          simp only [List.length_append, hpre_len] at h2; omega
      have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ newOut) :=
        bytesIn_prefix_extend h64 hpre_len hHistPrev2 hmatch_in2
      have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      refine wp_det det_skip_seq (wp_det det_do ?_)
      -- Step 21: `op = cpy;`
      have hev_cpy2 := ev_loc_of_getElem? hL2 (x := 403020) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_set_loc_at' (C := id) rfl hL2 (x := 5720) (by decide) rfl rfl rfl rfl
        hev_cpy2 rfl rfl fun m3 hL3 hst3 => ?_
      have hlink3 := local_store_link hst3
      have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
      have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
      have hnext3 : m₀.nextblock + 44 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
      have hConsts3 : Lz4Consts m3 :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
      have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
      have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ newOut) :=
        hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
      have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
      refine wp_det det_val_do ?_
      have hL_fast : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m3
          (frame64k x
            (some (x.srcOff + ipAfter)) (some iendCur)
            (some (x.dstOff + newOut.length)) (some oendCur)
            none none none none none none none (some fastOend)) := by
        refine loc_weaken_vals hL3 rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 26 => exact hv
        | 13 =>
          have hv' : v = .Vptr x.bDst (Ptrofs.repr (opCur + ml)) := by
            have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
          subst hv'; rfl
        | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 28 | 29 | 30 | 31 | 32 | 33 |
          34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
        | _ + 44 => cases hv
      exact hC_k.normal E0 m3 ⟨rfl, hsrcPos, houtPos, hsrc18, hout64, ipAfter, newOut,
        ⟨by omega, by omega, hsteps_new, hHist3, hSrc3, hW3, hConsts3, hK3, hwf3, hnext3⟩,
        hip_lt, by omega, hL_fast⟩ n hn
    -- Step 20: `if (offset < 16) LZ4_memcpy_using_offset(...) else if (offset >= 64) LZ4_wildCopy64(...) else LZ4_wildCopy32(...)`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_off1 := ev_loc_of_getElem? hL1 (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_lt16 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .One (.Ebinop .Olt (.Evalof (.Evar 100100273112 T8) T8)
          (.Eval (.Vint (Wrd.repr 32 16)) T17) T17) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (offset < 16))) :=
      ev_binop (ev_binop hev_off1 (.esr_val _ _) (sem_u64_lt_i32 ge.genvCenv (by omega) (by decide) m1))
        (.esr_val _ _) (sem_ne0_ofBool ge.genvCenv _ m1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt16) ?_
    by_cases hoff16 : offset < 16
    · -- `offset < 16`: `LZ4_memcpy_using_offset(op, match, cpy, offset)`
      rw [show decide (offset < 16) = true by simp [hoff16]]
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
      obtain ⟨hb_ge, hb_le⟩ := baseWrittenLen_bounds opCur ml
      by_cases hoff0 : offset = 0
      · -- Malicious `offset = 0`: `LZ4_memcpy_using_offset_zero_ok`!
        csp_call (LZ4_memcpy_using_offset_zero_ok S hS hC)
        refine ⟨⟨x.bDst, opCur, opCur + ml⟩, ?_, ?_⟩
        · spec_open
          exact ⟨by simp [hoff0, opCur, curOut], hConsts1, hbInc, hbDec, hbRvl,
            rangePerm_sub hW1 (by omega) (by omega),
            weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
            by omega, by omega⟩
        · intro t2 v2 m2 hpost2 _
          apply wp_mem_wf; intro hwf2
          dsimp only [memcpyUsingOffsetZeroSpec] at hpost2
          rcases hpost2 with ⟨rfl, -, hcop2, hmod2⟩
          refine wp_det det_val_do ?_
          have hmatch2 : BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) := by
            have htk := bytesIn_window hcop2 0 ml (by simp; omega)
            have heq : ((List.replicate (baseWrittenLen opCur (opCur + ml)) (0 : UInt8)).drop 0).take ml =
                applyMatch (x.prefix64k ++ curOut) offset ml := by
              rw [List.drop_zero, List.take_replicate, Nat.min_eq_left hb_ge]
              unfold applyMatch; simp [hoff0]
            rw [heq] at htk
            have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
            rwa [h0] at htk
          exact hafter_copy m2 (baseWrittenLen opCur (opCur + ml)) hb_ge (by omega) hmod2 hmatch2 hwf2
      · -- `1 ≤ offset < 16`: `LZ4_memcpy_using_offset_ok`!
        let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
        have hpref_len : prefSlice.length = offset := by
          simp only [prefSlice, List.length_drop, hhist_len]; omega
        have hpref_in : BytesIn m1 x.bDst matchCur prefSlice := by
          have hw := bytesIn_window hHist1 (65535 + curOut.length - offset) offset (by
            rw [hhist_len]; omega)
          have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
              prefSlice := by
            simp only [prefSlice, hhist_len]
            exact List.take_of_length_le (by simp [hhist_len]; omega)
          rw [htake] at hw
          have hoff_m : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
              (matchCur : Int) := by omega
          rwa [hoff_m] at hw
        have hmu_le : memcpyUsingOffsetLen offset opCur (opCur + ml) ≤ baseWrittenLen opCur (opCur + ml) :=
          memcpyUsingOffsetLen_le_base offset opCur (opCur + ml)
        have hmu_cov : opCur + ml ≤ opCur + memcpyUsingOffsetLen offset opCur (opCur + ml) :=
          memcpyUsingOffsetLen_covers offset opCur (opCur + ml)
        csp_call (LZ4_memcpy_using_offset_ok S hS hC)
        refine ⟨⟨x.bDst, opCur, matchCur, opCur + ml, offset, prefSlice⟩, ?_, ?_⟩
        · spec_open
          exact ⟨rfl, hConsts1, hbInc, hbDec, hbRvl, by omega, by omega, hpref_len, hpref_in,
            rangePerm_sub hW1 (by omega) (by omega),
            weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
            by omega, by omega⟩
        · intro t2 v2 m2 hpost2 _
          apply wp_mem_wf; intro hwf2
          dsimp only [memcpyUsingOffsetSpec] at hpost2
          rcases hpost2 with ⟨rfl, -, hcop2, hmod2⟩
          refine wp_det det_val_do ?_
          have hcop_am : BytesIn m2 x.bDst opCur
              (applyMatch (x.prefix64k ++ curOut) offset (memcpyUsingOffsetLen offset opCur (opCur + ml))) := by
            have hcm : copyMatchOut prefSlice (memcpyUsingOffsetLen offset opCur (opCur + ml)) =
                applyMatch (x.prefix64k ++ curOut) offset (memcpyUsingOffsetLen offset opCur (opCur + ml)) := by
              unfold applyMatch; simp [hoff0, prefSlice]
            rw [← hcm]; exact hcop2
          have hmatch2 : BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) := by
            have htk := bytesIn_window hcop_am 0 ml (by
              rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
            rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) (by omega)] at htk
            have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
            rwa [h0] at htk
          exact hafter_copy m2 (memcpyUsingOffsetLen offset opCur (opCur + ml))
            (by omega) (by omega) hmod2 hmatch2 hwf2
    · -- `offset ≥ 16`: `else if (offset >= 64) LZ4_wildCopy64(...) else LZ4_wildCopy32(...)`
      rw [show decide (offset < 16) = false by simp [hoff16]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
      have hev_ge64 : Cstrategy.EvalSimpleRvalue ge e m1
          (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
          (Val.ofBool (decide (64 ≤ offset))) :=
        ev_binop hev_off1 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m1)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
      let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
      have hpref_len : prefSlice.length = offset := by
        simp only [prefSlice, List.length_drop, hhist_len]; omega
      have hpref_in : BytesIn m1 x.bDst matchCur prefSlice := by
        have hw := bytesIn_window hHist1 (65535 + curOut.length - offset) offset (by
          rw [hhist_len]; omega)
        have htake : ((x.prefix64k ++ curOut).drop (65535 + curOut.length - offset)).take offset =
            prefSlice := by
          simp only [prefSlice, hhist_len]
          exact List.take_of_length_le (by simp [hhist_len]; omega)
        rw [htake] at hw
        have hoff_m : ((x.dstOff - 65535 : Nat) : Int) + ((65535 + curOut.length - offset : Nat) : Int) =
            (matchCur : Int) := by omega
        rwa [hoff_m] at hw
      by_cases hoff64 : 64 ≤ offset
      · -- `offset ≥ 64`: `LZ4_wildCopy64_overlap_ok`!
        rw [show decide (64 ≤ offset) = true by simp [hoff64]]
        refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
        obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 64 (by decide) opCur ml
        csp_call (LZ4_wildCopy64_overlap_ok S hS hC)
        refine ⟨⟨x.bDst, opCur, matchCur, opCur + ml, prefSlice⟩, ?_, ?_⟩
        · spec_open
          exact ⟨rfl, by omega, by omega, hpref_in,
            rangePerm_sub hW1 (by omega) (by omega),
            weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
            by omega, by omega⟩
        · intro t2 v2 m2 hpost2 _
          apply wp_mem_wf; intro hwf2
          dsimp only [wildCopyOverlapSpec] at hpost2
          rcases hpost2 with ⟨rfl, -, hcop2, hmod2⟩
          refine wp_det det_val_do ?_
          have hcop_am : BytesIn m2 x.bDst opCur
              (applyMatch (x.prefix64k ++ curOut) offset (wildCopyLen 64 opCur (opCur + ml))) := by
            have hcm : copyMatchOut prefSlice (wildCopyLen 64 opCur (opCur + ml)) =
                applyMatch (x.prefix64k ++ curOut) offset (wildCopyLen 64 opCur (opCur + ml)) := by
              unfold applyMatch; simp [show offset ≠ 0 by omega, prefSlice]
            rw [← hcm]; exact hcop2
          have hmatch2 : BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) := by
            have htk := bytesIn_window hcop_am 0 ml (by
              rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
            rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) hwc_ge] at htk
            have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
            rwa [h0] at htk
          exact hafter_copy m2 (wildCopyLen 64 opCur (opCur + ml)) hwc_ge (by omega) hmod2 hmatch2 hwf2
      · -- `16 ≤ offset < 64`: `LZ4_wildCopy32_overlap_ok`!
        rw [show decide (64 ≤ offset) = false by simp [hoff64]]
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_do ?_)
        obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 32 (by decide) opCur ml
        csp_call (LZ4_wildCopy32_overlap_ok S hS hC)
        refine ⟨⟨x.bDst, opCur, matchCur, opCur + ml, prefSlice⟩, ?_, ?_⟩
        · spec_open
          exact ⟨rfl, by omega, by omega, hpref_in,
            rangePerm_sub hW1 (by omega) (by omega),
            weakValid_of_rangePerm_le hW1 (by omega) (by omega) (by omega),
            by omega, by omega⟩
        · intro t2 v2 m2 hpost2 _
          apply wp_mem_wf; intro hwf2
          dsimp only [wildCopyOverlapSpec] at hpost2
          rcases hpost2 with ⟨rfl, -, hcop2, hmod2⟩
          refine wp_det det_val_do ?_
          have hcop_am : BytesIn m2 x.bDst opCur
              (applyMatch (x.prefix64k ++ curOut) offset (wildCopyLen 32 opCur (opCur + ml))) := by
            have hcm : copyMatchOut prefSlice (wildCopyLen 32 opCur (opCur + ml)) =
                applyMatch (x.prefix64k ++ curOut) offset (wildCopyLen 32 opCur (opCur + ml)) := by
              unfold applyMatch; simp [show offset ≠ 0 by omega, prefSlice]
            rw [← hcm]; exact hcop2
          have hmatch2 : BytesIn m2 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) := by
            have htk := bytesIn_window hcop_am 0 ml (by
              rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
            rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) hwc_ge] at htk
            have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
            rwa [h0] at htk
          exact hafter_copy m2 (wildCopyLen 32 opCur (opCur + ml)) hwc_ge (by omega) hmod2 hmatch2 hwf2
  -- Step 14: `if (((token & 15) != 15) && (offset >= 8))`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_tok0 := ev_loc_of_getElem? hL (x := 1463371293) (ty := T0) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mask15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  have hev_tok_and15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Oand (.Evalof (.Evar 1463371293 T0) T0)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
      (.Vint (Wrd.repr 32 (tok.toNat % 16))) :=
    ev_binop hev_tok0 hev_mask15 (sem_and15_u32 ge.genvCenv tok m)
  have hml0_lt16 : tok.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hev_ne15 : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .One
        (.Ebinop .Oand (.Evalof (.Evar 1463371293 T0) T0)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T0)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
      (Val.ofBool (decide (tok.toNat % 16 ≠ 15))) := by
    refine ev_binop hev_tok_and15 hev_mask15 ?_
    change semBinaryOperation ge.genvCenv .One
      (.Vint (Wrd.repr 32 (tok.toNat % 16))) T0 (.Vint (Wrd.repr 32 15)) T0 m = _
    unfold semBinaryOperation semCmp
    rw [show classifyCmp T0 T0 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T0 T0 = BinarithCase.i .Unsigned from rfl]
    dsimp only [binarithType]
    have hc1 : semCast (.Vint (Wrd.repr 32 (tok.toNat % 16))) T0 (.Tint .I32 .Unsigned noattr) m =
        some (.Vint (Wrd.repr 32 (tok.toNat % 16))) := rfl
    have hc2 : semCast (.Vint (Wrd.repr 32 15)) T0 (.Tint .I32 .Unsigned noattr) m =
        some (.Vint (Wrd.repr 32 15)) := rfl
    rw [hc1, hc2]; dsimp only
    congr 1
    show Val.ofBool (Wrd.cmpu .Cne (Wrd.repr 32 (tok.toNat % 16)) (Wrd.repr 32 15)) =
      Val.ofBool (decide (tok.toNat % 16 ≠ 15))
    congr 1
    simp only [Wrd.cmpu, Wrd.eq, Wrd.repr]
    by_cases h : tok.toNat % 16 = 15
    · have hm : ((tok.toNat : Int) % 16) = 15 := by omega
      simp [h, hm]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofInt] at ht
      omega
  by_cases hml15 : tok.toNat % 16 = 15
  · rw [show decide (tok.toNat % 16 ≠ 15) = false by simp [hml15]] at hev_ne15
    refine wp_seqand_at (C := id) rfl hev_ne15 (b := false) rfl ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hafter_c18)
  · rw [show decide (tok.toNat % 16 ≠ 15) = true by simp [hml15]] at hev_ne15
    refine wp_seqand_at (C := id) rfl hev_ne15 (b := true) rfl ?_
    have hev_off0 := ev_loc_of_getElem? hL (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ge8 : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Oge (.Evalof (.Evar 100100273112 T8) T8) (.Eval (.Vint (Wrd.repr 32 8)) T17) T17)
        (Val.ofBool (decide (8 ≤ offset))) :=
      ev_binop hev_off0 (.esr_val _ _) (sem_u64_ge_i32 ge.genvCenv (by omega) (by decide) m)
    by_cases hoff8 : 8 ≤ offset
    · -- Shortcut triggers: `dict == 1`, `LZ4_copy18(op, match); op += ml; continue;`
      have hml_le18 : ml ≤ 18 := by have := hml_tok hml15; omega
      rw [show decide (8 ≤ offset) = true by simp [hoff8]] at hev_ge8
      refine wp_paren_at (C := id) rfl hev_ge8 rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      -- `if ((dict == 1) || ((dict == 0) && ...))` -> `dict == 1` is true!
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_dict0 := ev_loc_of_getElem? hL (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_dict_eq1 : Cstrategy.EvalSimpleRvalue ge e m
          (.Ebinop .Oeq (.Evalof (.Evar 24429709 T17) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
          (.Vint (Wrd.repr 32 1)) :=
        ev_binop hev_dict0 (.esr_val _ _) rfl
      refine wp_seqor_at (C := id) rfl hev_dict_eq1 (b := true) rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      -- Three `(void)0` asserts
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
      -- `LZ4_copy18(op, match);`
      let prefSlice := (x.prefix64k ++ curOut).drop ((x.prefix64k ++ curOut).length - offset)
      have hpref_len : prefSlice.length = offset := by
        simp only [prefSlice, List.length_drop, hhist_len]; omega
      have hpref_in : BytesIn m x.bDst matchCur prefSlice := by
        have hw := bytesIn_window hHist' (65535 + curOut.length - offset) offset (by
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
      csp_call (LZ4_copy18_overlap_ok S hS hC)
      refine ⟨⟨x.bDst, opCur, matchCur, prefSlice⟩, ?_, ?_⟩
      · spec_open
        exact ⟨rfl, by omega, by omega, hpref_in,
          rangePerm_sub hW (by omega) (by omega), by omega⟩
      · intro t1 v1 m1 hpost1 _
        apply wp_mem_wf; intro hwf1
        dsimp only [copy18OverlapSpec] at hpost1
        rcases hpost1 with ⟨rfl, -, hcop18, hmod1⟩
        have hK1 : PermsGe (fun _ _ => True) m₀ m1 := pk_link hK hmod1
        have hnext1 : m₀.nextblock + 44 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
        have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
          (loc_modifies hL hmod1.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
            fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
        have hConsts1 : Lz4Consts m1 := consts_of_modif_dst hwf hConsts hmod1 hbInc hbDec hbRvl
        have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
          hmod1.bytesIn hwf hSrc fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
            rcases hdisj hsrcPos houtPos with hne | hle | hge
            · exact hne hb
            · omega
            · omega
        have hHistPrev1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ curOut) :=
          hmod1.bytesIn hwf hHist' fun i h1 h2 ⟨_, hlo, _⟩ => by
            simp only [List.length_append, hpre_len] at h2; omega
        have hmatch1 : BytesIn m1 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset ml) := by
          have hcop_am : BytesIn m1 x.bDst opCur (applyMatch (x.prefix64k ++ curOut) offset 18) := by
            have hcm : copyMatchOut prefSlice 18 = applyMatch (x.prefix64k ++ curOut) offset 18 := by
              unfold applyMatch; simp [show offset ≠ 0 by omega, prefSlice]
            rw [← hcm]; exact hcop18
          have htk := bytesIn_window hcop_am 0 ml (by
            rw [applyMatch_length (by rw [hhist_len]; omega)]; omega)
          rw [List.drop_zero, applyMatch_take (by rw [hhist_len]; omega) hml_le18] at htk
          have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
          rwa [h0] at htk
        have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ newOut) :=
          bytesIn_prefix_extend h64 hpre_len hHistPrev1 hmatch1
        have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hmod1.rangePerm hwf hW fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `op += ml;`
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ml1 := ev_loc_of_getElem? hL1 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_op1 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ml)) T8 m1 =
            some (.Vptr x.bDst (Ptrofs.repr (opCur + ml))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ml) (by omega) m1
          have heq : (opCur : Int) + (ml : Int) = ((opCur + ml : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL1 (x := 5720) (by decide) rfl rfl rfl rfl rfl
          hev_ml1 hadd_op1 rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 44 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 : Lz4Consts m2 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ newOut) :=
          hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `continue;` propagates out of the 2 `Kseq` frames into `hC_k.cont`!
        refine wp_det det_continue_seq (wp_det det_continue_seq ?_)
        have hL_fast : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
            (frame64k x
              (some (x.srcOff + ipAfter)) (some iendCur)
              (some (x.dstOff + newOut.length)) (some oendCur)
              none none none none none none none (some fastOend)) := by
          refine loc_weaken_vals hL2 rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 26 => exact hv
          | 13 =>
            have hv' : v = .Vptr x.bDst (Ptrofs.repr (opCur + ml)) := by
              have := Option.some.inj (Option.some.inj hv); rw [← hnewOp_eq] at this; exact this.symm
            subst hv'; rfl
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 28 | 29 | 30 | 31 | 32 | 33 |
            34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
          | _ + 44 => cases hv
        exact hC_k.cont E0 m2 ⟨rfl, hsrcPos, houtPos, hsrc18, hout64, ipAfter, newOut,
          ⟨by omega, by omega, hsteps_new, hHist2, hSrc2, hW2, hConsts2, hK2, hwf2, hnext2⟩,
          hip_lt, by omega, hL_fast⟩ n hn
    · -- `offset < 8`: skip `if` -> `hafter_c18`
      rw [show decide (8 ≤ offset) = false by simp [hoff8]] at hev_ge8
      refine wp_paren_at (C := id) rfl hev_ge8 rfl ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq hafter_c18)

/-! ## Steps 11..21 of `sFastLoopBody`: match length decoding + `safe_match_copy` handoff -/

set_option maxHeartbeats 800000 in
/-- Steps 11..21 of `sFastLoopBody` (`(void)0`, `ml = token & 15`, `if (ml == 15) ... else ...`,
    and delegation to `fastMatchCopy_triple` or `goto safe_match_copy` / `_output_error`). -/
theorem fastAfterOffset_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hValid : Decompress64kValid m₀ x) (hsrcPos : 0 < x.srcSize) (houtPos : 0 < x.outputSize)
    (hsrc18 : 18 ≤ x.srcBytes.length) (hout64 : 64 ≤ outCap x)
    {ipBefore ipAfterLL : Nat} {mid : List UInt8} {tok b0 b1 : UInt8} {ll : Nat}
    (hip_lt : ipBefore < x.srcBytes.length)
    (htok_eq : x.srcBytes[ipBefore]? = some tok)
    (hdecLL : DecodeLen x.srcBytes (tok.toNat / 16) (ipBefore + 1) ll ipAfterLL)
    (hipOff_lt : ipAfterLL + ll + 2 < x.srcBytes.length)
    (hb0_eq : x.srcBytes[ipAfterLL + ll]? = some b0)
    (hb1_eq : x.srcBytes[ipAfterLL + ll + 1]? = some b1)
    (hcur_margin : (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length + 50 ≤ outCap x)
    (hSteps : Lz4Steps x.prefix64k x.srcBytes 0 [] ipBefore mid)
    {k : Cont} {N : Nat}
    (hk : callCont k = .Kstop)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hC_k : Conts (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (FastLoopInv x e m₀) (SafeEntryInv x e m₀) (FastLoopInv x e m₀))
    {m : Mem}
    (hHist : BytesIn m x.bDst ((x.dstOff - 65535 : Nat) : Int)
      (x.prefix64k ++ mid ++ (x.srcBytes.drop ipAfterLL).take ll))
    (hSrc : BytesIn m x.bSrc x.srcOff x.srcBytes)
    (hW : Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true)
    (hConsts : Lz4Consts m)
    (hK : PermsGe (fun _ _ => True) m₀ m)
    (hwf : Mem.Wf m)
    (hnext : m₀.nextblock + 44 ≤ m.nextblock)
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
      ((frame64k x
        (some (x.srcOff + (ipAfterLL + ll + 2))) (some (x.srcOff + x.srcBytes.length))
        (some (x.dstOff + (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length)) (some (x.dstOff + outCap x))
        none none none none
        (some (x.dstOff + (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length - readLE16Nat b0 b1))
        (some (readLE16Nat b0 b1)) none
        (some (x.dstOff + outCap x - 64))).set
        28 (some (.Vint (Wrd.repr 32 tok.toNat))))) :
    WpA (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) N E0
      (.State fn_LZ4_decompress_generic (dropSeq 11 sFastLoopBody) k e m) := by
  have hValid0 := hValid
  obtain ⟨hConsts0, _, _, _, _, _, _, _, h64, hpre_len, hpre0,
    hsrc_valid, hout_valid, _, _, _, _, _⟩ := hValid
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hL.wf₀ hpre0 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hsrcBound : x.srcOff + x.srcBytes.length < 2 ^ 64 := (hsrc_valid hsrcPos).2.2
  have hdstBound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let lits := (x.srcBytes.drop ipAfterLL).take ll
  let curOut := mid ++ lits
  let ipAfterOff := ipAfterLL + ll + 2
  let offset := readLE16Nat b0 b1
  let ml0 := tok.toNat % 16
  have hoff_lt : offset < 65536 := by
    unfold offset readLE16Nat; have := b0.toNat_lt; have := b1.toNat_lt; omega
  have hml0_lt16 : ml0 < 16 := Nat.mod_lt _ (by decide)
  have hml0_lt32 : ml0 < 2 ^ 32 := Nat.lt_trans hml0_lt16 (by decide)
  let opCur := x.dstOff + curOut.length
  let iendCur := x.srcOff + x.srcBytes.length
  let oendCur := x.dstOff + outCap x
  let fastOend := oendCur - 64
  let matchCur := opCur - offset
  have hcur50 : curOut.length + 50 ≤ outCap x := hcur_margin
  have hcur50' : (mid ++ lits).length + 50 ≤ outCap x := hcur_margin
  have hop50 : opCur + 50 ≤ oendCur := by dsimp [opCur, oendCur]; omega
  have hoend_lt : oendCur < 2 ^ 64 := hdstBound
  have hfo_add : fastOend + 64 = oendCur := by dsimp [fastOend, oendCur]; omega
  have hcur_op : opCur = x.dstOff + (mid ++ lits).length := rfl
  intro n hn
  -- Step 11: `(void)0` (`assert(match <= op)`)
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  -- Step 12: `ml = token & 15;` (slot 23)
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
  have hnext1 : m₀.nextblock + 44 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
    hlink1.rangePerm hwf hW fun _ _ _ => trivial
  have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
      ((frame64k x
        (some (x.srcOff + ipAfterOff)) (some iendCur)
        (some opCur) (some oendCur)
        none none none none
        (some matchCur) (some offset) (some ml0) (some fastOend)).set
        28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
    refine loc_weaken_vals hL1_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
      21 | 22 | 23 | 26 | 28 => exact hv
    | 17 | 18 | 19 | 20 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 |
      39 | 40 | 41 | 42 | 43 => cases hv
    | _ + 44 => cases hv
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 13: `if (ml == 15) { ... } else { ... }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ml1 := ev_loc_of_getElem? hL1 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_mask15_1 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
  have hev_ml_eq15 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Oeq (.Evalof (.Evar 5462 T8) T8)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Eval (.Vint (Wrd.repr 32 4)) T17) T0) (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
      (Val.ofBool (decide (ml0 = 15))) :=
    ev_binop hev_ml1 hev_mask15_1 (sem_u64_eq_u32 ge.genvCenv (a := ml0) (u := 15) (by omega) (by decide) m1)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ml_eq15) ?_
  cases hml_case : decide (ml0 = 15) with
  | true =>
    have hml15 : ml0 = 15 := of_decide_eq_true hml_case
    refine wp_det (det_val_if (b := true) rfl) ?_
    -- `size_t const addl = read_variable_length(&ip, iend - (1 + 5));` (slot 33, `4534383727434`)
    refine wp_det det_seq (wp_det det_do ?_)
    obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc hL1 rfl
    let ilim := iendCur - 6
    let rvlSlice := (x.srcBytes.drop ipAfterOff).take (ilim - (x.srcOff + ipAfterOff))
    have hrvl_len : rvlSlice.length = ilim - (x.srcOff + ipAfterOff) := by
      simp only [rvlSlice, List.length_take, List.length_drop]; omega
    have hrvl_in : BytesIn m1 x.bSrc ((x.srcOff + ipAfterOff : Nat) : Int) rvlSlice := by
      have hw := bytesIn_window hSrc1 ipAfterOff (ilim - (x.srcOff + ipAfterOff)) (by omega)
      have hoff : (x.srcOff : Int) + (ipAfterOff : Int) = ((x.srcOff + ipAfterOff : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hw_ip : Mem.weakValidPointer m1 x.bSrc (x.srcOff + ipAfterOff) = true :=
      weakValid_of_bytesIn hSrc1 (by omega) (by omega) (by omega)
    have hw_ilim : Mem.weakValidPointer m1 x.bSrc ilim = true :=
      weakValid_of_bytesIn hSrc1 (by omega) (by omega) (by omega)
    have hrvl_blk_ne : m₀.nextblock + 11 ≠ rvl_error_blk := by
      obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
    have hrvl_src_ne : m₀.nextblock + 11 ≠ x.bSrc := by bomega
    have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
      rw [hrvl_len]; have hsz := (hsrc_valid hsrcPos).1; unfold rvlErrorVal; omega
    -- Evaluate `iend - (1 + 5)` cleanly for `csp_call`!
    have hev_iend1 := ev_loc_of_getElem? hL1 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_6 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17)
        (.Vint (Wrd.repr 32 6)) :=
      ev_binop (.esr_val _ _) (.esr_val _ _) rfl
    have hev_ilim : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
          (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
        (.Vptr x.bSrc (Ptrofs.repr ilim)) := by
      refine ev_binop hev_iend1 hev_6 ?_
      have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := iendCur) (d := 6) ⟨by omega, by omega⟩ m1
      have heq : (iendCur : Int) - 6 = (ilim : Int) := by dsimp [ilim]; omega
      rwa [heq] at h
    csp_call (read_variable_length_ok S hS)
    refine ⟨⟨m₀.nextblock + 11, 0, x.bSrc, x.srcOff + ipAfterOff, ilim, rvlSlice⟩, ?_, ?_⟩
    · spec_open
      exact ⟨rfl, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts1.rvlErr, hrvl_in, hrvl_len,
        hw_ip, hw_ilim, by omega, by omega, by omega, hrvl_bound⟩
    · intro t2 v2 m2 hpost2 _
      apply wp_mem_wf; intro hwf2
      dsimp only [readVarLenSpecC] at hpost2
      rcases hpost2 with ⟨rfl, hmod2, hres2⟩
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
      have hnext2 : m₀.nextblock + 44 ≤ m2.nextblock := Nat.le_trans hnext1 hmod2.unch.nextblock
      have hConsts2 : Lz4Consts m2 := by
        obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
        refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
        · exact load_unchanged hmod2.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts1.inc32 i hi)
        · exact load_unchanged hmod2.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts1.dec64 i hi)
        · exact load_unchanged hmod2.unch (by simp [Mem.validBlock]; bomega)
            (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts1.rvlErr
      have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes :=
        hmod2.bytesIn hwf1 hSrc1 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
        hmod2.bytesIn hwf1 hHist1 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
      have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hmod2.rangePerm hwf1 hW1 fun _ _ _ => trivial
      cases hrvl_spec : readVarLenSpec rvlSlice with
      | none =>
        rw [hrvl_spec] at hres2
        rcases hres2 with ⟨rfl, hip_ld2⟩
        have hip_ld2' : Mem.load .Mptr m2 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr ((max (x.srcOff + ipAfterOff) ilim : Nat) : Int))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld2
          have hm : max ((x.srcOff : Int) + (ipAfterOff : Int)) (ilim : Int) =
              ((max (x.srcOff + ipAfterOff) ilim : Nat) : Int) := by omega
          rw [← hm]; exact hip_ld2
        have hL2 := loc_of_rvl_ip hL1 hmod2 hip_ld2'
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 4534383727434) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 44 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a1 := ev_loc_of_getElem? hL3 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m3
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL3 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m3 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts3.rvlErr)
        have hev_eq_err : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Oeq (.Evalof (.Evar 4534383727434 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool true) := by
          have h := sem_u64_eq ge.genvCenv (a := rvlErrorVal) (b := rvlErrorVal)
            (by unfold rvlErrorVal; omega) (by unfold rvlErrorVal; omega) m3
          simpa using ev_binop hev_a1 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_err) ?_
        refine wp_det (det_val_if (b := true) rfl) ?_
        exact wp_goto_lbl (lbl := lblOutputError) (by simpa [callCont] using hk) hn hLbl
          findLabel_outputError
          (by
            simp only [labelInv, show lblOutputError ≠ lblSafeDecode by decide,
              show lblOutputError ≠ lblSafeMatchCopy by decide,
              show lblOutputError ≠ lblSafeMatchCopyBody by decide, ite_false, ite_true]
            exact ⟨rfl, _, hL3, rfl, hK3, hwf3, hnext3⟩)
      | some p =>
        rcases p with ⟨addl, consumed⟩
        rw [hrvl_spec] at hres2
        rcases hres2 with ⟨rfl, hip_ld2⟩
        obtain ⟨hc1, hcle, haddl_lt⟩ := readVarLenSpec_bounds hrvl_spec
        have hipML_lt : ipAfterOff + consumed < x.srcBytes.length := by rw [hrvl_len] at hcle; omega
        have haddl_bound : addl < rvlErrorVal := by rw [hrvl_len] at hcle; omega
        have hip_ld2' : Mem.load .Mptr m2 (m₀.nextblock + 11) 0 =
            some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterOff + consumed)))) := by
          have h0 : ((0 : Nat) : Int) = 0 := rfl
          rw [h0] at hip_ld2
          simpa [Int.add_assoc] using hip_ld2
        have hL2 := loc_of_rvl_ip hL1 hmod2 hip_ld2'
        refine wp_set_loc_at' (C := id) rfl hL2 (x := 4534383727434) (by decide) rfl rfl rfl rfl
          (.esr_val _ _) rfl rfl fun m3 hL3 hst3 => ?_
        have hlink3 := local_store_link hst3
        have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
        have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
        have hnext3 : m₀.nextblock + 44 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
        have hConsts3 : Lz4Consts m3 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
        have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
        have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
        have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if (addl__1 == rvl_error)` -> false
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_a1 := ev_loc_of_getElem? hL3 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_rvl_g : Cstrategy.EvalSimpleRvalue ge e m3
            (.Evalof (.Evar 25721660665059291 T8) T8) (.Vlong (Wrd.repr 64 rvlErrorVal)) :=
          ev_load (ty := T8) (.esl_var_global 25721660665059291 T8 rvl_error_blk
            (Loc.get_none hL3 (by decide)) symb_rvl_error) rfl rfl rfl (by
              show Mem.load .Mint64 m3 rvl_error_blk Ptrofs.zero.unsigned = _
              rw [show Ptrofs.zero.unsigned = 0 from rfl]; exact hConsts3.rvlErr)
        have hev_ne_err : Cstrategy.EvalSimpleRvalue ge e m3
            (.Ebinop .Oeq (.Evalof (.Evar 4534383727434 T8) T8)
              (.Evalof (.Evar 25721660665059291 T8) T8) T17) (Val.ofBool false) := by
          have h := sem_u64_eq ge.genvCenv (a := addl) (b := rvlErrorVal)
            (by unfold rvlErrorVal at haddl_bound; omega) (by unfold rvlErrorVal; omega) m3
          have hne : decide (addl = rvlErrorVal) = false := by simp; omega
          rw [hne] at h
          exact ev_binop hev_a1 hev_rvl_g h
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ne_err) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `ml += addl__1;` (slot 23)
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_a1_2 := ev_loc_of_getElem? hL3 (x := 4534383727434) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_assignop_loc_at' (C := id) rfl hL3 (x := 5462) (by decide) rfl rfl rfl rfl rfl
          hev_a1_2 (sem_u64_add ge.genvCenv m3) rfl fun m4 hL4 hst4 => ?_
        have hlink4 := local_store_link hst4
        have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
        have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
        have hnext4 : m₀.nextblock + 44 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
        have hConsts4 : Lz4Consts m4 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
        have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
        have hHist4 : BytesIn m4 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
        have hW4 : Mem.rangePerm m4 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `if ((ml > -1 - 16) != 0) goto _output_error;` -> false!
        have hml_sum_small : ml0 + addl < rvlErrorVal - 16 := by
          have hsz := (hsrc_valid hsrcPos).1
          rw [hrvl_len] at hcle
          unfold rvlErrorVal; omega
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_ml4 := ev_loc_of_getElem? hL4 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_16_4 : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
              (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17)
            (.Vint (Wrd.repr 32 16)) :=
          ev_binop (.esr_val _ _)
            (ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl) rfl
        have hev_max16 : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
              (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
                (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                  (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17) T8)
            (.Vlong (Wrd.repr 64 ((rvlErrorVal - 16 : Nat) : Int))) :=
          ev_binop (ev_cast (ev_unop (.esr_val _ _) rfl) rfl) hev_16_4
            (sem_u64_sub_neg1 ge.genvCenv (k := 16) (by decide) m4)
        have hev_ovf : Cstrategy.EvalSimpleRvalue ge e m4
            (.Ebinop .One (.Ebinop .Ogt (.Evalof (.Evar 5462 T8) T8)
              (.Ebinop .Osub (.Ecast (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T8)
                (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 4)) T17)
                  (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 2)) T17)
                    (.Eval (.Vint (Wrd.repr 32 8)) T17) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T17) T8) T17)
              (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
            (.Vint (Wrd.repr 32 0)) := by
          have hgt := semGt_u64 ge.genvCenv (a := ml0 + addl) (b := rvlErrorVal - 16)
            (by unfold rvlErrorVal at hml_sum_small; omega)
            (by unfold rvlErrorVal; omega) m4
          have hf : decide (rvlErrorVal - 16 < ml0 + addl) = false := by simp; omega
          rw [hf] at hgt
          exact ev_binop (ev_binop hev_ml4 hev_max16 hgt) (.esr_val _ _) rfl
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ovf) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        -- `ml += 4;` (slot 23)
        let mlFull := ml0 + addl + 4
        have hmlFull_bound : mlFull + 12 < 2 ^ 64 := by unfold rvlErrorVal at hml_sum_small; omega
        refine wp_det det_seq (wp_det det_do ?_)
        have hml_add4 : semBinaryOperation ge.genvCenv .Oadd
            (.Vlong (Wrd.repr 64 (ml0 + addl))) T8 (.Vint (Wrd.repr 32 4)) T17 m4 =
            some (.Vlong (Wrd.repr 64 mlFull)) :=
          semAdd_u64_i32 ge.genvCenv (a := ml0 + addl) (k := 4) (by omega) (by omega) m4
        refine wp_assignop_loc_at' (C := id) rfl hL4 (x := 5462) (by decide) rfl rfl rfl rfl rfl
          (.esr_val _ _) hml_add4 rfl fun m5 hL5_raw hst5 => ?_
        have hlink5 := local_store_link hst5
        have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
        have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 hlink5
        have hnext5 : m₀.nextblock + 44 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
        have hConsts5 : Lz4Consts m5 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
        have hSrc5 : BytesIn m5 x.bSrc x.srcOff x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
        have hHist5 : BytesIn m5 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
        have hW5 : Mem.rangePerm m5 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
        have hL5 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
            ((frame64k x
              (some (x.srcOff + (ipAfterOff + consumed))) (some iendCur)
              (some opCur) (some oendCur)
              none none none none
              (some matchCur) (some offset) (some mlFull) (some fastOend)).set
              28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
          refine loc_weaken_vals hL5_raw rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
            21 | 22 | 23 | 26 | 28 => exact hv
          | 17 | 18 | 19 | 20 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 |
            39 | 40 | 41 | 42 | 43 => cases hv
          | _ + 44 => cases hv
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- Build `Lz4SeqStep` once (used by both `goto safe_match_copy` and `fastMatchCopy_triple`!)
        have hdecML : DecodeLen x.srcBytes ml0 ipAfterOff (mlFull - 4) (ipAfterOff + consumed) := by
          unfold DecodeLen
          simp only [hml15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
          exact ⟨addl, consumed, readVarLenSpec_of_take hrvl_spec, by omega, rfl⟩
        have hStep5 : Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid (ipAfterOff + consumed)
            (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset mlFull) :=
          ⟨tok, ll, ipAfterLL, b0, b1, mlFull, ipAfterOff + consumed,
            hip_lt, htok_eq, hdecLL, by omega, hb0_eq, hb1_eq, hdecML, by omega, by omega,
            by simp only [List.length_append, hpre_len]; omega, rfl, rfl⟩
        -- Shared `goto safe_match_copy` proof
        have hgoto_smc :
            Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
              (.State fn_LZ4_decompress_generic (.Sgoto lblSafeMatchCopy)
                (.Kseq (dropSeq 14 sFastLoopBody) k) e m5) := by
          have hL5_smc : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
              (frame64k x
                (some (x.srcOff + (ipAfterOff + consumed))) (some iendCur)
                (some opCur) (some oendCur)
                none none none none
                (some matchCur) (some offset) (some mlFull) (some fastOend)) := by
            refine loc_weaken_vals hL5 rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
              21 | 22 | 23 | 26 => exact hv
            | 17 | 18 | 19 | 20 | 24 | 25 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
              37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
            | _ + 44 => cases hv
          exact wp_goto_lbl (lbl := lblSafeMatchCopy) (by simpa [callCont] using hk) hn hLbl
            findLabel_safeMatchCopy
            (by
              simp only [labelInv, show lblSafeMatchCopy ≠ lblSafeDecode by decide, ite_false, ite_true]
              exact ⟨rfl, hsrcPos, houtPos, hsrc18, hout64,
                ipBefore, ipAfterOff + consumed, mid, lits, offset, mlFull,
                hipML_lt, by omega, by omega, hmlFull_bound, hoff_lt,
                hSteps, hStep5, hHist5, hSrc5, hW5, hConsts5, hK5, hwf5, hnext5, hL5_smc⟩)
        -- `if ((op >= fastOend) || (ml >= (size_t)(fastOend - op))) goto safe_match_copy;`
        refine wp_det det_if ?_
        have hev_op5 := ev_loc_of_getElem? hL5 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_fo5 := ev_loc_of_getElem? hL5 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
        have hw_op5 : Mem.weakValidPointer m5 x.bDst opCur = true :=
          weakValid_of_rangePerm_le hW5 (by omega) (by omega) (by omega)
        have hw_fo5 : Mem.weakValidPointer m5 x.bDst fastOend = true :=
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
            have hsub := semSub_T3 ge.genvCenv m5 x.bDst fastOend opCur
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
            exact fastMatchCopy_triple S hS hC x e m₀ hValid0 hsrcPos houtPos hsrc18 hout64
              hipML_lt (by omega) (fun h => absurd hml15 h) (by omega) hoff_lt hSteps hStep5 hC_k
              hHist5 hSrc5 hW5 hConsts5 hK5 hwf5 hnext5 hL5 n hn
  | false =>
    have hml_lt15 : ml0 < 15 := by have : ml0 ≠ 15 := of_decide_eq_false hml_case; omega
    refine wp_det (det_val_if (b := false) rfl) ?_
    -- `ml += 4;` (slot 23)
    let mlFull := ml0 + 4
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
    have hnext2 : m₀.nextblock + 44 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
    have hConsts2 : Lz4Consts m2 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
    have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
    have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
      hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
    have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
    have hL2 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
        ((frame64k x
          (some (x.srcOff + ipAfterOff)) (some iendCur)
          (some opCur) (some oendCur)
          none none none none
          (some matchCur) (some offset) (some mlFull) (some fastOend)).set
          28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
      refine loc_weaken_vals hL2_raw rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
        21 | 22 | 23 | 26 | 28 => exact hv
      | 17 | 18 | 19 | 20 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 |
        39 | 40 | 41 | 42 | 43 => cases hv
      | _ + 44 => cases hv
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    have hdecML : DecodeLen x.srcBytes ml0 ipAfterOff (mlFull - 4) ipAfterOff := by
      unfold DecodeLen; simp [mlFull, hml_lt15]
    have hStep2 : Lz4SeqStep x.prefix64k x.srcBytes ipBefore mid ipAfterOff
        (mid ++ lits ++ applyMatch (x.prefix64k ++ mid ++ lits) offset mlFull) :=
      ⟨tok, ll, ipAfterLL, b0, b1, mlFull, ipAfterOff,
        hip_lt, htok_eq, hdecLL, by omega, hb0_eq, hb1_eq, hdecML, by omega, by omega,
        by simp only [List.length_append, hpre_len]; omega, rfl, rfl⟩
    -- `if ((op + ml >= fastOend) != 0) goto safe_match_copy;`
    refine wp_det det_if ?_
    have hev_op2 := ev_loc_of_getElem? hL2 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ml2 := ev_loc_of_getElem? hL2 (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_fo2 := ev_loc_of_getElem? hL2 (x := 340246008283791) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
    have hadd_opml : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 mlFull)) T8 m2 =
        some (.Vptr x.bDst (Ptrofs.repr (opCur + mlFull))) := by
      have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := mlFull) (by omega) m2
      have heq : (opCur : Int) + (mlFull : Int) = ((opCur + mlFull : Nat) : Int) := by omega
      rwa [heq] at h
    have hw_opml : Mem.weakValidPointer m2 x.bDst (opCur + mlFull) = true :=
      weakValid_of_rangePerm_le hW2 (by omega) (by omega) (by omega)
    have hw_fo2 : Mem.weakValidPointer m2 x.bDst fastOend = true :=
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
      have hL2_smc : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
          (frame64k x
            (some (x.srcOff + ipAfterOff)) (some iendCur)
            (some opCur) (some oendCur)
            none none none none
            (some matchCur) (some offset) (some mlFull) (some fastOend)) := by
        refine loc_weaken_vals hL2 rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
          21 | 22 | 23 | 26 => exact hv
        | 17 | 18 | 19 | 20 | 24 | 25 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
          37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
        | _ + 44 => cases hv
      exact wp_goto_lbl (lbl := lblSafeMatchCopy) (by simpa [callCont] using hk) hn hLbl
        findLabel_safeMatchCopy
        (by
          simp only [labelInv, show lblSafeMatchCopy ≠ lblSafeDecode by decide, ite_false, ite_true]
          exact ⟨rfl, hsrcPos, houtPos, hsrc18, hout64,
            ipBefore, ipAfterOff, mid, lits, offset, mlFull,
            hipOff_lt, by omega, by omega, by omega, hoff_lt,
            hSteps, hStep2, hHist2, hSrc2, hW2, hConsts2, hK2, hwf2, hnext2, hL2_smc⟩)
    · rw [show decide ((fastOend : Int) ≤ ((opCur + mlFull : Nat) : Int)) = false by simp; omega]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      exact fastMatchCopy_triple S hS hC x e m₀ hValid0 hsrcPos houtPos hsrc18 hout64
        hipOff_lt (by omega) (fun _ => rfl) (by omega) hoff_lt hSteps hStep2 hC_k
        hHist2 hSrc2 hW2 hConsts2 hK2 hwf2 hnext2 hL2 n hn

/-! ## Full fast-loop body (`sFastLoopBody`) and `while (1)` (`sFastWhile`) -/

set_option maxHeartbeats 800000 in
/-- `TripleG` for the entire 22-step fast-loop body `sFastLoopBody`. -/
theorem fastLoopBody_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hValid : Decompress64kValid m₀ x) :
    TripleG (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀)
      (FastLoopInv x e m₀) sFastLoopBody
      (FastLoopInv x e m₀) (SafeEntryInv x e m₀) (FastLoopInv x e m₀) := by
  intro k N hk hLbl hC_k t m hInv
  rcases hInv with ⟨rfl, hsrcPos, houtPos, hsrc18, hout64, ipRel, mid, hSeq, hip_lt, hmid64, hL⟩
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
  let opCur := x.dstOff + mid.length
  let iendCur := x.srcOff + x.srcBytes.length
  let oendCur := x.dstOff + outCap x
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
  have hnext1 : m₀.nextblock + 44 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 : Lz4Consts m1 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 : BytesIn m1 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
    hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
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
  have hnext2 : m₀.nextblock + 44 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 : Lz4Consts m2 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 : BytesIn m2 x.bSrc x.srcOff x.srcBytes := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
  have hHist2 : BytesIn m2 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
    hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
  have hW2 : Mem.rangePerm m2 x.bDst x.dstOff oendCur .Cur .Writable = true :=
    hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 4: `token = *ip++;` (slot 28, `1463371293`)
  refine wp_det det_seq ?_
  refine step_read_token rfl hL2 hwf2 hbSrc_lt hSrc2 hip_lt hsrcBound rfl
    (tokVar := 1463371293) (by decide) rfl rfl fun m3 m4 hst3 hst4 hL4 => ?_
  have hlink3 := local_store_link hst3
  have hlink4 := local_store_link hst4
  have hwf3 : Mem.Wf m3 := Mem.wf_store_of_success hwf2 hst3
  have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
  have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hlink3
  have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
  have hnext3 : m₀.nextblock + 44 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hnext4 : m₀.nextblock + 44 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts3 : Lz4Consts m3 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hConsts4 : Lz4Consts m4 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc3 : BytesIn m3 x.bSrc x.srcOff x.srcBytes := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hSrc4 : BytesIn m4 x.bSrc x.srcOff x.srcBytes := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist3 : BytesIn m3 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
    hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hHist4 : BytesIn m4 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
    hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW3 : Mem.rangePerm m3 x.bDst x.dstOff oendCur .Cur .Writable = true :=
    hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  have hW4 : Mem.rangePerm m4 x.bDst x.dstOff oendCur .Cur .Writable = true :=
    hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_skip_seq ?_
  -- Step 5: `ll = token >> 4;` (slot 29, `5461`)
  let tok := x.srcBytes[ipRel]'hip_lt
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
  have hnext5 : m₀.nextblock + 44 ≤ m5.nextblock := Nat.le_trans hnext4 hlink5.unch.nextblock
  have hConsts5 : Lz4Consts m5 :=
    consts_of_local_store hL.wf₀ hConsts0 hConsts4 (Nat.le_trans (Nat.le_add_right _ _) hnext4) hst5
  have hSrc5 : BytesIn m5 x.bSrc x.srcOff x.srcBytes := hlink5.bytesIn hwf4 hSrc4 fun _ _ _ => hbSrc_lt
  have hHist5 : BytesIn m5 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
    hlink5.bytesIn hwf4 hHist4 fun _ _ _ => hbDst_lt
  have hW5 : Mem.rangePerm m5 x.bDst x.dstOff oendCur .Cur .Writable = true :=
    hlink5.rangePerm hwf4 hW4 fun _ _ _ => trivial
  have hL5 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m5
      (((frame64k x
        (some (x.srcOff + ipAfterTok)) (some iendCur)
        (some opCur) (some oendCur)
        none none none none none none none (some fastOend)).set
        28 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
        29 (some (.Vlong (Wrd.repr 64 ll0)))) := by
    refine loc_weaken_vals hL5_raw rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
      26 | 28 | 29 => exact hv
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
      37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
    | _ + 44 => cases hv
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 6: `if (ip > iend - (16 + 1)) { ip--; break; }`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ip5 := ev_loc_of_getElem? hL5 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_iend5 := ev_loc_of_getElem? hL5 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_17 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
      (.Vint (Wrd.repr 32 17)) :=
    ev_binop (.esr_val _ _) (.esr_val _ _) rfl
  have hev_lim17 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendCur - 17 : Nat) : Int))) := by
    refine ev_binop hev_iend5 hev_17 ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := iendCur) (d := 17) ⟨by omega, by omega⟩ m5
    have heq : (iendCur : Int) - 17 = ((iendCur - 17 : Nat) : Int) := by omega
    rwa [heq] at h
  have hw_ip5 : Mem.weakValidPointer m5 x.bSrc (x.srcOff + ipAfterTok) = true :=
    weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega)
  have hw_lim17 : Mem.weakValidPointer m5 x.bSrc ((iendCur - 17 : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc5 (by omega) (by omega) (by omega)
  have hev_gt17 : Cstrategy.EvalSimpleRvalue ge e m5
      (.Ebinop .Ogt (.Evalof (.Evar 5714 T3) T3)
        (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
          (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 16)) T17) (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T3) T17)
      (Val.ofBool (decide (((iendCur - 17 : Nat) : Int) < ((x.srcOff + ipAfterTok : Nat) : Int)))) :=
    ev_binop hev_ip5 hev_lim17 (semGt_T3 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_ip5 hw_lim17)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt17) ?_
  by_cases hclose : iendCur - 17 < x.srcOff + ipAfterTok
  · -- Too close to input end: `ip--; break;` -> `SafeEntryInv`!
    rw [show decide (((iendCur - 17 : Nat) : Int) < ((x.srcOff + ipAfterTok : Nat) : Int)) = true by
      simp; omega]
    refine wp_det (det_val_if (b := true) rfl) ?_
    refine wp_det det_seq (wp_det det_do ?_)
    have hsub1 : semBinaryOperation ge.genvCenv .Osub
        (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterTok))) T3 (.Vint (Wrd.repr 32 1)) T17 m5 =
        some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipRel))) := by
      have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterTok : Nat) : Int))
        (d := 1) ⟨by omega, by omega⟩ m5
      have heq : ((x.srcOff + ipAfterTok : Nat) : Int) - 1 = ((x.srcOff + ipRel : Nat) : Int) := by omega
      rwa [heq] at h
    refine wp_incr_loc_at' (C := id) rfl hL5 (x := 5714) (by decide) rfl rfl rfl rfl rfl
      hsub1 rfl fun m6 hL6 hst6 => ?_
    have hlink6 := local_store_link hst6
    have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
    have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
    have hnext6 : m₀.nextblock + 44 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
    have hConsts6 : Lz4Consts m6 :=
      consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
    have hSrc6 : BytesIn m6 x.bSrc x.srcOff x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
    have hHist6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
      hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
    have hW6 : Mem.rangePerm m6 x.bDst x.dstOff oendCur .Cur .Writable = true :=
      hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_break_seq ?_))
    have hL_safe : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m6
        (frame64k x
          (some (x.srcOff + ipRel)) (some iendCur)
          (some opCur) (some oendCur)
          none none none none none none none none) := by
      refine loc_weaken_vals hL6 rfl fun i v hv => ?_
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact hv
      | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 |
        34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
      | _ + 44 => cases hv
    exact hC_k.brk E0 m6 ⟨rfl, hsrcPos, houtPos, ipRel, mid,
      ⟨by omega, hmid_le, hsteps, hHist6, hSrc6, hW6, hConsts6, hK6, hwf6, hnext6⟩,
      hip_lt, hL_safe⟩ n hn
  · -- At least 17 bytes remain after token (`ipAfterTok + 17 ≤ srcBytes.length`)!
    have hrem17 : ipAfterTok + 17 ≤ x.srcBytes.length := by omega
    rw [show decide (((iendCur - 17 : Nat) : Int) < ((x.srcOff + ipAfterTok : Nat) : Int)) = false by
      simp; omega]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Shared continuation after step 7 (literals copied) into steps 8..21 (`step_read_offset` -> `fastAfterOffset_triple`)!
    have hafter_lits :
        ∀ (m_ : Mem) (ll ipAfterLL : Nat),
          DecodeLen x.srcBytes ll0 ipAfterTok ll ipAfterLL →
          ipAfterLL + ll + 2 < x.srcBytes.length →
          (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length + 50 ≤ outCap x →
          BytesIn m_ x.bDst ((x.dstOff - 65535 : Nat) : Int)
            (x.prefix64k ++ mid ++ (x.srcBytes.drop ipAfterLL).take ll) →
          BytesIn m_ x.bSrc x.srcOff x.srcBytes →
          Mem.rangePerm m_ x.bDst x.dstOff oendCur .Cur .Writable = true →
          Lz4Consts m_ →
          PermsGe (fun _ _ => True) m₀ m_ →
          Mem.Wf m_ →
          m₀.nextblock + 44 ≤ m_.nextblock →
          Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_
            ((frame64k x
              (some (x.srcOff + (ipAfterLL + ll))) (some iendCur)
              (some (x.dstOff + (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length)) (some oendCur)
              none none none none none none none (some fastOend)).set
              28 (some (.Vint (Wrd.repr 32 tok.toNat)))) →
          Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
            (.State fn_LZ4_decompress_generic (dropSeq 8 sFastLoopBody) k e m_) := by
      intro m_ ll ipAfterLL hdecLL hipOff_lt hcur50 hHist_ hSrc_ hW_ hConsts_ hK_ hwf_ hnext_ hL_
      refine step_read_offset hS hC hValid0 hsrcPos houtPos hL_ hwf_ hK_ hnext_ hConsts_ hSrc_ hHist_ hW_
        (by omega) rfl (by omega) rfl rfl
        fun m_off hoff_lt hop64 hHist_o hSrc_o hW_o hConsts_o hK_o hwf_o hnext_o hL_o => ?_
      let b0 := x.srcBytes[ipAfterLL + ll]'(by omega)
      let b1 := x.srcBytes[ipAfterLL + ll + 1]'(by omega)
      have hL_o' : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m_off
          ((frame64k x
            (some (x.srcOff + (ipAfterLL + ll + 2))) (some iendCur)
            (some (x.dstOff + (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length)) (some oendCur)
            none none none none
            (some (x.dstOff + (mid ++ (x.srcBytes.drop ipAfterLL).take ll).length - readLE16Nat b0 b1))
            (some (readLE16Nat b0 b1)) none (some fastOend)).set
            28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
        refine loc_weaken_vals hL_o rfl fun i v hv => ?_
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
          21 | 22 | 26 | 28 => exact hv
        | 17 | 18 | 19 | 20 | 23 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 |
          39 | 40 | 41 | 42 | 43 => cases hv
        | _ + 44 => cases hv
      exact fastAfterOffset_triple S hS hC x e m₀ hValid0 hsrcPos houtPos hsrc18 hout64
        hip_lt (by rw [List.getElem?_eq_getElem hip_lt]) hdecLL hipOff_lt
        (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
        hcur50 hsteps hk hLbl hC_k hHist_o hSrc_o hW_o hConsts_o hK_o hwf_o hnext_o hL_o' n hn
    -- Step 7: `if (ll == 15) { ... } else { LZ4_memcpy(op, ip, 16); ip += ll; op += ll; }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_ll5 := ev_loc_of_getElem? hL5 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
    have hev_15 : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
        (.Vint (Wrd.repr 32 15)) :=
      ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
        (.esr_val _ _) rfl
    have hev_ll_eq15 : Cstrategy.EvalSimpleRvalue ge e m5
        (.Ebinop .Oeq (.Evalof (.Evar 5461 T8) T8)
          (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
            (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T17)
        (Val.ofBool (decide (ll0 = 15))) :=
      ev_binop hev_ll5 hev_15 (sem_u64_eq_u32 ge.genvCenv (a := ll0) (u := 15) (by omega) (by decide) m5)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ll_eq15) ?_
    cases hll_case : decide (ll0 = 15) with
    | false =>
      have hll_lt15 : ll0 < 15 := by have : ll0 ≠ 15 := of_decide_eq_false hll_case; omega
      refine wp_det (det_val_if (b := false) rfl) ?_
      -- `LZ4_memcpy(op, ip, 16); ip += ll; op += ll;`
      let copy16 := (x.srcBytes.drop ipAfterTok).take 16
      have hcopy16_len : copy16.length = 16 := by simp [copy16]; omega
      have hcopy16_in : BytesIn m5 x.bSrc ((x.srcOff + ipAfterTok : Nat) : Int) copy16 := by
        have hw := bytesIn_window hSrc5 ipAfterTok 16 (by omega)
        have hoff : (x.srcOff : Int) + (ipAfterTok : Int) = ((x.srcOff + ipAfterTok : Nat) : Int) := by omega
        rwa [hoff] at hw
      refine wp_det det_seq (wp_det det_do ?_)
      csp_call (memcpy_ok S hC)
      refine ⟨⟨x.bDst, opCur, x.bSrc, x.srcOff + ipAfterTok, copy16⟩, ?_, ?_⟩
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
        have hnext6 : m₀.nextblock + 44 ≤ m6.nextblock := Nat.le_trans hnext5 hmod6.unch.nextblock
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
        have hHistPrev6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
          hmod6.bytesIn hwf5 hHist5 fun i h1 h2 ⟨_, hlo, _⟩ => by
            simp only [List.length_append, hpre_len] at h2; omega
        let lits := (x.srcBytes.drop ipAfterTok).take ll0
        have hlits_len : lits.length = ll0 := by simp [lits]; omega
        have hlits_in6 : BytesIn m6 x.bDst opCur lits := by
          have htk := bytesIn_window hcop16 0 ll0 (by rw [hcopy16_len]; omega)
          have heq : (copy16.drop 0).take ll0 = lits := by
            simp only [List.drop_zero, copy16, lits, List.take_take, Nat.min_eq_left (by omega : ll0 ≤ 16)]
          rw [heq] at htk
          have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
          rwa [h0] at htk
        have hHist6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) := by
          simpa [List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev6 hlits_in6
        have hW6 : Mem.rangePerm m6 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hmod6.rangePerm hwf5 hW5 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `ip += ll;`
        refine wp_det det_seq (wp_det det_do ?_)
        have hev_ll6 := ev_loc_of_getElem? hL6 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_ip6 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterTok))) T3 (.Vlong (Wrd.repr 64 ll0)) T8 m6 =
            some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterTok + ll0)))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterTok : Nat) : Int))
            (u := ll0) (by omega) m6
          have heq : ((x.srcOff + ipAfterTok : Nat) : Int) + (ll0 : Int) =
              ((x.srcOff + (ipAfterTok + ll0) : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL6 (x := 5714) (by decide) rfl rfl rfl rfl rfl
          hev_ll6 hadd_ip6 rfl fun m7 hL7 hst7 => ?_
        have hlink7 := local_store_link hst7
        have hwf7 : Mem.Wf m7 := Mem.wf_store_of_success hwf6 hst7
        have hK7 : PermsGe (fun _ _ => True) m₀ m7 := pk_link hK6 hlink7
        have hnext7 : m₀.nextblock + 44 ≤ m7.nextblock := Nat.le_trans hnext6 hlink7.unch.nextblock
        have hConsts7 : Lz4Consts m7 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts6 (Nat.le_trans (Nat.le_add_right _ _) hnext6) hst7
        have hSrc7 : BytesIn m7 x.bSrc x.srcOff x.srcBytes := hlink7.bytesIn hwf6 hSrc6 fun _ _ _ => hbSrc_lt
        have hHist7 : BytesIn m7 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink7.bytesIn hwf6 hHist6 fun _ _ _ => hbDst_lt
        have hW7 : Mem.rangePerm m7 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        -- `op += ll;`
        refine wp_det det_do ?_
        have hev_ll7 := ev_loc_of_getElem? hL7 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
        have hadd_op7 : semBinaryOperation ge.genvCenv .Oadd
            (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll0)) T8 m7 =
            some (.Vptr x.bDst (Ptrofs.repr (opCur + ll0))) := by
          have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ll0) (by omega) m7
          have heq : (opCur : Int) + (ll0 : Int) = ((opCur + ll0 : Nat) : Int) := by omega
          rwa [heq] at h
        refine wp_assignop_loc_at' (C := id) rfl hL7 (x := 5720) (by decide) rfl rfl rfl rfl rfl
          hev_ll7 hadd_op7 rfl fun m8 hL8_raw hst8 => ?_
        have hlink8 := local_store_link hst8
        have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
        have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
        have hnext8 : m₀.nextblock + 44 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
        have hConsts8 : Lz4Consts m8 :=
          consts_of_local_store hL.wf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
        have hSrc8 : BytesIn m8 x.bSrc x.srcOff x.srcBytes := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
        have hHist8 : BytesIn m8 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
          hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
        have hW8 : Mem.rangePerm m8 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hlink8.rangePerm hwf7 hW7 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        have hop8_eq : opCur + ll0 = x.dstOff + (mid ++ lits).length := by
          simp [opCur, hlits_len]; omega
        have hL8 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m8
            ((frame64k x
              (some (x.srcOff + (ipAfterTok + ll0))) (some iendCur)
              (some (x.dstOff + (mid ++ lits).length)) (some oendCur)
              none none none none none none none (some fastOend)).set
              28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
          refine loc_weaken_vals hL8_raw rfl fun i v hv => ?_
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 |
            26 | 28 => exact hv
          | 13 =>
            have hv' : v = .Vptr x.bDst (Ptrofs.repr (opCur + ll0)) := by
              have := Option.some.inj (Option.some.inj hv); rw [← hop8_eq] at this; exact this.symm
            subst hv'; rfl
          | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 | 34 | 35 |
            36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
          | _ + 44 => cases hv
        have hdecLL : DecodeLen x.srcBytes ll0 ipAfterTok ll0 ipAfterTok := by
          unfold DecodeLen; simp [hll_lt15]
        exact hafter_lits m8 ll0 ipAfterTok hdecLL (by omega)
          (by rw [List.length_append, show ((x.srcBytes.drop ipAfterTok).take ll0).length = ll0 from hlits_len]; omega)
          hHist8 hSrc8 hW8 hConsts8 hK8 hwf8 hnext8 hL8
    | true =>
      have hll15 : ll0 = 15 := of_decide_eq_true hll_case
      refine wp_det (det_val_if (b := true) rfl) ?_
      -- 1. `tokenPos = ip - 1;` (slot 31, `406324696925725`)
      refine wp_det det_seq (wp_det det_do ?_)
      have hsub_tp : semBinaryOperation ge.genvCenv .Osub
          (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterTok))) T3 (.Vint (Wrd.repr 32 1)) T17 m5 =
          some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipRel))) := by
        have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterTok : Nat) : Int))
          (d := 1) ⟨by omega, by omega⟩ m5
        have heq : ((x.srcOff + ipAfterTok : Nat) : Int) - 1 = ((x.srcOff + ipRel : Nat) : Int) := by omega
        rwa [heq] at h
      refine wp_set_loc_at' (C := id) rfl hL5 (x := 406324696925725) (by decide) rfl rfl rfl rfl
        (ev_binop hev_ip5 (.esr_val _ _) hsub_tp) rfl rfl fun m6 hL6 hst6 => ?_
      have hlink6 := local_store_link hst6
      have hwf6 : Mem.Wf m6 := Mem.wf_store_of_success hwf5 hst6
      have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 hlink6
      have hnext6 : m₀.nextblock + 44 ≤ m6.nextblock := Nat.le_trans hnext5 hlink6.unch.nextblock
      have hConsts6 : Lz4Consts m6 :=
        consts_of_local_store hL.wf₀ hConsts0 hConsts5 (Nat.le_trans (Nat.le_add_right _ _) hnext5) hst6
      have hSrc6 : BytesIn m6 x.bSrc x.srcOff x.srcBytes := hlink6.bytesIn hwf5 hSrc5 fun _ _ _ => hbSrc_lt
      have hHist6 : BytesIn m6 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
        hlink6.bytesIn hwf5 hHist5 fun _ _ _ => hbDst_lt
      have hW6 : Mem.rangePerm m6 x.bDst x.dstOff oendCur .Cur .Writable = true :=
        hlink6.rangePerm hwf5 hW5 fun _ _ _ => trivial
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- 2. `addl = read_variable_length(&ip, iend - 15);` (slot 32, `22336330`)
      refine wp_det det_seq (wp_det det_do ?_)
      obtain ⟨hip_ld, hip_va⟩ := ip_cell_of_loc hL6 rfl
      let ilim := iendCur - 15
      let rvlSlice := (x.srcBytes.drop ipAfterTok).take (ilim - (x.srcOff + ipAfterTok))
      have hrvl_len : rvlSlice.length = ilim - (x.srcOff + ipAfterTok) := by
        simp only [rvlSlice, List.length_take, List.length_drop]; omega
      have hrvl_in : BytesIn m6 x.bSrc ((x.srcOff + ipAfterTok : Nat) : Int) rvlSlice := by
        have hw := bytesIn_window hSrc6 ipAfterTok (ilim - (x.srcOff + ipAfterTok)) (by omega)
        have hoff : (x.srcOff : Int) + (ipAfterTok : Int) = ((x.srcOff + ipAfterTok : Nat) : Int) := by omega
        rwa [hoff] at hw
      have hw_ip6 : Mem.weakValidPointer m6 x.bSrc (x.srcOff + ipAfterTok) = true :=
        weakValid_of_bytesIn hSrc6 (by omega) (by omega) (by omega)
      have hw_ilim6 : Mem.weakValidPointer m6 x.bSrc ilim = true :=
        weakValid_of_bytesIn hSrc6 (by omega) (by omega) (by omega)
      have hrvl_blk_ne : m₀.nextblock + 11 ≠ rvl_error_blk := by
        obtain ⟨_, _, hRvl_lt⟩ := hConsts0.blocks hL.wf₀; bomega
      have hrvl_src_ne : m₀.nextblock + 11 ≠ x.bSrc := by bomega
      have hrvl_bound : 255 * rvlSlice.length < rvlErrorVal := by
        rw [hrvl_len]; have hsz := (hsrc_valid hsrcPos).1; unfold rvlErrorVal; omega
      csp_call (read_variable_length_ok S hS)
      refine ⟨⟨m₀.nextblock + 11, 0, x.bSrc, x.srcOff + ipAfterTok, ilim, rvlSlice⟩, ?_, ?_⟩
      · spec_open
        refine ⟨?_, hip_ld, hip_va, hrvl_src_ne, hrvl_blk_ne, hConsts6.rvlErr, hrvl_in, hrvl_len,
          hw_ip6, hw_ilim6, by omega, by omega, by omega, hrvl_bound⟩
        dsimp only [ilim]
        have hidx11 : idx fn_LZ4_decompress_generic 5714 = 11 := rfl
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
        have hnext7 : m₀.nextblock + 44 ≤ m7.nextblock := Nat.le_trans hnext6 hmod7.unch.nextblock
        have hConsts7 : Lz4Consts m7 := by
          obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hConsts0.blocks hL.wf₀
          refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
          · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts6.inc32 i hi)
          · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) (hConsts6.dec64 i hi)
          · exact load_unchanged hmod7.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ ⟨hEq, _, _⟩ => by bomega) hConsts6.rvlErr
        have hSrc7 : BytesIn m7 x.bSrc x.srcOff x.srcBytes :=
          hmod7.bytesIn hwf6 hSrc6 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hHist7 : BytesIn m7 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
          hmod7.bytesIn hwf6 hHist6 fun _ _ _ ⟨hEq, _, _⟩ => by bomega
        have hW7 : Mem.rangePerm m7 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hmod7.rangePerm hwf6 hW6 fun _ _ _ => trivial
        cases hrvl_spec : readVarLenSpec rvlSlice with
        | none =>
          rw [hrvl_spec] at hres7
          rcases hres7 with ⟨rfl, hip_ld7⟩
          have hip_ld7' : Mem.load .Mptr m7 (m₀.nextblock + 11) 0 =
              some (.Vptr x.bSrc (Ptrofs.repr ((max (x.srcOff + ipAfterTok) ilim : Nat) : Int))) := by
            have h0 : ((0 : Nat) : Int) = 0 := rfl
            rw [h0] at hip_ld7
            have hm : max ((x.srcOff : Int) + (ipAfterTok : Int)) (ilim : Int) =
                ((max (x.srcOff + ipAfterTok) ilim : Nat) : Int) := by omega
            rw [← hm]; exact hip_ld7
          have hL7 := loc_of_rvl_ip hL6 hmod7 hip_ld7'
          refine wp_set_loc_at' (C := id) rfl hL7 (x := 22336330) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m8 hL8 hst8 => ?_
          have hlink8 := local_store_link hst8
          have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
          have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
          have hnext8 : m₀.nextblock + 44 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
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
          exact wp_goto_lbl (lbl := lblOutputError) (by simpa [callCont] using hk) hn hLbl
            findLabel_outputError
            (by
              simp only [labelInv, show lblOutputError ≠ lblSafeDecode by decide,
                show lblOutputError ≠ lblSafeMatchCopy by decide,
                show lblOutputError ≠ lblSafeMatchCopyBody by decide, ite_false, ite_true]
              exact ⟨rfl, _, hL8, rfl, hK8, hwf8, hnext8⟩)
        | some p =>
          rcases p with ⟨addl, consumed⟩
          rw [hrvl_spec] at hres7
          rcases hres7 with ⟨rfl, hip_ld7⟩
          obtain ⟨hc1, hcle, haddl_lt⟩ := readVarLenSpec_bounds hrvl_spec
          have hipLL_le : ipAfterTok + consumed ≤ x.srcBytes.length := by rw [hrvl_len] at hcle; omega
          have haddl_bound : addl < rvlErrorVal := by rw [hrvl_len] at hcle; omega
          let ll := ll0 + addl
          let ipAfterLL := ipAfterTok + consumed
          have hll_small : ll + 64 < 2 ^ 64 := by
            have hsz := (hsrc_valid hsrcPos).1; rw [hrvl_len] at hcle; omega
          have hip_ld7' : Mem.load .Mptr m7 (m₀.nextblock + 11) 0 =
              some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLL))) := by
            have h0 : ((0 : Nat) : Int) = 0 := rfl
            rw [h0] at hip_ld7
            simpa [ipAfterLL, Int.add_assoc] using hip_ld7
          have hL7 := loc_of_rvl_ip hL6 hmod7 hip_ld7'
          refine wp_set_loc_at' (C := id) rfl hL7 (x := 22336330) (by decide) rfl rfl rfl rfl
            (.esr_val _ _) rfl rfl fun m8 hL8 hst8 => ?_
          have hlink8 := local_store_link hst8
          have hwf8 : Mem.Wf m8 := Mem.wf_store_of_success hwf7 hst8
          have hK8 : PermsGe (fun _ _ => True) m₀ m8 := pk_link hK7 hlink8
          have hnext8 : m₀.nextblock + 44 ≤ m8.nextblock := Nat.le_trans hnext7 hlink8.unch.nextblock
          have hConsts8 : Lz4Consts m8 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts7 (Nat.le_trans (Nat.le_add_right _ _) hnext7) hst8
          have hSrc8 : BytesIn m8 x.bSrc x.srcOff x.srcBytes := hlink8.bytesIn hwf7 hSrc7 fun _ _ _ => hbSrc_lt
          have hHist8 : BytesIn m8 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
            hlink8.bytesIn hwf7 hHist7 fun _ _ _ => hbDst_lt
          have hW8 : Mem.rangePerm m8 x.bDst x.dstOff oendCur .Cur .Writable = true :=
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
          have hnext9 : m₀.nextblock + 44 ≤ m9.nextblock := Nat.le_trans hnext8 hlink9.unch.nextblock
          have hConsts9 : Lz4Consts m9 :=
            consts_of_local_store hL.wf₀ hConsts0 hConsts8 (Nat.le_trans (Nat.le_add_right _ _) hnext8) hst9
          have hSrc9 : BytesIn m9 x.bSrc x.srcOff x.srcBytes := hlink9.bytesIn hwf8 hSrc8 fun _ _ _ => hbSrc_lt
          have hHist9 : BytesIn m9 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
            hlink9.bytesIn hwf8 hHist8 fun _ _ _ => hbDst_lt
          have hW9 : Mem.rangePerm m9 x.bDst x.dstOff oendCur .Cur .Writable = true :=
            hlink9.rangePerm hwf8 hW8 fun _ _ _ => trivial
          have hL9 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m9
              ((((frame64k x
                (some (x.srcOff + ipAfterLL)) (some iendCur)
                (some opCur) (some oendCur)
                none none none none none none none (some fastOend)).set
                28 (some (.Vint (Wrd.repr 32 tok.toNat)))).set
                29 (some (.Vlong (Wrd.repr 64 ll)))).set
                31 (some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipRel))))) := by
            refine loc_weaken_vals hL9_raw rfl fun i v hv => ?_
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
              26 | 28 | 29 | 31 => exact hv
            | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 30 | 32 | 33 | 34 | 35 | 36 |
              37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
            | _ + 44 => cases hv
          refine wp_det det_val_do (wp_det det_skip_seq ?_)
          -- Shared `ip = tokenPos; break;` proof when too close to end for `wildCopy64`!
          have hbreak_tp :
              ∀ s_rest : Statement,
              Wp (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v) n E0
                (.State fn_LZ4_decompress_generic
                  (.Ssequence
                    (.Sdo (.Eassign (.Evar 5714 T3) (.Evalof (.Evar 406324696925725 T3) T3) T3))
                    .Sbreak)
                  (.Kseq s_rest (.Kseq (dropSeq 8 sFastLoopBody) k)) e m9) := by
            intro s_rest
            refine wp_det det_seq (wp_det det_do ?_)
            have hev_tp := ev_loc_of_getElem? hL9 (x := 406324696925725) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
            refine wp_set_loc_at' (C := id) rfl hL9 (x := 5714) (by decide) rfl rfl rfl rfl
              hev_tp rfl rfl fun m10 hL10 hst10 => ?_
            have hlink10 := local_store_link hst10
            have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9 hst10
            have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9 hlink10
            have hnext10 : m₀.nextblock + 44 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
            have hConsts10 : Lz4Consts m10 :=
              consts_of_local_store hL.wf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
            have hSrc10 : BytesIn m10 x.bSrc x.srcOff x.srcBytes := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
            have hHist10 : BytesIn m10 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
              hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
            have hW10 : Mem.rangePerm m10 x.bDst x.dstOff oendCur .Cur .Writable = true :=
              hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
            refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_break_seq (wp_det det_break_seq ?_)))
            have hL_safe : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m10
                (frame64k x
                  (some (x.srcOff + ipRel)) (some iendCur)
                  (some opCur) (some oendCur)
                  none none none none none none none none) := by
              refine loc_weaken_vals hL10 rfl fun i v hv => ?_
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact hv
              | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
                33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
              | _ + 44 => cases hv
            exact hC_k.brk E0 m10 ⟨rfl, hsrcPos, houtPos, ipRel, mid,
              ⟨by omega, hmid_le, hsteps, hHist10, hSrc10, hW10, hConsts10, hK10, hwf10, hnext10⟩,
              hip_lt, hL_safe⟩ n hn
          -- `if ((ll + 64 > (size_t)(oend - op)) || (ll + 64 > (size_t)(iend - ip))) { ip = tokenPos; break; }`
          refine wp_det det_seq (wp_det det_if ?_)
          let remOut := outCap x - mid.length
          let remIn := x.srcBytes.length - ipAfterLL
          have hremOut_eq : (oendCur : Int) - (opCur : Int) = (remOut : Int) := by omega
          have hremIn_eq : (iendCur : Int) - ((x.srcOff : Int) + (ipAfterLL : Int)) = (remIn : Int) := by omega
          have hev_ll9 := ev_loc_of_getElem? hL9 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_oend9 := ev_loc_of_getElem? hL9 (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_op9 := ev_loc_of_getElem? hL9 (x := 5720) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_iend9 := ev_loc_of_getElem? hL9 (x := 20280210) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_ip9 := ev_loc_of_getElem? hL9 (x := 5714) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
          have hev_remOut9 : Cstrategy.EvalSimpleRvalue ge e m9
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3) (.Evalof (.Evar 5720 T3) T3) T15) T8)
              (.Vlong (Wrd.repr 64 remOut)) := by
            have hsub := semSub_T3 ge.genvCenv m9 x.bDst oendCur opCur
            rw [hremOut_eq] at hsub; exact ev_cast (ev_binop hev_oend9 hev_op9 hsub) rfl
          have hev_remIn9 : Cstrategy.EvalSimpleRvalue ge e m9
              (.Ecast (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3) (.Evalof (.Evar 5714 T3) T3) T15) T8)
              (.Vlong (Wrd.repr 64 remIn)) := by
            have hsub := semSub_T3 ge.genvCenv m9 x.bSrc iendCur ((x.srcOff : Int) + (ipAfterLL : Int))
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
                  (.Vptr x.bDst (Ptrofs.repr opCur)) T3 (.Vlong (Wrd.repr 64 ll)) T8 m9 =
                  some (.Vptr x.bDst (Ptrofs.repr opAfterLit)) := by
                have h := semAdd_T3_u64 ge.genvCenv (b := x.bDst) (s := opCur) (u := ll) (by omega) m9
                have heq : (opCur : Int) + (ll : Int) = (opAfterLit : Int) := by omega
                rwa [heq] at h
              refine wp_set_loc_at' (C := id) rfl hL9 (x := 403020) (by decide) rfl rfl rfl rfl
                (ev_binop hev_op9 hev_ll9 hadd_cpy) rfl rfl fun m10 hL10 hst10 => ?_
              have hlink10 := local_store_link hst10
              have hwf10 : Mem.Wf m10 := Mem.wf_store_of_success hwf9 hst10
              have hK10 : PermsGe (fun _ _ => True) m₀ m10 := pk_link hK9 hlink10
              have hnext10 : m₀.nextblock + 44 ≤ m10.nextblock := Nat.le_trans hnext9 hlink10.unch.nextblock
              have hConsts10 : Lz4Consts m10 :=
                consts_of_local_store hL.wf₀ hConsts0 hConsts9 (Nat.le_trans (Nat.le_add_right _ _) hnext9) hst10
              have hSrc10 : BytesIn m10 x.bSrc x.srcOff x.srcBytes := hlink10.bytesIn hwf9 hSrc9 fun _ _ _ => hbSrc_lt
              have hHist10 : BytesIn m10 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
                hlink10.bytesIn hwf9 hHist9 fun _ _ _ => hbDst_lt
              have hW10 : Mem.rangePerm m10 x.bDst x.dstOff oendCur .Cur .Writable = true :=
                hlink10.rangePerm hwf9 hW9 fun _ _ _ => trivial
              refine wp_det det_val_do (wp_det det_skip_seq ?_)
              -- `LZ4_wildCopy64(op, ip, cpy);`
              let wcLen := wildCopyLen 64 opCur opAfterLit
              obtain ⟨hwc_ge, hwc_le⟩ := wildCopyLen_bounds 64 (by decide) opCur ll
              have hwc_ge' : ll ≤ wcLen := hwc_ge
              have hwc_le' : wcLen ≤ ll + 64 := hwc_le
              let wcBytes := (x.srcBytes.drop ipAfterLL).take wcLen
              have hwc_len : wcBytes.length = wcLen := by simp [wcBytes]; omega
              have hwc_in : BytesIn m10 x.bSrc ((x.srcOff + ipAfterLL : Nat) : Int) wcBytes := by
                have hw := bytesIn_window hSrc10 ipAfterLL wcLen (by omega)
                have hoff : (x.srcOff : Int) + (ipAfterLL : Int) = ((x.srcOff + ipAfterLL : Nat) : Int) := by omega
                rwa [hoff] at hw
              refine wp_det det_seq (wp_det det_do ?_)
              csp_call (LZ4_wildCopy64_disjoint_ok S hS hC)
              refine ⟨⟨x.bDst, opCur, x.bSrc, x.srcOff + ipAfterLL, opAfterLit, wcBytes⟩, ?_, ?_⟩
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
                have hnext11 : m₀.nextblock + 44 ≤ m11.nextblock := Nat.le_trans hnext10 hmod11.unch.nextblock
                have hL11 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m11 _ :=
                  (loc_modifies hL10 hmod11.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
                    fun b o h => by rcases h with h | ⟨hEq, hlo, hhi⟩; exact h; exact ⟨hEq, by omega, by omega⟩
                have hConsts11 : Lz4Consts m11 := consts_of_modif_dst hwf10 hConsts10 hmod11 hbInc hbDec hbRvl
                have hSrc11 : BytesIn m11 x.bSrc x.srcOff x.srcBytes :=
                  hmod11.bytesIn hwf10 hSrc10 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
                    rcases hdisj hsrcPos houtPos with hne | hle | hge
                    · exact hne hb
                    · omega
                    · omega
                have hHistPrev11 : BytesIn m11 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid) :=
                  hmod11.bytesIn hwf10 hHist10 fun i h1 h2 ⟨_, hlo, _⟩ => by
                    simp only [List.length_append, hpre_len] at h2; omega
                let lits := (x.srcBytes.drop ipAfterLL).take ll
                have hlits_len : lits.length = ll := by simp [lits]; omega
                have hlits_in11 : BytesIn m11 x.bDst opCur lits := by
                  have htk := bytesIn_window hcop_wc 0 ll (by rw [hwc_len]; omega)
                  have heq : (wcBytes.drop 0).take ll = lits := by
                    simp only [List.drop_zero, wcBytes, lits, List.take_take, Nat.min_eq_left hwc_ge']
                  rw [heq] at htk
                  have h0 : (opCur : Int) + ((0 : Nat) : Int) = (opCur : Int) := by omega
                  rwa [h0] at htk
                have hHist11 : BytesIn m11 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) := by
                  simpa [List.append_assoc] using bytesIn_prefix_extend h64 hpre_len hHistPrev11 hlits_in11
                have hW11 : Mem.rangePerm m11 x.bDst x.dstOff oendCur .Cur .Writable = true :=
                  hmod11.rangePerm hwf10 hW10 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `ip += ll;`
                refine wp_det det_seq (wp_det det_do ?_)
                have hev_ll11 := ev_loc_of_getElem? hL11 (x := 5461) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
                have hadd_ip11 : semBinaryOperation ge.genvCenv .Oadd
                    (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + ipAfterLL))) T3 (.Vlong (Wrd.repr 64 ll)) T8 m11 =
                    some (.Vptr x.bSrc (Ptrofs.repr (x.srcOff + (ipAfterLL + ll)))) := by
                  have h := semAdd_T3_u64 ge.genvCenv (b := x.bSrc) (s := ((x.srcOff + ipAfterLL : Nat) : Int))
                    (u := ll) (by omega) m11
                  have heq : ((x.srcOff + ipAfterLL : Nat) : Int) + (ll : Int) =
                      ((x.srcOff + (ipAfterLL + ll) : Nat) : Int) := by omega
                  rwa [heq] at h
                refine wp_assignop_loc_at' (C := id) rfl hL11 (x := 5714) (by decide) rfl rfl rfl rfl rfl
                  hev_ll11 hadd_ip11 rfl fun m12 hL12 hst12 => ?_
                have hlink12 := local_store_link hst12
                have hwf12 : Mem.Wf m12 := Mem.wf_store_of_success hwf11 hst12
                have hK12 : PermsGe (fun _ _ => True) m₀ m12 := pk_link hK11 hlink12
                have hnext12 : m₀.nextblock + 44 ≤ m12.nextblock := Nat.le_trans hnext11 hlink12.unch.nextblock
                have hConsts12 : Lz4Consts m12 :=
                  consts_of_local_store hL.wf₀ hConsts0 hConsts11 (Nat.le_trans (Nat.le_add_right _ _) hnext11) hst12
                have hSrc12 : BytesIn m12 x.bSrc x.srcOff x.srcBytes := hlink12.bytesIn hwf11 hSrc11 fun _ _ _ => hbSrc_lt
                have hHist12 : BytesIn m12 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
                  hlink12.bytesIn hwf11 hHist11 fun _ _ _ => hbDst_lt
                have hW12 : Mem.rangePerm m12 x.bDst x.dstOff oendCur .Cur .Writable = true :=
                  hlink12.rangePerm hwf11 hW11 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                -- `op = cpy;`
                refine wp_det det_do ?_
                have hev_cpy12 := ev_loc_of_getElem? hL12 (x := 403020) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
                refine wp_set_loc_at' (C := id) rfl hL12 (x := 5720) (by decide) rfl rfl rfl rfl
                  hev_cpy12 rfl rfl fun m13 hL13_raw hst13 => ?_
                have hlink13 := local_store_link hst13
                have hwf13 : Mem.Wf m13 := Mem.wf_store_of_success hwf12 hst13
                have hK13 : PermsGe (fun _ _ => True) m₀ m13 := pk_link hK12 hlink13
                have hnext13 : m₀.nextblock + 44 ≤ m13.nextblock := Nat.le_trans hnext12 hlink13.unch.nextblock
                have hConsts13 : Lz4Consts m13 :=
                  consts_of_local_store hL.wf₀ hConsts0 hConsts12 (Nat.le_trans (Nat.le_add_right _ _) hnext12) hst13
                have hSrc13 : BytesIn m13 x.bSrc x.srcOff x.srcBytes := hlink13.bytesIn hwf12 hSrc12 fun _ _ _ => hbSrc_lt
                have hHist13 : BytesIn m13 x.bDst ((x.dstOff - 65535 : Nat) : Int) (x.prefix64k ++ mid ++ lits) :=
                  hlink13.bytesIn hwf12 hHist12 fun _ _ _ => hbDst_lt
                have hW13 : Mem.rangePerm m13 x.bDst x.dstOff oendCur .Cur .Writable = true :=
                  hlink13.rangePerm hwf12 hW12 fun _ _ _ => trivial
                refine wp_det det_val_do (wp_det det_skip_seq ?_)
                have hop13_eq : opAfterLit = x.dstOff + (mid ++ lits).length := by
                  simp [opAfterLit, opCur, hlits_len]; omega
                have hL13 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m13
                    ((frame64k x
                      (some (x.srcOff + (ipAfterLL + ll))) (some iendCur)
                      (some (x.dstOff + (mid ++ lits).length)) (some oendCur)
                      none none none none none none none (some fastOend)).set
                      28 (some (.Vint (Wrd.repr 32 tok.toNat)))) := by
                  refine loc_weaken_vals hL13_raw rfl fun i v hv => ?_
                  match i with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 16 |
                    26 | 28 => exact hv
                  | 13 =>
                    have hv' : v = .Vptr x.bDst (Ptrofs.repr opAfterLit) := by
                      have := Option.some.inj (Option.some.inj hv); rw [← hop13_eq] at this; exact this.symm
                    subst hv'; rfl
                  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 27 | 29 | 30 | 31 | 32 | 33 |
                    34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 => cases hv
                  | _ + 44 => cases hv
                have hdecLL : DecodeLen x.srcBytes ll0 ipAfterTok ll ipAfterLL := by
                  unfold DecodeLen
                  simp only [hll15, show ¬ ((15 : Nat) < 15) by decide, ite_false]
                  exact ⟨addl, consumed, readVarLenSpec_of_take hrvl_spec, by omega, rfl⟩
                exact hafter_lits m13 ll ipAfterLL hdecLL (by omega)
                  (by rw [List.length_append, show ((x.srcBytes.drop ipAfterLL).take ll).length = ll from hlits_len]; omega)
                  hHist13 hSrc13 hW13 hConsts13 hK13 hwf13 hnext13 hL13

/-- `TripleG` for the fast-loop `while (1)` (`sFastWhile`), exiting to `SafeEntryInv` on `break`. -/
theorem fastWhile_triple (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : Decompress64kArgs) (e : CEnv) (m₀ : Mem)
    (hValid : Decompress64kValid m₀ x) :
    TripleG (ctx S hS) (fun t v m' => Decompress64kPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀)
      (FastLoopInv x e m₀) sFastWhile
      (SafeEntryInv x e m₀) (fun _ _ => False) (fun _ _ => False) := by
  refine tripleG_while
    (Qv := fun v t m => v = .Vint (Wrd.repr 32 1) ∧ FastLoopInv x e m₀ t m)
    (Pb := FastLoopInv x e m₀) ?_ ?_ (fastLoopBody_triple S hS hC x e m₀ hValid)
  · intro k n hk t m hI
    exact hk (.Vint (Wrd.repr 32 1)) t m ⟨rfl, hI⟩
  · rintro v t m ⟨rfl, hI⟩
    exact ⟨true, rfl, fun _ => hI, fun h => absurd h (by decide)⟩

end Decompress64k
end Lz4Proof
