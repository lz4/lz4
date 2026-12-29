import Lz4Proof.DecompressNoDict.State

/-!
# Error labels, `safe_match_copy`, `safe_match_copy_body`, and return epilogue (`noDict`)

Proves:
- `label_outputError_ok`: `_output_error:` returns `-1` and satisfies `DecompressNoDictPost`.
- `label_dstTooSmall_ok`: `_dst_too_small:` returns `-2` and satisfies `DecompressNoDictPost`.
- `safe_after_while_ok`: post-loop epilogue `return (int)(op - (BYTE*)dst)` from `SafeBreakInv`.
- `safeMatchBody_triple`: `TripleG` for `safe_match_copy_body:` via `Decompress64k.LZ4_decompress_copyMatchSafe_ok`
  instantiated with `dict = 0 (noDict)`, handling all 4 return statuses (`ok`, `done`, `offsetError`, `dstTooSmall`).
- `safeMatchCopy_kseq`: `safe_match_copy:` initializes `shortiend`/`shortoend`/`iendRvlLit`/
  `iendRvlMatch` and jumps to `safe_match_copy_body`.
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
  wp_mem_wf wp_mem_wf_ret loc_weaken_vals local_store_link consts_of_local_store
  CopyMatchSafeArgs copyMatchSafeSpec copyMatchSafeLen copyMatchSafeModif
  LZ4_decompress_copyMatchSafe_ok op_cell_of_loc)

/-! ## Local-frame update helpers for `frameNoDict` -/

theorem frameNoDict_none_ge24 (x : DecompressNoDictArgs) (ip iend op oend si so rl rm : Option Nat)
    {i : Nat} {v : Val} (hge : 24 ≤ i)
    (hv : (frameNoDict x ip iend op oend si so rl rm none none none)[i]? = some (some v)) :
    False := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    omega
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 =>
    cases hv
  | _ + 36 =>
    cases hv

theorem frameNoDict_none_ge22 (x : DecompressNoDictArgs) (ip iend op oend si so rl rm : Option Nat)
    {i : Nat} {v : Val} (hge : 22 ≤ i)
    (hv : (frameNoDict x ip iend op oend si so rl rm none none none)[i]? = some (some v)) :
    False := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
    omega
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 =>
    cases hv
  | _ + 36 =>
    cases hv

theorem loc_frameNoDict_set_op {ge : CGenv} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {x : DecompressNoDictArgs} {ip iend oldOp oend si so rl rm : Option Nat}
    {off ml fo : Option Nat} {newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m
      ((frameNoDict x ip iend oldOp oend si so rl rm off ml fo).set 13
        (some (.Vptr x.bDst (Ptrofs.repr newOp))))) :
    Loc ge fn_LZ4_decompress_generic e m₀ W m
      (frameNoDict x ip iend (some newOp) oend si so rl rm none none none) := by
  refine loc_weaken_vals hL rfl fun i v hv => ?_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
    exact hv
  | _ + 22 => exact False.elim (frameNoDict_none_ge22 _ _ _ _ _ _ _ _ _ (by omega) hv)

theorem loc_frameNoDict_set_status_op {ge : CGenv} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {x : DecompressNoDictArgs} {ip iend oldOp oend si so rl rm : Option Nat}
    {off ml fo : Option Nat} {stVal : Option Val} {newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ W m
      (((frameNoDict x ip iend oldOp oend si so rl rm off ml fo).set 13
        (some (.Vptr x.bDst (Ptrofs.repr newOp)))).set 35 stVal)) :
    Loc ge fn_LZ4_decompress_generic e m₀ W m
      (frameNoDict x ip iend (some newOp) oend si so rl rm none none none) := by
  refine loc_weaken_vals hL rfl fun i v hv => ?_
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
    exact hv
  | _ + 22 => exact False.elim (frameNoDict_none_ge22 _ _ _ _ _ _ _ _ _ (by omega) hv)

/-- Append freshly written output bytes `extra` at `dstOff + curOut.length` to
    `BytesIn m bDst (lowPrefixOff x) (prefixBytes ++ curOut)`. -/
theorem bytesIn_prefix_extend {m : Mem} {x : DecompressNoDictArgs} {curOut extra : List UInt8}
    (hpre_le : x.prefixBytes.length ≤ x.dstOff)
    (hcur : BytesIn m x.bDst (lowPrefixOff x) (x.prefixBytes ++ curOut))
    (hextra : BytesIn m x.bDst ((x.dstOff + curOut.length : Nat) : Int) extra) :
    BytesIn m x.bDst (lowPrefixOff x) (x.prefixBytes ++ (curOut ++ extra)) := by
  have heq : x.prefixBytes ++ (curOut ++ extra) = (x.prefixBytes ++ curOut) ++ extra := by
    simp [List.append_assoc]
  rw [heq]
  have hoff : (lowPrefixOff x : Int) + ((x.prefixBytes ++ curOut).length : Int) =
      ((x.dstOff + curOut.length : Nat) : Int) := by
    simp only [lowPrefixOff, List.length_append]; omega
  rw [← hoff] at hextra
  exact bytesIn_append hcur hextra

/-- Frame `Loc` across a `LZ4_decompress_copyMatchSafe` call modifying `(m₀.nextblock + 13, [0, 8))`
    and `(bDst, [opCur, dstOff + outCap x))`. -/
theorem loc_of_copyMatchSafe_op_noDict {e : CEnv} {m₀ m m1 : Mem} {x : DecompressNoDictArgs}
    {vs : List (Option Val)} {opCur newOp : Nat}
    (hL : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs)
    (hbDst_lt : x.bDst < m₀.nextblock)
    (hop_ge : x.dstOff ≤ opCur)
    (hmod : Modif (fun b o => rng (m₀.nextblock + 13) 0 8 b o ∨
      rng x.bDst opCur (x.dstOff + outCap x) b o) m m1)
    (hld1 : Mem.load .Mptr m1 (m₀.nextblock + 13) 0 =
      some (.Vptr x.bDst (Ptrofs.repr newOp))) :
    Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1
      (vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr newOp)))) := by
  have hlen : (vs.set 13 (some (.Vptr x.bDst (Ptrofs.repr newOp)))).length =
      (decls fn_LZ4_decompress_generic).length := by
    rw [List.length_set, hL.frame.len]
  have hnext1 : m₀.nextblock + (decls fn_LZ4_decompress_generic).length ≤ m1.nextblock :=
    Nat.le_trans hL.next hmod.unch.nextblock
  have hfr1 : Mem.UnchangedOn (fun b o => b < m₀.nextblock ∧ ¬ outFootprint x b o) m₀ m1 := by
    refine Mem.unchangedOn_trans hL.fr (Mem.unchangedOn_mono hmod.unch fun b o ⟨hb, hnot⟩ _ => ?_)
    rintro (⟨hEq, _, _⟩ | ⟨hEq, h1, h2⟩)
    · bomega
    · exact hnot ⟨hEq, by omega, h2⟩
  refine ⟨⟨hlen, fun i hi => ?_⟩, hfr1, hL.wf₀, hnext1, hL.ent⟩
  obtain ⟨hbk, hl⟩ := hL.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by
    have := hL.next; simp [Mem.validBlock]; bomega
  by_cases hi13 : i = 13
  · subst hi13
    refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    have hlt13 : 13 < vs.length := by rw [hL.frame.len]; exact hi
    rw [List.getElem?_set_self hlt13] at hw
    cases hw
    exact ⟨.Mptr, rfl, hld1⟩
  · have hP : ∀ o, ¬ (rng (m₀.nextblock + 13) 0 8 (m₀.nextblock + i) o ∨
        rng x.bDst opCur (x.dstOff + outCap x) (m₀.nextblock + i) o) := by
      intro o h
      rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact hi13 (by bomega)
      · bomega
    refine ⟨⟨hbk.pos, fun o h1 h2 => hmod.perm _ o _ _ trivial (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
    rw [List.getElem?_set_ne (fun h => hi13 h.symm)] at hw
    obtain ⟨ch, hcm, hld⟩ := hl w hw
    exact ⟨ch, hcm, load_unchanged hmod.unch hv (fun _ _ _ h => hP _ h) hld⟩

/-! ## Error labels: `_output_error` and `_dst_too_small` -/

theorem label_outputError_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) (N : Nat) :
    ∀ t m, ErrInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 33))
          (.Kseq (bodyTail 34) .Kstop) e m) := by
  rintro t m ⟨rfl, vs, hL, hinc, hK, hwf, hnext⟩ j _
  refine wp_det det_if ?_
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386)
    (by decide) rfl rfl rfl rfl rfl hinc
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
  refine wp_det det_seq (wp_det det_return_some ?_)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_unop (.esr_val _ _) rfl) ?_
  apply wp_ret_loc' hL rfl rfl
  intro m' hu' hu''
  exact ⟨rfl, ⟨-1, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL hK hu' hu''⟩

theorem label_dstTooSmall_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) (N : Nat) :
    ∀ t m, ErrInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 35))
          (.Kseq (bodyTail 36) .Kstop) e m) := by
  rintro t m ⟨rfl, vs, hL, hinc, hK, hwf, hnext⟩ j _
  refine wp_det det_if ?_
  have hev_inc := ev_loc_of_getElem? hL (x := 1808068370485178052319954386)
    (by decide) rfl rfl rfl rfl rfl hinc
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
  refine wp_det det_return_some ?_
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_unop (.esr_val _ _) rfl) ?_
  apply wp_ret_loc' hL rfl rfl
  intro m' hu' hu''
  exact ⟨rfl, ⟨-2, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL hK hu' hu''⟩

/-! ## Post-while epilogue: `assert(!incompleteInput); return (int)(op - (BYTE*)dst);` -/

theorem safe_after_while_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : DecompressNoDictValid m₀ x) (N : Nat) :
    ∀ t m, SafeBreakInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (bodyTail 28) .Kstop e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, out, hout_le, hdec, hout_in, hK, hwf, hnext, vs, hL, hdst, hop⟩ j _
  have hout_lt_231 : out.length < 2 ^ 31 := by
    have : outCap x < 2 ^ 31 := by
      unfold outCap; simp only [houtPos, ite_true]
      obtain ⟨_, _, _, _, _, _, _, hout_hi, _⟩ := hvalid
      omega
    omega
  refine wp_det det_seq (step_void_zero_stmt (wp_det det_skip_seq ?_))
  refine wp_det det_seq (wp_det det_return_some ?_)
  have hev_op := ev_loc_of_getElem? hL (x := 5720) (by decide) rfl rfl rfl rfl rfl hop
  have hev_dst := ev_loc_of_getElem? hL (x := 382733) (by decide) rfl rfl rfl rfl rfl hdst
  have hev_dst_c : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Evalof (.Evar 382733 T19) T19) T3)
      (.Vptr x.bDst (Ptrofs.repr (x.dstOff : Int))) :=
    ev_cast hev_dst rfl
  have hev_sub : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
        (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15)
      (.Vlong (Wrd.repr 64 (out.length : Int))) := by
    refine ev_binop hev_op hev_dst_c ?_
    have h := semSub_T3 ge.genvCenv m x.bDst ((x.dstOff + out.length : Nat) : Int) (x.dstOff : Int)
    have hd : ((x.dstOff + out.length : Nat) : Int) - (x.dstOff : Int) = (out.length : Int) := by omega
    rwa [hd] at h
  have hev_ret : Cstrategy.EvalSimpleRvalue ge e m
      (.Ecast (.Ebinop .Osub (.Evalof (.Evar 5720 T3) T3)
        (.Ecast (.Evalof (.Evar 382733 T19) T19) T3) T15) T17)
      (.Vint (Wrd.repr 32 (out.length : Int))) := by
    refine ev_cast hev_sub ?_
    change some (Val.Vint (castIntInt .I32 .Signed
      (Wrd.repr 32 (Wrd.unsigned (Wrd.repr 64 (out.length : Int)))))) =
      some (Val.Vint (Wrd.repr 32 (out.length : Int)))
    congr 2
    dsimp only [castIntInt]
    apply BitVec.eq_of_toNat_eq
    simp only [Wrd.repr, Wrd.unsigned, BitVec.toNat_ofInt]
    omega
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
  apply wp_ret_loc' hL rfl
    (show semCast (.Vint (Wrd.repr 32 (out.length : Int))) T17 T17 m =
      some (.Vint (Wrd.repr 32 (out.length : Int))) from rfl)
  intro m' hu' hu''
  have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL hK hu' hu''
  have hlink' := ret_link hwf hu''
  have hout_m' : BytesIn m' x.bDst x.dstOff out := by
    have hdst_lt : x.bDst < m₀.nextblock := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hout_v, _⟩ := hvalid
      exact (block_of_rangePerm hL.wf₀ (hout_v houtPos).1 (by omega)).2
    exact hlink'.bytesIn hwf hout_in fun _ _ _ => Or.inl hdst_lt
  refine ⟨rfl, ⟨(out.length : Int), by omega, by omega, rfl, fun _ => ?_⟩, hmodif⟩
  exact ⟨by omega, out, by simp, hdec, hout_m'⟩

/-! ## `safe_match_copy_body:` via `Decompress64k.LZ4_decompress_copyMatchSafe_ok` (`dict = 0`) -/

theorem safeMatchBody_k (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : DecompressNoDictValid m₀ x)
    (k : Cont) (N : Nat) (hk : callCont k = .Kstop)
    (_hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N)
    (hCont : Conts (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e k N
      (SafeLoopInv x e m₀) (SafeBreakInv x e m₀) (SafeLoopInv x e m₀)) :
    ∀ t m, SafeMatchBodyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic sSafeMatchStart k e m) := by
  intro t m hPre j hj
  rcases hPre with ⟨rfl, hsrcPos, houtPos,
    ipBefore, ipAfter, mid, lits, offset, ml, ip0, op0, lim,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt,
    hSteps, hStep, hHist, hSrc, hW, hConsts, hK, hwf, hnext, hip0_le, hL⟩
  obtain ⟨hConsts0, hbInc, hbDec, hbRvl, hsrc_lo, hsrc_hi, hout_lo, hout_hi,
    hpre_le, hpre0, hsrc_valid, hout_valid, hw_src0, hw_dst0, hw_low0, hdisj, hsrcOff_lt, hdstOff_lt⟩ := hvalid
  have hwf₀ := hL.wf₀
  mem_blocks hwf₀
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  have hbDst_lt : x.bDst < m₀.nextblock :=
    (block_of_rangePerm hL.wf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hdst_end_bound : x.dstOff + outCap x < 2 ^ 64 := by rw [hcap_eq]; exact (hout_valid houtPos).2
  let curOut := mid ++ lits
  have hcur_le' : curOut.length ≤ outCap x := hcur_le
  let opCur := x.dstOff + curOut.length
  let oendCur := x.dstOff + outCap x
  let lowOff := lowPrefixOff x
  have hlo_le_op : lowOff ≤ opCur := by dsimp only [opCur, lowOff, lowPrefixOff]; omega
  have hop_le_oend : opCur ≤ oendCur := by dsimp only [opCur, oendCur]; omega
  have hHist' : BytesIn m x.bDst lowOff (x.prefixBytes ++ curOut) := by
    simpa [curOut, lowOff, List.append_assoc] using hHist
  have hhist_len : (x.prefixBytes ++ curOut).length = opCur - lowOff := by
    rw [List.length_append]
    change x.prefixBytes.length + curOut.length = (x.dstOff + curOut.length) - (x.dstOff - x.prefixBytes.length)
    omega
  let prefSlice := (x.prefixBytes ++ curOut).drop ((x.prefixBytes ++ curOut).length - offset)
  obtain ⟨hop_ld, hop_va⟩ := op_cell_of_loc hL (bDst := x.bDst) (opOff := opCur) rfl
  have hW_op : Mem.rangePerm m x.bDst opCur oendCur .Cur .Writable = true :=
    rangePerm_sub hW (by omega) (by omega)
  have hw_op : Mem.weakValidPointer m x.bDst opCur = true :=
    weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
  have hw_oend : Mem.weakValidPointer m x.bDst oendCur = true :=
    weakValid_of_rangePerm_le hW (by omega) (by omega) (by omega)
  -- Step 1: `matchStatus = LZ4_decompress_copyMatchSafe(&op, oend, match, offset, ml, partialDecoding, dict, lowPrefix, dictEnd, dictSize, checkOffset);`
  refine wp_det det_seq (wp_det det_do ?_)
  let cmsArgs : CopyMatchSafeArgs :=
    { bOpPtr := m₀.nextblock + 13
      bDst := x.bDst
      op := opCur
      oend := oendCur
      lowPrefix := lowOff
      matchVal := .Vlong (Wrd.repr 64 0)
      offset := offset
      ml := ml
      partialDecode := x.partialDecode
      dict := 0
      checkOffset := 1
      pref := prefSlice }
  have hev_fn : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Evar 457374151340858217549787720228099387240334218514287 T48) T48)
      (.Vptr LZ4_decompress_copyMatchSafe_blk Ptrofs.zero) :=
    ev_ref (lv_global (hL.get_none (by decide)) symb_LZ4_decompress_copyMatchSafe) rfl rfl rfl
  have hev_aop : Cstrategy.EvalSimpleRvalue ge e m (.Eaddrof (.Evar 5720 T3) T37)
      (.Vptr (m₀.nextblock + 13) Ptrofs.zero) :=
    ev_addrof (lv_local (hL.get (by decide) rfl rfl))
  have hev_oend := ev_loc_of_getElem? hL (x := 20280216) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_m := ev_loc_of_getElem? hL (x := 1362219670) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_off := ev_loc_of_getElem? hL (x := 100100273112) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ml := ev_loc_of_getElem? hL (x := 5462) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_pd := ev_loc_of_getElem? hL (x := 1554462362287295468211122841) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_dict := ev_loc_of_getElem? hL (x := 24429709) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_low := ev_loc_of_getElem? hL (x := 27383283869156885) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_de := ev_loc_of_getElem? hL (x := 5316774511757) (ty := T3) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_ds := ev_loc_of_getElem? hL (x := 345473050526861) (ty := T8) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_chk := ev_loc_of_getElem? hL (x := 107481849862433072204) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_copyMatchSafe) (sp := copyMatchSafeSpec)
    (C := fun r => .Eassign (.Evar 106617419185039463062 T17) r T17) rfl rfl hev_fn
    (evl_cons hev_aop rfl (evl_cons hev_oend rfl (evl_cons hev_m rfl (evl_cons hev_off rfl
      (evl_cons hev_ml rfl (evl_cons hev_pd rfl (evl_cons hev_dict rfl (evl_cons hev_low rfl
        (evl_cons hev_de rfl (evl_cons hev_ds rfl (evl_cons hev_chk rfl evl_nil)))))))))))
    (findFunct_ptr fptr_LZ4_decompress_copyMatchSafe) rfl
    (LZ4_decompress_copyMatchSafe_ok S hS hC) ?_
  refine ⟨cmsArgs, ?_, ?_⟩
  · dsimp only [copyMatchSafeSpec]
    refine ⟨by simp only [cmsArgs, partialInt]; rfl, hConsts, hbInc, hbDec, hbRvl,
      by dsimp only [cmsArgs]; bomega, by dsimp only [cmsArgs]; bomega,
      by dsimp only [cmsArgs]; bomega, by dsimp only [cmsArgs]; bomega,
      Or.inl rfl, fun h => by dsimp only [cmsArgs] at h; omega,
      by dsimp only [cmsArgs]; exact hlo_le_op,
      by dsimp only [cmsArgs]; exact hop_le_oend,
      by dsimp only [cmsArgs, oendCur]; omega,
      hoff_lt, hml4, hml_bound, hop_ld, hop_va, fun hoff_le => ?_,
      hW_op, hw_op, hw_oend⟩
    dsimp only [cmsArgs] at hoff_le ⊢
    have hpref_len : prefSlice.length = offset := by
      simp only [prefSlice, List.length_drop, hhist_len]; omega
    have hpref_in : BytesIn m x.bDst ((opCur - offset : Nat) : Int) prefSlice := by
      have hw := bytesIn_window hHist' ((x.prefixBytes ++ curOut).length - offset) offset (by omega)
      have htake : ((x.prefixBytes ++ curOut).drop ((x.prefixBytes ++ curOut).length - offset)).take offset =
          prefSlice := by
        simp only [prefSlice]
        exact List.take_of_length_le (by simp [hhist_len]; omega)
      rw [htake] at hw
      have hoff : (lowOff : Int) + (((x.prefixBytes ++ curOut).length - offset : Nat) : Int) =
          ((opCur - offset : Nat) : Int) := by
        rw [hhist_len]
        have hlo_le : lowOff ≤ opCur := by dsimp only [opCur, lowOff, lowPrefixOff]; omega
        omega
      rwa [hoff] at hw
    have hw_match : Mem.weakValidPointer m x.bDst ((opCur - offset : Nat) : Int) = true := by
      by_cases h0 : offset = 0
      · subst h0; simpa using hw_op
      · have hlo_le : lowOff ≤ opCur := by dsimp only [opCur, lowOff, lowPrefixOff]; omega
        exact weakValid_of_bytesIn hHist' (by omega)
          (by rw [hhist_len]; omega) (by rw [hhist_len]; omega)
    exact ⟨hpref_len, hpref_in, hw_match⟩
  · intro t1 v1 m1 hpost1 _
    apply wp_mem_wf; intro hwf1
    dsimp only [copyMatchSafeSpec] at hpost1
    rcases hpost1 with ⟨rfl, hres1⟩
    dsimp only [cmsArgs] at hres1
    by_cases hoff_oob : opCur - lowOff < offset
    · -- Error: `LZ4_dec_offsetError` (`-1`)
      rw [ite_eq_left (⟨rfl, hoff_oob⟩ : (0 : Nat) = 0 ∧ opCur - lowOff < offset)] at hres1
      rcases hres1 with ⟨rfl, hmod1⟩
      have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
        (loc_modifies hL hmod1.unch (fun _ _ _ h => h.elim)).mono fun _ _ h => by
          rcases h with h | h; exact h; exact h.elim
      have hK1 := pk_link hK hmod1
      refine wp_set_loc_at' (C := id) rfl hL1 (x := 106617419185039463062)
        (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
      have hlink2 := local_store_link hst2
      have hK2 := pk_link hK1 hlink2
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_st2_raw := ev_loc_of_getElem? hL2 (x := 106617419185039463062) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      have hev_st2 : Cstrategy.EvalSimpleRvalue ge e m2
          (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 (-3))) := by
        simpa [Val.loadResult, castIntInt] using hev_st2_raw
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
        (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      refine wp_det det_seq (wp_det det_if ?_)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
        (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_inc2 := ev_loc_of_getElem? hL2 (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc2) ?_
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_st2 rfl) ?_
      apply wp_ret_loc' hL2 hk rfl
      intro m' hu' hu''
      exact ⟨rfl, ⟨-3, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL2 hK2 hu' hu''⟩
    · -- Offset is in-bounds: `offset ≤ (x.prefixBytes ++ curOut).length`
      have hoff_le : offset ≤ (x.prefixBytes ++ curOut).length := by omega
      have hStep_ok := hStep (by simpa [curOut, List.append_assoc] using hoff_le)
      rw [ite_eq_right (fun h : (0 : Nat) = 0 ∧ opCur - lowOff < offset => hoff_oob h.2)] at hres1
      by_cases hsmall : oendCur - opCur < ml + 5 ∧ x.partialDecode = false
      · -- Error: `LZ4_dec_dstTooSmall` (`-2`)
        rw [ite_eq_left hsmall] at hres1
        rcases hres1 with ⟨rfl, hmod1⟩
        have hL1 : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m1 _ :=
          (loc_modifies hL hmod1.unch (fun _ _ _ h => h.elim)).mono fun _ _ h => by
            rcases h with h | h; exact h; exact h.elim
        have hK1 := pk_link hK hmod1
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 106617419185039463062)
          (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hK2 := pk_link hK1 hlink2
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_st2_raw := ev_loc_of_getElem? hL2 (x := 106617419185039463062) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        have hev_st2 : Cstrategy.EvalSimpleRvalue ge e m2
            (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 (-2))) := by
          simpa [Val.loadResult, castIntInt] using hev_st2_raw
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
          (hev := ev_binop hev_st2 (.esr_val _ _) rfl) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
        refine wp_det det_seq (wp_det det_if ?_)
        have hev_inc2 := ev_loc_of_getElem? hL2 (x := 1808068370485178052319954386) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_inc2) ?_
        refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_return_some ?_))
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := ev_cast hev_st2 rfl) ?_
        apply wp_ret_loc' hL2 hk rfl
        intro m' hu' hu''
        exact ⟨rfl, ⟨-2, by omega, by omega, rfl, fun h => by omega⟩, ret_modif hL2 hK2 hu' hu''⟩
      · -- Success: match copied (`ml'` bytes)
        rw [ite_eq_right hsmall] at hres1
        rcases hres1 with ⟨rfl, hld_op1, hcop1, hmod1⟩
        let ml' := if oendCur - opCur < ml + 5 then min ml (oendCur - opCur) else ml
        have hml'_le : ml' ≤ oendCur - opCur := by
          dsimp only [ml']
          by_cases h5 : oendCur - opCur < ml + 5
          · simp only [h5, ↓reduceIte]; exact Nat.min_le_right _ _
          · simp only [h5, ↓reduceIte]; omega
        have hld_op1' : Mem.load .Mptr m1 (m₀.nextblock + 13) 0 =
            some (.Vptr x.bDst (Ptrofs.repr ((opCur + ml' : Nat) : Int))) := by
          simpa [copyMatchSafeLen, ml'] using hld_op1
        have hL1 := loc_of_copyMatchSafe_op_noDict hL hbDst_lt (by dsimp only [opCur]; omega) hmod1 hld_op1'
        have hK1 := pk_link hK hmod1
        have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hmod1.unch.nextblock
        have hmod1' : Modif (fun b o => rng (m₀.nextblock + 13) 0 8 b o ∨ rng x.bDst opCur oendCur b o) m m1 :=
          hmod1
        have hConsts1 : Lz4Consts m1 := by
          refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
          · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbInc hEq.symm)
              (hConsts.inc32 i hi)
          · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbDec hEq.symm)
              (hConsts.dec64 i hi)
          · exact load_unchanged hmod1'.unch (by simp [Mem.validBlock]; bomega)
              (fun _ _ _ h => by rcases h with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩; bomega; exact hbRvl hEq.symm)
              hConsts.rvlErr
        have hSrc1 : BytesIn m1 x.bSrc x.srcOff x.srcBytes :=
          hmod1'.bytesIn hwf hSrc fun o ho1 ho2 h => by
            rcases h with ⟨hEq, _, _⟩ | ⟨hEq, h1, h2⟩
            · bomega
            · rcases hdisj hsrcPos houtPos with hne | hle | hge
              · exact hne hEq
              · dsimp only [opCur] at h1; omega
              · dsimp only [oendCur] at h2; rw [hcap_eq] at h2; omega
        have hW1 : Mem.rangePerm m1 x.bDst x.dstOff oendCur .Cur .Writable = true :=
          hmod1'.rangePerm hwf hW (fun _ _ _ => trivial)
        have hHist_pre1 : BytesIn m1 x.bDst lowOff (x.prefixBytes ++ curOut) :=
          hmod1'.bytesIn hwf hHist' fun o ho1 ho2 h => by
            rcases h with ⟨hEq, _, _⟩ | ⟨_, h1, _⟩
            · bomega
            · rw [hhist_len] at ho2; dsimp only [opCur, lowOff, lowPrefixOff] at h1 ho2; omega
        have hmatchBytes_eq :
            (if offset = 0 then List.replicate ml' 0 else copyMatchOut prefSlice ml') =
              applyMatch (x.prefixBytes ++ curOut) offset ml' := by
          unfold applyMatch
          by_cases h0 : offset = 0
          · simp [h0]
          · simp [h0, prefSlice]
        have hcop1' : BytesIn m1 x.bDst opCur (applyMatch (x.prefixBytes ++ curOut) offset ml') := by
          simpa [copyMatchSafeLen, ml', hmatchBytes_eq] using hcop1
        have hHist1 : BytesIn m1 x.bDst lowOff
            (x.prefixBytes ++ (curOut ++ applyMatch (x.prefixBytes ++ curOut) offset ml')) :=
          bytesIn_prefix_extend hpre_le hHist_pre1 hcop1'
        -- Store `matchStatus` (slot 35)
        refine wp_set_loc_at' (C := id) rfl hL1 (x := 106617419185039463062)
          (by decide) rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        have hwf2 := Mem.wf_store_of_success hwf1 hst2
        have hK2 := pk_link hK1 hlink2
        have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
        have hConsts2 := consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
        have hSrc2 := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
        have hHist2 := hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
        have hW2 := hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
        refine wp_det det_val_do (wp_det det_skip_seq ?_)
        have hev_st2 := ev_loc_of_getElem? hL2 (x := 106617419185039463062) (ty := T17) (by decide) rfl rfl rfl rfl rfl rfl
        by_cases hdone : oendCur - opCur < ml + 12 ∧ opCur + ml' = oendCur
        · -- `matchStatus == 1` (`LZ4_dec_done`): partial decode filled output buffer -> `break`!
          have hpd_true : x.partialDecode = true := by
            cases hpd : x.partialDecode with
            | true => rfl
            | false =>
              have h5_not : ¬ (oendCur - opCur < ml + 5) := fun h5 => hsmall ⟨h5, hpd⟩
              have hml'_eq : ml' = ml := by simp [ml', h5_not]
              omega
          have hev_st2_1 : Cstrategy.EvalSimpleRvalue ge e m2
              (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 1)) := by
            have hcond : oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur := by
              simpa [copyMatchSafeLen, ml', cmsArgs] using hdone
            have h1 : (if oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur then (1 : Int) else 0) = 1 :=
              ite_eq_left hcond
            simpa [Val.loadResult, castIntInt, h1, cmsArgs] using hev_st2
          -- `if (matchStatus == 0) continue;` -> false
          refine wp_det det_seq (wp_det det_if ?_)
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
            (hev := ev_binop hev_st2_1 (.esr_val _ _) rfl) ?_
          refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
          -- `if (matchStatus == 1) break;` -> true!
          refine wp_det det_seq (wp_det det_if ?_)
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
            (hev := ev_binop hev_st2_1 (.esr_val _ _) rfl) ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          let outDone := curOut ++ applyMatch (x.prefixBytes ++ curOut) offset ml'
          have hml'_le_ml : ml' ≤ ml := by
            dsimp only [ml']; split
            · exact Nat.min_le_left _ _
            · exact Nat.le_refl _
          have houtDone_len : outDone.length = outCap x := by
            have : (applyMatch (x.prefixBytes ++ curOut) offset ml').length = ml' :=
              applyMatch_length hoff_le
            simp only [outDone, List.length_append, this]; dsimp only [opCur, oendCur] at hdone; omega
          have houtDone_in : BytesIn m2 x.bDst x.dstOff outDone := by
            have hw := bytesIn_window hHist2 x.prefixBytes.length outDone.length (by simp [outDone])
            have hdrop : ((x.prefixBytes ++ outDone).drop x.prefixBytes.length).take outDone.length = outDone := by
              rw [List.drop_left, List.take_length]
            rw [hdrop] at hw
            have hoff : (lowOff : Int) + (x.prefixBytes.length : Int) = (x.dstOff : Int) := by
              dsimp only [lowOff, lowPrefixOff]; omega
            rwa [hoff] at hw
          have hdec_done : DecodesSpec x outDone := by
            unfold DecodesSpec; simp only [hpd_true, ↓reduceIte]
            refine Or.inr ⟨ipBefore, mid, hSteps, Or.inr ⟨ipAfter,
              curOut ++ applyMatch (x.prefixBytes ++ curOut) offset ml, ?_, ?_, ?_⟩⟩
            · simpa [curOut, List.append_assoc] using hStep_ok
            · have : (applyMatch (x.prefixBytes ++ curOut) offset ml).length = ml :=
                applyMatch_length hoff_le
              simp only [List.length_append, this]; dsimp only [opCur, oendCur] at hdone; omega
            · rw [List.take_append]
              have hcur_take : curOut.take (outCap x) = curOut := List.take_of_length_le hcur_le
              have hrem : outCap x - curOut.length = ml' := by
                dsimp only [opCur, oendCur] at hdone; omega
              rw [hcur_take, hrem, applyMatch_take hoff_le hml'_le_ml]
          have hL_brk : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
              (frameNoDict x
                (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                (some (x.dstOff + outDone.length)) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none) := by
            have hop_eq : opCur + ml' = x.dstOff + outDone.length := by
              rw [houtDone_len]; exact hdone.2
            rw [hop_eq] at hL2
            exact loc_frameNoDict_set_status_op hL2
          have hbrk : SafeBreakInv x e m₀ E0 m2 :=
            ⟨rfl, hsrcPos, houtPos, outDone, by omega, hdec_done, houtDone_in,
              hK2, hwf2, hnext2, _, hL_brk, rfl, rfl⟩
          exact wp_det det_break_seq (hCont.brk E0 m2 hbrk j hj)
        · -- `matchStatus == 0` (`LZ4_dec_ok`): `continue`!
          have hml'_eq : ml' = ml := by
            dsimp only [ml']
            by_cases h5 : oendCur - opCur < ml + 5
            · simp only [h5, ↓reduceIte]
              by_cases hle : ml ≤ oendCur - opCur
              · exact Nat.min_eq_left hle
              · exfalso
                apply hdone
                refine ⟨by omega, ?_⟩
                dsimp only [ml']
                simp only [h5, ↓reduceIte, Nat.min_eq_right (by omega : oendCur - opCur ≤ ml)]
                omega
            · simp only [h5, ↓reduceIte]
          have hev_st2_0 : Cstrategy.EvalSimpleRvalue ge e m2
              (.Evalof (.Evar 106617419185039463062 T17) T17) (.Vint (Wrd.repr 32 0)) := by
            have hcond : ¬ (oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur) := by
              simpa [copyMatchSafeLen, ml', cmsArgs] using hdone
            have h0 : (if oendCur - opCur < ml + 12 ∧ opCur + copyMatchSafeLen cmsArgs = oendCur then (1 : Int) else 0) = 0 :=
              ite_eq_right hcond
            simpa [Val.loadResult, castIntInt, h0, cmsArgs] using hev_st2
          -- `if (matchStatus == 0) continue;` -> true!
          refine wp_det det_seq (wp_det det_if ?_)
          refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
            (hev := ev_binop hev_st2_0 (.esr_val _ _) rfl) ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          let newOut := curOut ++ applyMatch (x.prefixBytes ++ curOut) offset ml
          have hnewOut_len : newOut.length = curOut.length + ml := by
            have : (applyMatch (x.prefixBytes ++ curOut) offset ml).length = ml :=
              applyMatch_length hoff_le
            simp [newOut, this]
          have hSteps' : Lz4Steps x.prefixBytes x.srcBytes 0 [] ipAfter newOut := by
            refine Lz4Steps.step hSteps ?_
            simpa [newOut, curOut, List.append_assoc] using hStep_ok
          have hL_next : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m2
              (frameNoDict x
                (some (x.srcOff + ipAfter)) (some (x.srcOff + x.srcBytes.length))
                (some (x.dstOff + newOut.length)) (some oendCur)
                (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
                none none none) := by
            have hop_eq : opCur + ml' = x.dstOff + newOut.length := by
              dsimp only [opCur]; omega
            rw [hop_eq] at hL2
            exact loc_frameNoDict_set_status_op hL2
          have hHist2' : BytesIn m2 x.bDst lowOff (x.prefixBytes ++ newOut) := by
            simpa [newOut, hml'_eq] using hHist2
          have hloop : SafeLoopInv x e m₀ E0 m2 :=
            ⟨rfl, hsrcPos, houtPos, ipAfter, newOut, ip0, op0, lim,
              ⟨by omega, by omega, hSteps', hHist2', hSrc2, hW2, hConsts2, hK2, hwf2, hnext2⟩,
              hip_lt, hip0_le, hL_next⟩
          exact wp_det det_continue_seq (hCont.cont E0 m2 hloop j hj)

/-! ## `safe_match_copy:` (fast-loop handoff) -/

theorem safeMatchCopy_kseq (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem)
    (hvalid : DecompressNoDictValid m₀ x) (N : Nat)
    (hLbl : LabelsBelow (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v)
      fn_LZ4_decompress_generic e (labelInv x e m₀) N) :
    ∀ t m, SafeMatchCopyInv x e m₀ t m →
      WpA (ctx S hS) (fun t v m' => DecompressNoDictPost x m₀ m' t v) N t
        (.State fn_LZ4_decompress_generic (unlabel (bodyStep 18)) (.Kseq (bodyTail 19) .Kstop) e m) := by
  rintro t m ⟨rfl, hsrcPos, houtPos, hsrc23, hout64,
    ipBefore, ipAfter, mid, lits, offset, ml, fo,
    hip_lt, hcur_le, hml4, hml_bound, hoff_lt, hoff_le,
    hSteps, hStep, hHist, hSrc, hW, hConsts, hK, hwf, hnext, hL⟩ j hj
  obtain ⟨hConsts0, _, _, _, _, _, _, _, _, _, hsrc_valid, hout_valid, _⟩ := hvalid
  have hbDst_lt : x.bDst < m₀.nextblock :=
    (block_of_rangePerm hL.wf₀ (hout_valid houtPos).1 (by omega)).2
  have hbSrc_lt : x.bSrc < m₀.nextblock := by
    obtain ⟨_, hbytes, _⟩ := hsrc_valid hsrcPos
    exact (block_of_bytesIn hL.wf₀ hbytes (by omega)).2
  have hcap_eq : outCap x = x.outputSize.toNat := by unfold outCap; simp [houtPos]
  let iendOff := x.srcOff + x.srcBytes.length
  let oendOff := x.dstOff + outCap x
  let opCur := x.dstOff + (mid ++ lits).length
  -- Step 18: `shortiend = (iend - 14) - 2;`
  refine wp_det det_do ?_
  have hev_iend0 := ev_loc_of_getElem? hL (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_si : Cstrategy.EvalSimpleRvalue ge e m
      (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 2)) T17) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 16 : Nat) : Int))) := by
    refine ev_binop (ev_binop hev_iend0 (.esr_val _ _)
      (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m)) (.esr_val _ _) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := (iendOff : Int) - 14) (d := 2)
      ⟨by omega, by omega⟩ m
    have heq : (iendOff : Int) - 14 - 2 = ((iendOff - 16 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL (x := 21775710170219612) (by decide) rfl rfl rfl rfl
    hev_si rfl rfl fun m1 hL1 hst1 => ?_
  have hlink1 := local_store_link hst1
  have hwf1 := Mem.wf_store_of_success hwf hst1
  have hK1 := pk_link hK hlink1
  have hnext1 : m₀.nextblock + 36 ≤ m1.nextblock := Nat.le_trans hnext hlink1.unch.nextblock
  have hConsts1 := consts_of_local_store hL.wf₀ hConsts0 hConsts (Nat.le_trans (Nat.le_add_right _ _) hnext) hst1
  have hSrc1 := hlink1.bytesIn hwf hSrc fun _ _ _ => hbSrc_lt
  have hHist1 := hlink1.bytesIn hwf hHist fun _ _ _ => hbDst_lt
  have hW1 := hlink1.rangePerm hwf hW fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 19: `shortoend = (oend - 14) - 18;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_oend1 := ev_loc_of_getElem? hL1 (x := 20280216) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_so : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Osub (.Ebinop .Osub (.Evalof (.Evar 20280216 T3) T3)
        (.Eval (.Vint (Wrd.repr 32 14)) T17) T3) (.Eval (.Vint (Wrd.repr 32 18)) T17) T3)
      (.Vptr x.bDst (Ptrofs.repr ((oendOff - 32 : Nat) : Int))) := by
    refine ev_binop (ev_binop hev_oend1 (.esr_val _ _)
      (semSub_T3_int ge.genvCenv ⟨by omega, by omega⟩ m1)) (.esr_val _ _) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bDst) (s := (oendOff : Int) - 14) (d := 18)
      ⟨by omega, by omega⟩ m1
    have heq : (oendOff : Int) - 14 - 18 = ((oendOff - 32 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL1 (x := 21775716612670556) (by decide) rfl rfl rfl rfl
    hev_so rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hwf2 := Mem.wf_store_of_success hwf1 hst2
  have hK2 := pk_link hK1 hlink2
  have hnext2 : m₀.nextblock + 36 ≤ m2.nextblock := Nat.le_trans hnext1 hlink2.unch.nextblock
  have hConsts2 := consts_of_local_store hL.wf₀ hConsts0 hConsts1 (Nat.le_trans (Nat.le_add_right _ _) hnext1) hst2
  have hSrc2 := hlink2.bytesIn hwf1 hSrc1 fun _ _ _ => hbSrc_lt
  have hHist2 := hlink2.bytesIn hwf1 hHist1 fun _ _ _ => hbDst_lt
  have hW2 := hlink2.rangePerm hwf1 hW1 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 20: `iendRvlLit = iend - 15;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_iend2 := ev_loc_of_getElem? hL2 (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_15 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
        (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T0)
      (.Vint (Wrd.repr 32 15)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_rl : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Ebinop .Osub (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0)
          (.Ebinop .Osub (.Eval (.Vint (Wrd.repr 32 8)) T17) (.Eval (.Vint (Wrd.repr 32 4)) T17) T17) T0)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T0) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 15 : Nat) : Int))) := by
    refine ev_binop hev_iend2 hev_15 ?_
    have h := semSub_T3_uint ge.genvCenv (b := x.bSrc) (s := iendOff) (u := 15) (by omega) m2
    have heq : (iendOff : Int) - ((15 : Nat) : Int) = ((iendOff - 15 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL2 (x := 1680613796436341650) (by decide) rfl rfl rfl rfl
    hev_rl rfl rfl fun m3 hL3 hst3 => ?_
  have hlink3 := local_store_link hst3
  have hwf3 := Mem.wf_store_of_success hwf2 hst3
  have hK3 := pk_link hK2 hlink3
  have hnext3 : m₀.nextblock + 36 ≤ m3.nextblock := Nat.le_trans hnext2 hlink3.unch.nextblock
  have hConsts3 := consts_of_local_store hL.wf₀ hConsts0 hConsts2 (Nat.le_trans (Nat.le_add_right _ _) hnext2) hst3
  have hSrc3 := hlink3.bytesIn hwf2 hSrc2 fun _ _ _ => hbSrc_lt
  have hHist3 := hlink3.bytesIn hwf2 hHist2 fun _ _ _ => hbDst_lt
  have hW3 := hlink3.rangePerm hwf2 hW2 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 21: `iendRvlMatch = iend - (1 + 5);`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_iend3 := ev_loc_of_getElem? hL3 (x := 20280210) (by decide) rfl rfl rfl rfl rfl rfl
  have hev_rm : Cstrategy.EvalSimpleRvalue ge e m3
      (.Ebinop .Osub (.Evalof (.Evar 20280210 T3) T3)
        (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 1)) T17) (.Eval (.Vint (Wrd.repr 32 5)) T17) T17) T3)
      (.Vptr x.bSrc (Ptrofs.repr ((iendOff - 6 : Nat) : Int))) := by
    refine ev_binop hev_iend3 (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) ?_
    have h := semSub_T3_int ge.genvCenv (b := x.bSrc) (s := iendOff) (d := 6) ⟨by omega, by omega⟩ m3
    have heq : (iendOff : Int) - 6 = ((iendOff - 6 : Nat) : Int) := by omega
    rwa [heq] at h
  refine wp_set_loc_at' (C := id) rfl hL3 (x := 5991105582827239207826) (by decide) rfl rfl rfl rfl
    hev_rm rfl rfl fun m4 hL4 hst4 => ?_
  have hlink4 := local_store_link hst4
  have hwf4 := Mem.wf_store_of_success hwf3 hst4
  have hK4 := pk_link hK3 hlink4
  have hnext4 : m₀.nextblock + 36 ≤ m4.nextblock := Nat.le_trans hnext3 hlink4.unch.nextblock
  have hConsts4 := consts_of_local_store hL.wf₀ hConsts0 hConsts3 (Nat.le_trans (Nat.le_add_right _ _) hnext3) hst4
  have hSrc4 := hlink4.bytesIn hwf3 hSrc3 fun _ _ _ => hbSrc_lt
  have hHist4 := hlink4.bytesIn hwf3 hHist3 fun _ _ _ => hbDst_lt
  have hW4 := hlink4.rangePerm hwf3 hW3 fun _ _ _ => trivial
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 22: `goto safe_match_copy_body;`
  refine wp_det det_seq ?_
  let lim : SafeLimits x x.srcOff x.dstOff :=
    { si := iendOff - 16
      so := oendOff - 32
      rl := iendOff - 15
      rm := iendOff - 6
      hsi_lo := by omega
      hsi_hi := by omega
      hsi_safe := fun ip _ hip => ⟨by omega, by omega⟩
      hso_lo := by omega
      hso_hi := by omega
      hrl_lo := by omega
      hrl_hi := by omega
      hrl_eq := Or.inl (by omega)
      hrm_lo := by omega
      hrm_hi := by omega
      hrm_eq := Or.inl (by omega) }
  have hL_target : Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m4
      (frameNoDict x
        (some (x.srcOff + ipAfter)) (some iendOff)
        (some opCur) (some oendOff)
        (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
        (some offset) (some ml) none) := by
    refine loc_weaken_vals hL4 rfl fun i v hv => ?_
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => exact hv
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 => exact hv
    | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => cases hv
    | _ + 36 => cases hv
  exact wp_goto_lbl (lbl := lblSafeMatchCopyBody) rfl hj hLbl findLabel_safeMatchCopyBody
    (by
      simp only [labelInv, show lblSafeMatchCopyBody ≠ lblSafeDecode by decide,
        show lblSafeMatchCopyBody ≠ lblSafeMatchCopy by decide, ite_false, ite_true]
      exact ⟨rfl, hsrcPos, houtPos, ipBefore, ipAfter, mid, lits, offset, ml,
        x.srcOff, x.dstOff, lim, hip_lt, hcur_le, hml4, hml_bound, hoff_lt,
        hSteps, fun _ => hStep, hHist4, hSrc4, hW4, hConsts4, hK4, hwf4, hnext4, by omega, hL_target⟩)

end DecompressNoDict
end Lz4Proof
