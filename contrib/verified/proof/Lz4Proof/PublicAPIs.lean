import Lz4Proof.Decompress64k.Entry

/-!
# Verification of Public LZ4 Block Decoder APIs (`lib/lz4.c`)

Proves absence of undefined behavior, exact memory framing, and functional correctness for
public non-obsolete decoder APIs directly on unmodified `lib/lz4.c`:

- `LZ4_decoderRingBufferSize` (total specification on all signed 32-bit integers)
- `LZ4_decompress_safe_usingDict` (`dictSize < 0` error path and contiguous `≥ 64 KiB - 1` prefix path)
- `LZ4_decompress_safe_partial_usingDict` (`dictSize < 0` error path and contiguous `≥ 64 KiB - 1` prefix path)
- `LZ4_setStreamDecode` (`dictSize < 0`, `dictSize == 0`, and `dictSize > 0` paths)
- `LZ4_decompress_safe_continue` (contiguous rolling `prefixSize ≥ 64 KiB - 1` path, preserving
  stream state on error and updating `prefixSize` / `prefixEnd` on success)
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open Lz4Proof.Decompress64k

set_option maxRecDepth 400000

/-! ## Shared helpers -/

private theorem frameCheck_ringBufferSize :
    frameCheck ge.genvCenv fn_LZ4_decoderRingBufferSize = true := by with_unfolding_all rfl

private theorem entryCheck_ringBufferSize :
    entryCheck ge.genvCenv fn_LZ4_decoderRingBufferSize = true := by with_unfolding_all rfl

private theorem frameCheck_usingDict :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_usingDict = true := by with_unfolding_all rfl

private theorem entryCheck_usingDict :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_usingDict = true := by with_unfolding_all rfl

private theorem frameCheck_partial_usingDict :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_partial_usingDict = true := by with_unfolding_all rfl

private theorem entryCheck_partial_usingDict :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_partial_usingDict = true := by with_unfolding_all rfl

private theorem frameCheck_setStreamDecode :
    frameCheck ge.genvCenv fn_LZ4_setStreamDecode = true := by with_unfolding_all rfl

private theorem entryCheck_setStreamDecode :
    entryCheck ge.genvCenv fn_LZ4_setStreamDecode = true := by with_unfolding_all rfl

private theorem frameCheck_safe_continue :
    frameCheck ge.genvCenv fn_LZ4_decompress_safe_continue = true := by with_unfolding_all rfl

private theorem entryCheck_safe_continue :
    entryCheck ge.genvCenv fn_LZ4_decompress_safe_continue = true := by with_unfolding_all rfl

/-- Helper: preserve `Decompress64kValid` across a frame-entry allocation (`m₀ → m1`). -/
private theorem decompress64kValid_of_entry {f : CompCert.Function} {e : CEnv}
    {m₀ m1 : Mem} {vs : List (Option Val)} {x : Decompress64kArgs}
    (hwf₀ : Mem.Wf m₀) (hL_entry : Loc ge f e m₀ (fun _ _ => False) m1 vs)
    (hValid0 : Decompress64kValid m₀ x) :
    Decompress64kValid m1 x := by
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hlink0 := loc_entry_link hL_entry hK1
  obtain ⟨hC0, hI, hD, hR, hsL, hsH, hoL, hoH, h64', hpL, hp0, hSV, hOV, hwS, hwD, hDj, hsO, hdO⟩ := hValid0
  have hbDst_lt : x.bDst < m₀.nextblock := (block_of_bytesIn hwf₀ hp0 (by omega)).2
  refine ⟨?_, hI, hD, hR, hsL, hsH, hoL, hoH, h64', hpL, ?_, ?_, ?_,
    weakValid_of_permsGe hK1 hwS, weakValid_of_permsGe hK1 hwD, hDj, hsO, hdO⟩
  · obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.inc32 i hi)
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) (hC0.dec64 i hi)
    · exact load_unchanged hL_entry.fr (by simp [Mem.validBlock]; bomega)
        (fun _ _ _ => ⟨by bomega, fun h => h.elim⟩) hC0.rvlErr
  · exact hlink0.bytesIn hwf₀ hp0 fun _ _ _ => ⟨hbDst_lt, fun h => h.elim⟩
  · intro hsp
    obtain ⟨hl, hb, hbd⟩ := hSV hsp
    have hbSrc_lt : x.bSrc < m₀.nextblock := (block_of_bytesIn hwf₀ hb (by omega)).2
    exact ⟨hl, hlink0.bytesIn hwf₀ hb fun _ _ _ => ⟨hbSrc_lt, fun h => h.elim⟩, hbd⟩
  · intro hop
    obtain ⟨hw, hbd⟩ := hOV hop
    exact ⟨hlink0.rangePerm hwf₀ hw fun _ _ _ => trivial, hbd⟩

/-- Helper: `(void)0;` statement step. -/
private theorem step_void_zero {c : Ctx} {Q : Trace → Val → Mem → Prop} {n : Nat}
    {f : CompCert.Function} {k : Cont} {e : CEnv} {m : Mem}
    (hw : Wp c Q n E0 (.State f .Sskip k e m)) :
    Wp c Q n E0 (.State f (.Sdo (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T12)) k e m) :=
  wp_det det_do
    (wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) rfl) (wp_det det_val_do hw))

/-- Signed 32-bit comparison helper (`<`, `<=`, `==`, `>`, `>=`). -/
private theorem sem_i32_cmp (ce : CompositeEnv) (op : BinaryOperation) (c : Comparison)
    (hop : (op = .Olt ∧ c = .Clt) ∨ (op = .Ole ∧ c = .Cle) ∨
           (op = .Oeq ∧ c = .Ceq) ∨ (op = .Ogt ∧ c = .Cgt) ∨ (op = .Oge ∧ c = .Cge))
    {a b : Int} (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce op (.Vint (Wrd.repr 32 a)) T17 (.Vint (Wrd.repr 32 b)) T17 m =
      some (Val.ofBool (match c with
        | .Clt => decide (a < b)
        | .Cle => decide (a ≤ b)
        | .Ceq => decide (a = b)
        | .Cgt => decide (b < a)
        | .Cge => decide (b ≤ a)
        | _ => false)) := by
  have hsa : Wrd.signed (Wrd.repr 32 a) = a := LibMem.signed_repr32 (by omega) (by omega)
  have hsb : Wrd.signed (Wrd.repr 32 b) = b := LibMem.signed_repr32 (by omega) (by omega)
  have hc1 : semCast (.Vint (Wrd.repr 32 a)) T17 (.Tint .I32 .Signed noattr) m =
      some (.Vint (Wrd.repr 32 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tint .I32 .Signed noattr) m =
      some (.Vint (Wrd.repr 32 b)) := rfl
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    unfold semBinaryOperation semCmp
    rw [show classifyCmp T17 T17 = CmpCase.default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T17 T17 = BinarithCase.i .Signed from rfl]
    dsimp only [binarithType]
    rw [hc1, hc2]; dsimp only
    congr 1)
  · show Val.ofBool (Wrd.cmp .Clt (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
  · show Val.ofBool (Wrd.cmp .Cle (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]; by_cases h : a ≤ b <;> simp [h] <;> omega
  · show Val.ofBool (Wrd.cmp .Ceq (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.eq]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro heq
      have hs := congrArg Wrd.signed heq
      rw [hsa, hsb] at hs
      exact h hs
  · show Val.ofBool (Wrd.cmp .Cgt (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
  · show Val.ofBool (Wrd.cmp .Cge (Wrd.repr 32 a) (Wrd.repr 32 b)) = _
    congr 1; simp only [Wrd.cmp, Wrd.lt, hsa, hsb]
    by_cases h : b ≤ a
    · simp [h, show ¬ (a < b) by omega]
    · simp [h, show a < b by omega]

/-- Pointer equality on `T19` (`char*`) for identical weakly valid pointers. -/
private theorem semEq_T19_refl (ce : CompositeEnv) {m : Mem} {b : Block} {ofs : Nat}
    (hbound : (ofs : Int) < 2 ^ 64)
    (hw : Mem.weakValidPointer m b ofs = true) :
    semBinaryOperation ce .Oeq
      (.Vptr b (Ptrofs.repr ofs)) T19
      (.Vptr b (Ptrofs.repr ofs)) T19 m = some (Val.ofBool true) := by
  have h := semEq_T3 ce (m := m) (b := b) (x := ofs) (y := ofs)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw hw
  simp only [decide_true] at h
  unfold semBinaryOperation semCmp at h ⊢
  rw [show classifyCmp T19 T19 = .pp from rfl]
  rw [show classifyCmp T3 T3 = .pp from rfl] at h
  exact h

/-- Pointer addition `ptr + int32` on `T19` (`char*`, element size 1). -/
private theorem semAdd_T19_i32 (ce : CompositeEnv) {m : Mem} {b : Block}
    {base : Nat} {d : Int} (hd : -2 ^ 31 ≤ d ∧ d < 2 ^ 31) :
    semBinaryOperation ce .Oadd
      (.Vptr b (Ptrofs.repr base)) T19
      (.Vint (Wrd.repr 32 d)) T17 m =
    some (.Vptr b (Ptrofs.repr ((base : Int) + d))) := by
  have h := semAdd_T3_int ce (b := b) (s := base) (d := d) hd m
  simpa [semBinaryOperation, semAdd, semAddPtrInt,
    show classifyAdd T19 T17 = .pi T6 .Signed from rfl,
    show classifyAdd T3 T17 = .pi T2 .Signed from rfl,
    show sizeof ce T6 = 1 from rfl,
    show sizeof ce T2 = 1 from rfl] using h

/-! ## 1. `LZ4_decoderRingBufferSize` -/

/-- Exact mathematical specification of `LZ4_decoderRingBufferSize(maxBlockSize)`. -/
def decoderRingBufferSizeSpecVal (maxBlockSize : Int) : Int :=
  if maxBlockSize < 0 then 0
  else if maxBlockSize > 2113929216 then 0
  else if maxBlockSize < 16 then 65536 + 64 + 16
  else 65536 + 64 + maxBlockSize

/-- ProofCert specification for `LZ4_decoderRingBufferSize(maxBlockSize)` on all signed 32-bit
    integers: absence of UB, memory purity (`Pure m m'`), and exact return value. -/
def decoderRingBufferSizeSpec : WP.Spec where
  X := Int
  Pre := fun _ args maxBlockSize =>
    args = [.Vint (Wrd.repr 32 maxBlockSize)] ∧
    -2 ^ 31 ≤ maxBlockSize ∧ maxBlockSize < 2 ^ 31
  Post := fun maxBlockSize _ m t v m' =>
    t = E0 ∧
    v = .Vint (Wrd.repr 32 (decoderRingBufferSizeSpecVal maxBlockSize)) ∧
    Pure m m'

/-- Body proof of `LZ4_decoderRingBufferSize` on all signed 32-bit inputs. -/
theorem LZ4_decoderRingBufferSize_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_decoderRingBufferSize decoderRingBufferSizeSpec := by
  rintro m₀ args (mb : Int) ⟨rfl, hlo, hhi⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_ringBufferSize frameCheck_ringBufferSize
    rfl hwf₀ fun e m1 hL => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL
  -- Step 1: `if (maxBlockSize < 0) return 0;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_mb := ev_loc_of_getElem? hL (x := 5796075951292228702870) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt0 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 5796075951292228702870 T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (mb < 0))) :=
    ev_binop hev_mb (.esr_val _ _)
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩) ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m1)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt0) ?_
  by_cases hlt0 : mb < 0
  · rw [show decide (mb < 0) = true by simp [hlt0]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    refine wp_ret_loc' hL rfl
      (show semCast (.Vint (Wrd.repr 32 0)) T17 T17 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod : Pure m₀ m' := (ret_modif hL hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
    refine ⟨rfl, ?_, hmod⟩
    simp [decoderRingBufferSizeSpecVal, hlt0]
  · rw [show decide (mb < 0) = false by simp [hlt0]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 2: `if (maxBlockSize > 2113929216) return 0;`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_gt : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Ogt (.Evalof (.Evar 5796075951292228702870 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 2113929216)) T17) T17)
        (Val.ofBool (decide (2113929216 < mb))) :=
      ev_binop hev_mb (.esr_val _ _)
        (sem_i32_cmp ge.genvCenv .Ogt .Cgt (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt) ?_
    by_cases hgt : mb > 2113929216
    · rw [show decide (2113929216 < mb) = true by simp; omega]
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
      refine wp_ret_loc' hL rfl
        (show semCast (.Vint (Wrd.repr 32 0)) T17 T17 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)
        fun m' hu' hu'' => ?_
      have hmod : Pure m₀ m' := (ret_modif hL hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
      refine ⟨rfl, ?_, hmod⟩
      simp [decoderRingBufferSizeSpecVal, hlt0, hgt]
    · rw [show decide (2113929216 < mb) = false by simp; omega]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- Step 3: `if (maxBlockSize < 16) maxBlockSize = 16;`
      refine wp_det det_seq (wp_det det_if ?_)
      have hev_lt16 : Cstrategy.EvalSimpleRvalue ge e m1
          (.Ebinop .Olt (.Evalof (.Evar 5796075951292228702870 T17) T17)
            (.Eval (.Vint (Wrd.repr 32 16)) T17) T17)
          (Val.ofBool (decide (mb < 16))) :=
        ev_binop hev_mb (.esr_val _ _)
          (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩)
            ⟨hlo, hhi⟩ ⟨by omega, by omega⟩ m1)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt16) ?_
      -- Shared return step after clamping `mb` to `mb' ∈ [16, 2113929216]`
      have hRet : ∀ (mb' : Int) (m2 : Mem),
          16 ≤ mb' → mb' ≤ 2113929216 →
          mb' = (if mb < 16 then 16 else mb) →
          PermsGe (fun _ _ => True) m₀ m2 →
          Loc ge fn_LZ4_decoderRingBufferSize e m₀ (fun _ _ => False) m2
            [some (.Vint (Wrd.repr 32 mb'))] →
          Wp (ctx S hS) (fun t v m' =>
              t = E0 ∧ v = .Vint (Wrd.repr 32 (decoderRingBufferSizeSpecVal mb)) ∧ Pure m₀ m') n E0
            (.State fn_LZ4_decoderRingBufferSize .Sskip
              (.Kseq (.Sreturn (some (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 65536)) T17)
                (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
                (.Evalof (.Evar 5796075951292228702870 T17) T17) T17))) .Kstop) e m2) := by
        intro mb' m2 hmb'_lo hmb'_hi hmb'_eq hK2 hL2
        refine wp_det det_skip_seq (wp_det det_return_some ?_)
        have hev_mb2 := ev_loc_of_getElem? hL2 (x := 5796075951292228702870) (ty := T17)
          (by decide) rfl rfl rfl rfl rfl rfl
        have hev_sum : Cstrategy.EvalSimpleRvalue ge e m2
            (.Ebinop .Oadd (.Ebinop .Oadd (.Eval (.Vint (Wrd.repr 32 65536)) T17)
              (.Eval (.Vint (Wrd.repr 32 64)) T17) T17)
              (.Evalof (.Evar 5796075951292228702870 T17) T17) T17)
            (.Vint (Wrd.repr 32 (65536 + 64 + mb'))) := by
          refine ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _)
            (show semBinaryOperation ge.genvCenv .Oadd (.Vint (Wrd.repr 32 65536)) T17
              (.Vint (Wrd.repr 32 64)) T17 m2 = some (.Vint (Wrd.repr 32 (65536 + 64))) from rfl)) hev_mb2 ?_
          dsimp only [Expr.typeof]
          unfold semBinaryOperation semAdd
          rw [show classifyAdd T17 T17 = .default from rfl]
          unfold semBinarith
          rw [show classifyBinarith T17 T17 = .i .Signed from rfl]
          dsimp only [binarithType]
          have hc1 : semCast (.Vint (Wrd.repr 32 (65536 + 64))) T17 (.Tint .I32 .Signed noattr) m2 =
              some (.Vint (Wrd.repr 32 (65536 + 64))) := rfl
          have hc2 : semCast (.Vint (Wrd.repr 32 mb')) T17 (.Tint .I32 .Signed noattr) m2 =
              some (.Vint (Wrd.repr 32 mb')) := rfl
          rw [hc1, hc2]; dsimp only
          congr 1; congr 1
          exact add_repr (65536 + 64) mb'
        refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_sum) ?_
        refine wp_ret_loc' hL2 rfl
          (show semCast (.Vint (Wrd.repr 32 (65536 + 64 + mb'))) T17 T17 m2 =
            some (.Vint (Wrd.repr 32 (65536 + 64 + mb'))) from rfl)
          fun m' hu' hu'' => ?_
        have hmod : Pure m₀ m' := (ret_modif hL2 hK2 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
        refine ⟨rfl, ?_, hmod⟩
        congr 1; congr 1
        unfold decoderRingBufferSizeSpecVal
        rw [ite_eq_right hlt0, ite_eq_right hgt]
        by_cases h16 : mb < 16 <;> simp [h16] at hmb'_eq ⊢ <;> omega
      by_cases hlt16 : mb < 16
      · rw [show decide (mb < 16) = true by simp [hlt16]]
        refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
        refine wp_set_loc_at' (C := id) rfl hL (x := 5796075951292228702870) (by decide)
          rfl rfl rfl rfl (.esr_val _ _) rfl rfl fun m2 hL2 hst2 => ?_
        have hlink2 := local_store_link hst2
        refine wp_det det_val_do ?_
        exact hRet 16 m2 (by omega) (by omega) (by simp [hlt16]) (pk_link hK1 hlink2) hL2
      · rw [show decide (mb < 16) = false by simp [hlt16]]
        refine wp_det (det_val_if (b := false) rfl) ?_
        exact hRet mb m1 (by omega) (by omega) (by simp [hlt16]) hK1 hL

/-- End-to-end `Transport.SpecOK` for `LZ4_decoderRingBufferSize` (`lib/lz4.c`) on all
    signed 32-bit integers. -/
theorem LZ4_decoderRingBufferSize_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_decoderRingBufferSize
      (decoderRingBufferSizeSpec.full ge fdC_LZ4_decoderRingBufferSize) :=
  (LZ4_decoderRingBufferSize_body S hS).ok

/-! ## 2. `LZ4_decompress_safe_usingDict` -/

/-- Arguments for `LZ4_decompress_safe_usingDict(source, dest, compressedSize, maxOutputSize,
    dictStart, dictSize)` covering both the negative `dictSize < 0` error path and the contiguous
    `≥ 64 KiB - 1` prefix path. -/
structure DecompressUsingDictArgs where
  x : Decompress64kArgs
  bDict : Block
  dictOff : Nat
  dictSize : Int

/-- Valid precondition for `LZ4_decompress_safe_usingDict`:
    either `dictSize < 0` (invalid dictionary size → returns `-1` with pure memory), or
    `dictSize ≥ 65535` with contiguous prefix `dictStart + dictSize == dest` and `Decompress64kValid`. -/
def DecompressUsingDictValid (m : Mem) (y : DecompressUsingDictArgs) : Prop :=
  -2 ^ 31 ≤ y.dictSize ∧ y.dictSize < 2 ^ 31 ∧
  (y.dictSize < 0 ∨
    (65535 ≤ y.dictSize ∧
     y.x.partialDecode = false ∧
     y.bDict = y.x.bDst ∧
     (y.dictOff : Int) + y.dictSize = (y.x.dstOff : Int) ∧
     Decompress64kValid m y.x))

/-- Postcondition for `LZ4_decompress_safe_usingDict`:
    - if `dictSize < 0`: returns `-1` with pure memory (`Pure m m'`);
    - otherwise (`dictSize ≥ 65535` contiguous prefix): full `Decompress64kPost`. -/
def DecompressUsingDictPost (y : DecompressUsingDictArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if y.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    Decompress64kPost y.x m m' t v

def decompressSafeUsingDictSpec : WP.Spec where
  X := DecompressUsingDictArgs
  Pre := fun m args y =>
    args = [.Vptr y.x.bSrc (Ptrofs.repr y.x.srcOff),
            .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff),
            .Vint (Wrd.repr 32 y.x.srcSize),
            .Vint (Wrd.repr 32 y.x.outputSize),
            .Vptr y.bDict (Ptrofs.repr y.dictOff),
            .Vint (Wrd.repr 32 y.dictSize)] ∧
    DecompressUsingDictValid m y
  Post := fun y _ m t v m' => DecompressUsingDictPost y m m' t v

/-- Body proof of `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) on all inputs for both the
    `dictSize < 0` error path and the contiguous `≥ 64 KiB - 1` prefix path. -/
theorem LZ4_decompress_safe_usingDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_usingDict decompressSafeUsingDictSpec := by
  rintro m₀ args (y : DecompressUsingDictArgs) ⟨rfl, hds_lo, hds_hi, hcases⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_usingDict frameCheck_usingDict
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  -- Step 1: `if (dictSize < 0) return -1;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ds := ev_loc_of_getElem? hL_entry (x := 345473050526861) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt0 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 345473050526861 T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (y.dictSize < 0))) :=
    ev_binop hev_ds (.esr_val _ _)
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩)
        ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt0) ?_
  rcases hcases with hneg | ⟨hds64, hpd_f, hbDict_eq, hdict_add, hValid0⟩
  · -- Branch `dictSize < 0`: `return -1;`
    rw [show decide (y.dictSize < 0) = true by simp [hneg]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    have hev_neg1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
        (.Vint (Wrd.repr 32 (-1))) :=
      ev_unop (.esr_val _ _) rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_neg1) ?_
    refine wp_ret_loc' hL_entry rfl
      (show semCast (.Vint (Wrd.repr 32 (-1))) T17 T17 m1 = some (.Vint (Wrd.repr 32 (-1))) from rfl)
      fun m' hu' hu'' => ?_
    have hmod : Pure m₀ m' := (ret_modif hL_entry hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
    show DecompressUsingDictPost y m₀ m' E0 (.Vint (Wrd.repr 32 (-1)))
    unfold DecompressUsingDictPost
    rw [ite_eq_left hneg]
    exact ⟨rfl, rfl, hmod⟩
  · -- Branch `dictSize ≥ 65535` contiguous prefix
    have hnotneg : ¬ y.dictSize < 0 := by omega
    rw [show decide (y.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 2: `if (dictSize == 0) ...` -> false
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := y.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      rw [show (match Comparison.Ceq with
          | .Clt => decide (y.dictSize < 0)
          | .Cle => decide (y.dictSize ≤ 0)
          | .Ceq => decide (y.dictSize = 0)
          | .Cgt => decide (0 < y.dictSize)
          | .Cge => decide (0 ≤ y.dictSize)
          | _ => false) = false by simp; omega] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 3: `(void)0;` (`assert(dictStart != NULL)`)
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_))
    -- Step 4: `if (dictStart + dictSize == dest)` -> true
    refine wp_det det_seq (wp_det det_if ?_)
    have hValid1 : Decompress64kValid m1 y.x := decompress64kValid_of_entry hwf₀ hL_entry hValid0
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwD1, _, _, hdstOff_lt⟩ := hValid1
    have hev_dict := ev_loc_of_getElem? hL_entry (x := 26296639336793229) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dest := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_add : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
        (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) := by
      have ha := semAdd_T19_i32 ge.genvCenv (m := m1) (b := y.bDict) (base := y.dictOff) (d := y.dictSize)
        ⟨hds_lo, hds_hi⟩
      rw [hdict_add] at ha
      have ha' : semBinaryOperation ge.genvCenv .Oadd
          (.Vptr y.bDict (Ptrofs.repr y.dictOff)) T19
          (.Vint (Wrd.repr 32 y.dictSize)) T17 m1 =
          some (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) := by
        rw [← hbDict_eq]; exact ha
      exact ev_binop hev_dict hev_ds ha'
    have hev_eq_dest : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
          (.Evalof (.Evar 24494989 T19) T19) T17)
        (Val.ofBool true) :=
      ev_binop hev_add hev_dest (semEq_T19_refl ge.genvCenv (by omega) hwD1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_dest) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    -- Step 5: `if (dictSize >= (64 * (1 << 10)) - 1)` -> true
    have hev_65535 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
            (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
        (.Vint (Wrd.repr 32 65535)) :=
      ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
        (.esr_val _ _) rfl
    have hev_ge64 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oge (.Evalof (.Evar 345473050526861 T17) T17)
          (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
            (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
              (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T17)
        (Val.ofBool true) := by
      have h := sem_i32_cmp ge.genvCenv .Oge .Cge (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        (a := y.dictSize) (b := 65535) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      rw [show (match Comparison.Cge with
          | .Clt => decide (y.dictSize < 65535)
          | .Cle => decide (y.dictSize ≤ 65535)
          | .Ceq => decide (y.dictSize = 65535)
          | .Cgt => decide (65535 < y.dictSize)
          | .Cge => decide (65535 ≤ y.dictSize)
          | _ => false) = true by simp; omega] at h
      exact ev_binop hev_ds hev_65535 h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    -- Step 6: `return LZ4_decompress_safe_withPrefix64k(source, dest, compressedSize, maxOutputSize);`
    have hL0 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (outFootprint y.x) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    csp_call (LZ4_decompress_safe_withPrefix64k_ok S hS hC)
    refine ⟨y.x, ?_, ?_⟩
    · spec_open
      exact ⟨hpd_f, rfl, hValid1⟩
    · intro t' v' m2 hpost2 _
      apply wp_mem_wf; intro hwf2
      dsimp only [decompressSafeWithPrefix64kSpec, Decompress64kPost] at hpost2
      rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hpreLen, hpre0, _, _, _, _, _, _, _⟩ := hValid0
      have hbDst_lt : y.x.bDst < m₀.nextblock := (block_of_bytesIn hwf₀ hpre0 (by omega)).2
      have hL2 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (outFootprint y.x) m2 _ :=
        (loc_modifies hL0 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
          fun b o h => by rcases h with h | h; exact h; exact h
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
      apply wp_ret_loc' hL2 rfl
        (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      intro m' hu' hu''
      have hmodif : Modif (outFootprint y.x) m₀ m' := ret_modif hL2 hK2 hu' hu''
      show DecompressUsingDictPost y m₀ m' E0 (.Vint (Wrd.repr 32 ret))
      unfold DecompressUsingDictPost
      rw [ite_eq_right hnotneg]
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge => ?_⟩, hmodif⟩
      obtain ⟨hcap, out, hlen, hdec, hout2⟩ := hret_ok hge
      refine ⟨hcap, out, hlen, hdec, ?_⟩
      exact Mem.loadbytes_unchangedOn hu'' (by simp [Mem.validBlock]; have := hL2.next; bomega)
        (fun _ _ _ => Or.inl hbDst_lt) hout2

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) on all inputs
    for both the `dictSize < 0` error path and the contiguous `≥ 64 KiB - 1` prefix path. -/
theorem LZ4_decompress_safe_usingDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_usingDict
      (decompressSafeUsingDictSpec.full ge fdC_LZ4_decompress_safe_usingDict) :=
  (LZ4_decompress_safe_usingDict_body S hS hC).ok

/-! ## 3. `LZ4_decompress_safe_partial_usingDict` -/

/-- Arguments for `LZ4_decompress_safe_partial_usingDict(source, dest, compressedSize,
    targetOutputSize, dstCapacity, dictStart, dictSize)`. -/
structure DecompressPartialUsingDictArgs where
  y : DecompressPartial64kArgs
  bDict : Block
  dictOff : Nat
  dictSize : Int

def DecompressPartialUsingDictValid (m : Mem) (z : DecompressPartialUsingDictArgs) : Prop :=
  -2 ^ 31 ≤ z.dictSize ∧ z.dictSize < 2 ^ 31 ∧
  (z.dictSize < 0 ∨
    (65535 ≤ z.dictSize ∧
     -2 ^ 31 ≤ z.y.targetOutputSize ∧ z.y.targetOutputSize < 2 ^ 31 ∧
     -2 ^ 31 ≤ z.y.dstCapacity ∧ z.y.dstCapacity < 2 ^ 31 ∧
     z.bDict = z.y.bDst ∧
     (z.dictOff : Int) + z.dictSize = (z.y.dstOff : Int) ∧
     Decompress64kValid m z.y.toGeneric))

def DecompressPartialUsingDictPost (z : DecompressPartialUsingDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if z.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    Decompress64kPost z.y.toGeneric m m' t v

def decompressSafePartialUsingDictSpec : WP.Spec where
  X := DecompressPartialUsingDictArgs
  Pre := fun m args z =>
    args = [.Vptr z.y.bSrc (Ptrofs.repr z.y.srcOff),
            .Vptr z.y.bDst (Ptrofs.repr z.y.dstOff),
            .Vint (Wrd.repr 32 z.y.srcSize),
            .Vint (Wrd.repr 32 z.y.targetOutputSize),
            .Vint (Wrd.repr 32 z.y.dstCapacity),
            .Vptr z.bDict (Ptrofs.repr z.dictOff),
            .Vint (Wrd.repr 32 z.dictSize)] ∧
    DecompressPartialUsingDictValid m z
  Post := fun z _ m t v m' => DecompressPartialUsingDictPost z m m' t v

/-- Body proof of `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`) on all inputs for both
    the `dictSize < 0` error path and the contiguous `≥ 64 KiB - 1` prefix path. -/
theorem LZ4_decompress_safe_partial_usingDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_partial_usingDict decompressSafePartialUsingDictSpec := by
  rintro m₀ args (z : DecompressPartialUsingDictArgs) ⟨rfl, hds_lo, hds_hi, hcases⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_partial_usingDict frameCheck_partial_usingDict
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  -- Step 1: `if (dictSize < 0) return -1;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ds := ev_loc_of_getElem? hL_entry (x := 345473050526861) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt0 : Cstrategy.EvalSimpleRvalue ge e m1
      (.Ebinop .Olt (.Evalof (.Evar 345473050526861 T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (z.dictSize < 0))) :=
    ev_binop hev_ds (.esr_val _ _)
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩)
        ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt0) ?_
  rcases hcases with hneg | ⟨hds64, htgt_lo, htgt_hi, hcap_lo, hcap_hi, hbDict_eq, hdict_add, hValid0⟩
  · -- Branch `dictSize < 0`: `return -1;`
    rw [show decide (z.dictSize < 0) = true by simp [hneg]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    have hev_neg1 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Eunop .Oneg (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
        (.Vint (Wrd.repr 32 (-1))) :=
      ev_unop (.esr_val _ _) rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_neg1) ?_
    refine wp_ret_loc' hL_entry rfl
      (show semCast (.Vint (Wrd.repr 32 (-1))) T17 T17 m1 = some (.Vint (Wrd.repr 32 (-1))) from rfl)
      fun m' hu' hu'' => ?_
    have hmod : Pure m₀ m' := (ret_modif hL_entry hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
    show DecompressPartialUsingDictPost z m₀ m' E0 (.Vint (Wrd.repr 32 (-1)))
    unfold DecompressPartialUsingDictPost
    rw [ite_eq_left hneg]
    exact ⟨rfl, rfl, hmod⟩
  · -- Branch `dictSize ≥ 65535` contiguous prefix
    have hnotneg : ¬ z.dictSize < 0 := by omega
    rw [show decide (z.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 2: `if (dictSize == 0) ...` -> false
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := z.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      rw [show (match Comparison.Ceq with
          | .Clt => decide (z.dictSize < 0)
          | .Cle => decide (z.dictSize ≤ 0)
          | .Ceq => decide (z.dictSize = 0)
          | .Cgt => decide (0 < z.dictSize)
          | .Cge => decide (0 ≤ z.dictSize)
          | _ => false) = false by simp; omega] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 3: `(void)0;` (`assert(dictStart != NULL)`)
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_))
    -- Step 4: `if (dictStart + dictSize == dest)` -> true
    refine wp_det det_seq (wp_det det_if ?_)
    let x := z.y.toGeneric
    have hx_dst : x.dstOff = z.y.dstOff := rfl
    have hx_bDst : x.bDst = z.y.bDst := rfl
    have hValid1 : Decompress64kValid m1 x := decompress64kValid_of_entry hwf₀ hL_entry hValid0
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwD1, _, _, hdstOff_lt⟩ := hValid1
    have hev_dict := ev_loc_of_getElem? hL_entry (x := 26296639336793229) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dest := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_add : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
        (.Vptr z.y.bDst (Ptrofs.repr z.y.dstOff)) := by
      have ha := semAdd_T19_i32 ge.genvCenv (m := m1) (b := z.bDict) (base := z.dictOff) (d := z.dictSize)
        ⟨hds_lo, hds_hi⟩
      rw [hdict_add] at ha
      have ha' : semBinaryOperation ge.genvCenv .Oadd
          (.Vptr z.bDict (Ptrofs.repr z.dictOff)) T19
          (.Vint (Wrd.repr 32 z.dictSize)) T17 m1 =
          some (.Vptr z.y.bDst (Ptrofs.repr z.y.dstOff)) := by
        rw [← hbDict_eq]; exact ha
      exact ev_binop hev_dict hev_ds ha'
    have hev_eq_dest : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
          (.Evalof (.Evar 24494989 T19) T19) T17)
        (Val.ofBool true) :=
      ev_binop hev_add hev_dest (semEq_T19_refl ge.genvCenv (by rw [← hx_dst]; omega) hwD1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_dest) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    -- Step 5: `if (dictSize >= (64 * (1 << 10)) - 1)` -> true
    have hev_65535 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
            (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
        (.Vint (Wrd.repr 32 65535)) :=
      ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
        (.esr_val _ _) rfl
    have hev_ge64 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oge (.Evalof (.Evar 345473050526861 T17) T17)
          (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
            (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
              (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T17)
        (Val.ofBool true) := by
      have h := sem_i32_cmp ge.genvCenv .Oge .Cge (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        (a := z.dictSize) (b := 65535) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      rw [show (match Comparison.Cge with
          | .Clt => decide (z.dictSize < 65535)
          | .Cle => decide (z.dictSize ≤ 65535)
          | .Ceq => decide (z.dictSize = 65535)
          | .Cgt => decide (65535 < z.dictSize)
          | .Cge => decide (65535 ≤ z.dictSize)
          | _ => false) = true by simp; omega] at h
      exact ev_binop hev_ds hev_65535 h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    -- Step 6: `return LZ4_decompress_safe_partial_withPrefix64k(...);`
    have hL0 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀ (outFootprint x) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    csp_call (LZ4_decompress_safe_partial_withPrefix64k_ok S hS hC)
    refine ⟨z.y, ?_, ?_⟩
    · spec_open
      exact ⟨rfl, htgt_lo, htgt_hi, hcap_lo, hcap_hi, hValid1⟩
    · intro t' v' m2 hpost2 _
      apply wp_mem_wf; intro hwf2
      dsimp only [decompressSafePartialWithPrefix64kSpec, Decompress64kPost] at hpost2
      rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hpreLen, hpre0, _, _, _, _, _, _, _⟩ := hValid0
      have hbDst_lt : z.y.toGeneric.bDst < m₀.nextblock := (block_of_bytesIn hwf₀ hpre0 (by omega)).2
      have hL2 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀ (outFootprint x) m2 _ :=
        (loc_modifies hL0 hmod2.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by
          have : x.bDst = z.y.toGeneric.bDst := rfl; bomega)).mono
          fun b o h => by rcases h with h | h; exact h; exact h
      have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hmod2
      apply wp_ret_loc' hL2 rfl
        (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      intro m' hu' hu''
      have hmodif : Modif (outFootprint x) m₀ m' := ret_modif hL2 hK2 hu' hu''
      show DecompressPartialUsingDictPost z m₀ m' E0 (.Vint (Wrd.repr 32 ret))
      unfold DecompressPartialUsingDictPost
      rw [ite_eq_right hnotneg]
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge => ?_⟩, hmodif⟩
      obtain ⟨hcap, out, hlen, hdec, hout2⟩ := hret_ok hge
      refine ⟨hcap, out, hlen, hdec, ?_⟩
      exact Mem.loadbytes_unchangedOn hu'' (by simp [Mem.validBlock]; have := hL2.next; bomega)
        (fun _ _ _ => Or.inl hbDst_lt) hout2

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`)
    on all inputs for both the `dictSize < 0` error path and the contiguous `≥ 64 KiB - 1` prefix path. -/
theorem LZ4_decompress_safe_partial_usingDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_usingDict
      (decompressSafePartialUsingDictSpec.full ge fdC_LZ4_decompress_safe_partial_usingDict) :=
  (LZ4_decompress_safe_partial_usingDict_body S hS hC).ok

/-! ## Shared Stream-Decode Struct Helpers (`LZ4_streamDecode_t`) -/

private def id_sd_internal : Ident :=
  match T10 with
  | .Tstruct id _ => id
  | _ => 0

private def id_sd_union : Ident :=
  match T48 with
  | .Tunion id _ => id
  | _ => 0

private def co_sd_internal : Composite :=
  (ge.genvCenv.get id_sd_internal).getD default

private def co_sd_union : Composite :=
  (ge.genvCenv.get id_sd_union).getD default

private theorem get_co_sd_internal : ge.genvCenv.get id_sd_internal = some co_sd_internal := by
  with_unfolding_all rfl

private theorem get_co_sd_union : ge.genvCenv.get id_sd_union = some co_sd_union := by
  with_unfolding_all rfl

private theorem uoff_sd_internal :
    unionFieldOffset ge.genvCenv 6215048161380034099522811057618 co_sd_union.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem foff_sd_extDict :
    fieldOffset ge.genvCenv 6876359183243822094414 co_sd_internal.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

private theorem foff_sd_prefixEnd :
    fieldOffset ge.genvCenv 21777512795006681 co_sd_internal.coMembers = .OK (8, .Full) := by
  with_unfolding_all rfl

private theorem foff_sd_extDictSize :
    fieldOffset ge.genvCenv 90563687357320386638 co_sd_internal.coMembers = .OK (16, .Full) := by
  with_unfolding_all rfl

private theorem foff_sd_prefixSize :
    fieldOffset ge.genvCenv 1415057619352872665 co_sd_internal.coMembers = .OK (24, .Full) := by
  with_unfolding_all rfl

/-- Footprint of the 32-byte `LZ4_streamDecode_t_internal` struct at `(bStream, sOff)`. -/
def streamFootprint (bStream : Block) (sOff : Nat) : Mem.LocPred :=
  fun b o => b = bStream ∧ (sOff : Int) ≤ o ∧ o < (sOff : Int) + 32

/-- Well-formedness and write permissions for a 32-byte aligned `LZ4_streamDecode_t` buffer. -/
def StreamWritable (m : Mem) (bStream : Block) (sOff : Nat) : Prop :=
  1 ≤ bStream ∧ bStream < m.nextblock ∧
  8 ∣ sOff ∧
  (sOff : Int) + 32 < 2 ^ 64 ∧
  Mem.rangePerm m bStream sOff (sOff + 32) .Cur .Writable = true

/-- Contents of the four fields of `LZ4_streamDecode_t_internal` at `(bStream, sOff)`:
    - offset 0:  `externalDict` (`const BYTE*`)
    - offset 8:  `prefixEnd` (`const BYTE*`)
    - offset 16: `extDictSize` (`size_t`)
    - offset 24: `prefixSize` (`size_t`) -/
def StreamDecodeState (m : Mem) (bStream : Block) (sOff : Nat)
    (extDict prefixEnd : Val) (extDictSize prefixSize : Nat) : Prop :=
  Mem.load .Mptr m bStream (sOff + 0) = some extDict ∧
  Mem.load .Mptr m bStream (sOff + 8) = some prefixEnd ∧
  Mem.load .Mint64 m bStream (sOff + 16) = some (.Vlong (Wrd.repr 64 extDictSize)) ∧
  Mem.load .Mint64 m bStream (sOff + 24) = some (.Vlong (Wrd.repr 64 prefixSize))

/-- Helper: storing a 64-bit value (`Mptr` or `Mint64`) into one of the four 8-byte fields
    at `(sOff : Int) + delta` (`delta ∈ {0, 8, 16, 24}`) succeeds when `StreamWritable`. -/
private theorem stream_store_exists {m : Mem} {bStream : Block} {sOff : Nat} {delta : Int}
    {chunk : MemoryChunk} (hch : chunk = .Mptr ∨ chunk = .Mint64)
    (hdelta : delta = 0 ∨ delta = 8 ∨ delta = 16 ∨ delta = 24)
    (hW : StreamWritable m bStream sOff) (v : Val) :
    ∃ m', Mem.store chunk m bStream ((sOff : Int) + delta) v = some m' := by
  obtain ⟨_, _, ⟨k, hk⟩, _, hrp⟩ := hW
  have hsz : chunk.size = 8 := by rcases hch with rfl | rfl <;> rfl
  have hal : chunk.align = 8 := by rcases hch with rfl | rfl <;> rfl
  have hdv : zdivides chunk.align ((sOff : Int) + delta) = true := by
    rw [hal]
    have hdvd : (8 : Int) ∣ (sOff : Int) + delta := by
      rcases hdelta with rfl | rfl | rfl | rfl
      · exact ⟨(k : Int), by omega⟩
      · exact ⟨(k : Int) + 1, by omega⟩
      · exact ⟨(k : Int) + 2, by omega⟩
      · exact ⟨(k : Int) + 3, by omega⟩
    simp only [zdivides, zmod, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨by decide, Int.fmod_eq_zero_of_dvd hdvd⟩
  have hrp' : Mem.rangePerm m bStream ((sOff : Int) + delta)
      (((sOff : Int) + delta) + chunk.size) .Cur .Writable = true := by
    rw [hsz]
    exact rangePerm_sub hrp (by rcases hdelta with rfl | rfl | rfl | rfl <;> omega)
      (by rcases hdelta with rfl | rfl | rfl | rfl <;> omega)
  have hva : Mem.validAccess m chunk bStream ((sOff : Int) + delta) .Writable = true := by
    simp only [Mem.validAccess, hrp', hdv, Bool.and_self]
  exact ⟨_, by unfold Mem.store; rw [ite_eq_left hva]⟩

/-- Helper: a store into one 8-byte field at `(sOff : Int) + dStore` preserves any other
    8-byte field at `(sOff : Int) + dLoad` (`dLoad ≠ dStore`, both multiples of 8). -/
private theorem stream_load_other {m m' : Mem} {bStream : Block} {sOff : Nat}
    {dStore dLoad : Int} {cStore cLoad : MemoryChunk} {vStore vLoad : Val}
    (hcS : cStore = .Mptr ∨ cStore = .Mint64) (hcL : cLoad = .Mptr ∨ cLoad = .Mint64)
    (hdS : dStore = 0 ∨ dStore = 8 ∨ dStore = 16 ∨ dStore = 24)
    (hdL : dLoad = 0 ∨ dLoad = 8 ∨ dLoad = 16 ∨ dLoad = 24)
    (hne : dLoad ≠ dStore)
    (hpos : 1 ≤ bStream)
    (hst : Mem.store cStore m bStream ((sOff : Int) + dStore) vStore = some m')
    (hld : Mem.load cLoad m bStream ((sOff : Int) + dLoad) = some vLoad) :
    Mem.load cLoad m' bStream ((sOff : Int) + dLoad) = some vLoad := by
  have hszS : cStore.size = 8 := by rcases hcS with rfl | rfl <;> rfl
  have hszL : cLoad.size = 8 := by rcases hcL with rfl | rfl <;> rfl
  refine Mem.load_store_other hpos hst hld (Or.inr ?_)
  rw [hszS, hszL]
  rcases hdS with rfl | rfl | rfl | rfl <;> rcases hdL with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hne) <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)

/-- Helper: `Ptrofs.unsigned (Ptrofs.repr ((sOff : Int) + delta)) = (sOff : Int) + delta`. -/
private theorem ptrofs_unsigned_sd {sOff : Nat} {delta : Int}
    (hbd : (sOff : Int) + 32 < 2 ^ 64) (hd : 0 ≤ delta ∧ delta ≤ 24) :
    Ptrofs.unsigned (Ptrofs.repr ((sOff : Int) + delta)) = (sOff : Int) + delta :=
  LibMem.unsigned_repr64 (by omega) (by omega)

/-- Helper: `StreamWritable` is preserved by any `Mem.store` on any block/chunk. -/
private theorem streamWritable_of_store {m m' : Mem} {bStream : Block} {sOff : Nat}
    {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hW : StreamWritable m bStream sOff) (hst : Mem.store chunk m b o v = some m') :
    StreamWritable m' bStream sOff := by
  obtain ⟨hpos, hlt, h8, hbd, hrp⟩ := hW
  refine ⟨hpos, by rw [Mem.nextblock_store hst]; exact hlt, h8, hbd, ?_⟩
  rw [Mem.rangePerm_store hst]; exact hrp

/-- Helper: `StreamWritable` is preserved by any `PermsGe (fun _ _ => True) m m'`. -/
private theorem streamWritable_of_permsGe {m m' : Mem} {bStream : Block} {sOff : Nat}
    (hW : StreamWritable m bStream sOff) (hK : PermsGe (fun _ _ => True) m m')
    (hnb : m.nextblock ≤ m'.nextblock) :
    StreamWritable m' bStream sOff := by
  obtain ⟨hpos, hlt, h8, hbd, hrp⟩ := hW
  refine ⟨hpos, Nat.lt_of_lt_of_le hlt hnb, h8, hbd, ?_⟩
  rw [rangePerm_iff] at hrp ⊢
  intro o ho1 ho2
  exact hK bStream o .Cur .Writable trivial (hrp o ho1 ho2)

/-- Helper: lvalue evaluation of `&LZ4_streamDecode->internal_donotuse` (`T52`). -/
private theorem ev_addrof_internal {e : CEnv} {m : Mem} {bStream : Block} {sOff : Nat}
    (hev_sd : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Evar 96818090936435788305340583791 T49) T49)
      (.Vptr bStream (Ptrofs.repr sOff))) :
    Cstrategy.EvalSimpleRvalue ge e m
      (.Eaddrof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 96818090936435788305340583791 T49) T49) T48) T48)
        6215048161380034099522811057618 T10) T52)
      (.Vptr bStream (Ptrofs.repr sOff)) := by
  have hlv_deref : Cstrategy.EvalSimpleLvalue ge e m
      (.Ederef (.Evalof (.Evar 96818090936435788305340583791 T49) T49) T48)
      bStream (Ptrofs.repr sOff) .Full :=
    .esl_deref _ T48 bStream (Ptrofs.repr sOff) hev_sd
  have hrv_union := ev_copy hlv_deref rfl rfl rfl
  have hlv_field : Cstrategy.EvalSimpleLvalue ge e m
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 96818090936435788305340583791 T49) T49) T48) T48)
        6215048161380034099522811057618 T10)
      bStream (Ptrofs.repr sOff) .Full := by
    have h := Cstrategy.EvalSimpleLvalue.esl_field_union
      (.Evalof (.Ederef (.Evalof (.Evar 96818090936435788305340583791 T49) T49) T48) T48)
      6215048161380034099522811057618 T10 bStream (Ptrofs.repr sOff)
      id_sd_union co_sd_union noattr 0 .Full hrv_union rfl uoff_sd_internal get_co_sd_union
    have h0 : Ptrofs.add (Ptrofs.repr sOff) (Ptrofs.repr 0) = Ptrofs.repr sOff := by
      simp only [Ptrofs.add, Ptrofs.repr, add_repr, Int.add_zero]
    rwa [h0] at h
  exact ev_addrof hlv_field

/-- Helper: lvalue evaluation of `lz4sd->field` at offset `delta`. -/
private theorem lv_sd_field {e : CEnv} {m : Mem} {bStream : Block} {sOff : Nat} {delta : Int}
    {fId : Ident} {fTy : CType}
    (hev_lz4sd : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 1299204309 T52) T52)
      (.Vptr bStream (Ptrofs.repr sOff)))
    (hfoff : fieldOffset ge.genvCenv fId co_sd_internal.coMembers = .OK (delta, .Full)) :
    Cstrategy.EvalSimpleLvalue ge e m
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10) fId fTy)
      bStream (Ptrofs.repr ((sOff : Int) + delta)) .Full := by
  have hlv_deref : Cstrategy.EvalSimpleLvalue ge e m
      (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10)
      bStream (Ptrofs.repr sOff) .Full :=
    .esl_deref _ T10 bStream (Ptrofs.repr sOff) hev_lz4sd
  have hrv_struct := ev_copy hlv_deref rfl rfl rfl
  have h := Cstrategy.EvalSimpleLvalue.esl_field_struct
    (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
    fId fTy bStream (Ptrofs.repr sOff) id_sd_internal co_sd_internal noattr delta .Full
    hrv_struct rfl get_co_sd_internal hfoff
  have hadd : Ptrofs.add (Ptrofs.repr sOff) (Ptrofs.repr delta) =
      Ptrofs.repr ((sOff : Int) + delta) := by
    simp only [Ptrofs.add, Ptrofs.repr, add_repr]
  rwa [hadd] at h

/-- Unsigned 64-bit vs signed 32-bit comparison (`==` and `>=`) for `size_t` vs non-negative `int32`. -/
private theorem sem_u64_cmp_i32 (ce : CompositeEnv) (op : BinaryOperation) (c : Comparison)
    (hop : (op = .Oeq ∧ c = .Ceq) ∨ (op = .Oge ∧ c = .Cge))
    {a b : Nat} (ha : (a : Int) < 2 ^ 64) (hb : (b : Int) < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce op (.Vlong (Wrd.repr 64 a)) T8 (.Vint (Wrd.repr 32 b)) T17 m =
      some (Val.ofBool (match c with
        | .Ceq => decide (a = b)
        | .Cge => decide (b ≤ a)
        | _ => false)) := by
  have hua : Wrd.unsigned (Wrd.repr 64 (a : Int)) = (a : Int) :=
    LibMem.unsigned_repr64 (by omega) ha
  have hsb : Wrd.signed (Wrd.repr 32 (b : Int)) = (b : Int) :=
    LibMem.signed_repr32 (by omega) (by omega)
  have hub : Wrd.unsigned (Wrd.repr 64 (b : Int)) = (b : Int) :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  have hc1 : semCast (.Vlong (Wrd.repr 64 a)) T8 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 a)) := rfl
  have hc2 : semCast (.Vint (Wrd.repr 32 b)) T17 (.Tlong .Unsigned noattr) m =
      some (.Vlong (Wrd.repr 64 b)) := by
    simp only [semCast, classifyCast, T17, castIntLong, hsb]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    unfold semBinaryOperation semCmp
    rw [show classifyCmp T8 T17 = .default from rfl]
    unfold semBinarith
    rw [show classifyBinarith T8 T17 = .l .Unsigned from rfl]
    dsimp only [binarithType]
    rw [hc1, hc2]; dsimp only
    congr 1)
  · show Val.ofBool (Wrd.cmpu .Ceq (Wrd.repr 64 a) (Wrd.repr 64 b)) = _
    congr 1; simp only [Wrd.cmpu, Wrd.eq]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro heq
      have hu := congrArg Wrd.unsigned heq
      rw [hua, hub] at hu; omega
  · show Val.ofBool (Wrd.cmpu .Cge (Wrd.repr 64 a) (Wrd.repr 64 b)) = _
    congr 1; simp only [Wrd.cmpu, Wrd.ltu, hua, hub]
    by_cases h : b ≤ a
    · simp [h, show ¬ ((a : Int) < (b : Int)) by omega]
    · simp [h, show (a : Int) < (b : Int) by omega]

/-! ## 4. `LZ4_setStreamDecode` -/

/-- Arguments for `LZ4_setStreamDecode(LZ4_streamDecode, dictionary, dictSize)`. -/
structure SetStreamDecodeArgs where
  bStream : Block
  sOff : Nat
  dictVal : Val
  bDict : Block
  dictOff : Nat
  dictSize : Int

/-- Valid precondition for `LZ4_setStreamDecode`:
    - `dictSize` is a signed 32-bit integer,
    - `LZ4_streamDecode` points to a writable, 8-byte-aligned 32-byte struct,
    - when `dictSize > 0`, `dictVal = .Vptr bDict (Ptrofs.repr dictOff)` with `dictOff + dictSize < 2^64`,
    - when `dictSize == 0`, `dictVal` is any pointer value (including `NULL = .Vlong 0` or a `Vptr`). -/
def SetStreamDecodeValid (m : Mem) (y : SetStreamDecodeArgs) : Prop :=
  -2 ^ 31 ≤ y.dictSize ∧ y.dictSize < 2 ^ 31 ∧
  StreamWritable m y.bStream y.sOff ∧
  (0 < y.dictSize →
    y.dictVal = .Vptr y.bDict (Ptrofs.repr y.dictOff) ∧
    (y.dictOff : Int) + y.dictSize < 2 ^ 64) ∧
  (y.dictSize = 0 →
    (∃ b o, y.dictVal = .Vptr b o) ∨ y.dictVal = .Vlong (Wrd.repr 64 0))

/-- Expected `prefixEnd` value stored by `LZ4_setStreamDecode`. -/
def setStreamExpectedPrefixEnd (y : SetStreamDecodeArgs) : Val :=
  if 0 < y.dictSize then
    .Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize))
  else
    y.dictVal

def setStreamDecodeSpec : WP.Spec where
  X := SetStreamDecodeArgs
  Pre := fun m args y =>
    args = [.Vptr y.bStream (Ptrofs.repr y.sOff),
            y.dictVal,
            .Vint (Wrd.repr 32 y.dictSize)] ∧
    SetStreamDecodeValid m y
  Post := fun y _ m t v m' =>
    if y.dictSize < 0 then
      t = E0 ∧ v = .Vint (Wrd.repr 32 0) ∧ Pure m m'
    else
      t = E0 ∧
      v = .Vint (Wrd.repr 32 1) ∧
      StreamDecodeState m' y.bStream y.sOff
        (.Vlong (Wrd.repr 64 0))
        (setStreamExpectedPrefixEnd y)
        0
        y.dictSize.toNat ∧
      Modif (streamFootprint y.bStream y.sOff) m m'

/-- Body proof of `LZ4_setStreamDecode` (`lib/lz4.c`) on `dictSize < 0`, `dictSize == 0`,
    and `dictSize > 0`. -/
theorem LZ4_setStreamDecode_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_setStreamDecode setStreamDecodeSpec := by
  rintro m₀ args (y : SetStreamDecodeArgs) ⟨rfl, hds_lo, hds_hi, hSW0, hposDict, hzeroDict⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  have hnb0 : y.bStream < m₀.nextblock := hSW0.2.1
  have hbStream_pos : 1 ≤ y.bStream := hSW0.1
  have hsOff_bd : (y.sOff : Int) + 32 < 2 ^ 64 := hSW0.2.2.2.1
  refine wp_entry_loc (c := ctx S hS) entryCheck_setStreamDecode frameCheck_setStreamDecode
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hSW1 : StreamWritable m1 y.bStream y.sOff :=
    streamWritable_of_permsGe hSW0 hK1 (Nat.le_trans (Nat.le_add_right _ _) hL_entry.next)
  -- Step 1: `lz4sd = &LZ4_streamDecode->internal_donotuse;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_sd1 := ev_loc_of_getElem? hL_entry (x := 96818090936435788305340583791) (ty := T49)
    (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL_entry (x := 1299204309) (by decide) rfl rfl rfl rfl
    (ev_addrof_internal hev_sd1) rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hSW2 : StreamWritable m2 y.bStream y.sOff := streamWritable_of_store hSW1 hst2
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 2: `if (dictSize < 0) return 0;`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_ds2 := ev_loc_of_getElem? hL2 (x := 345473050526861) (ty := T17)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_lt0 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Olt (.Evalof (.Evar 345473050526861 T17) T17)
        (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (y.dictSize < 0))) :=
    ev_binop hev_ds2 (.esr_val _ _)
      (sem_i32_cmp ge.genvCenv .Olt .Clt (Or.inl ⟨rfl, rfl⟩)
        (a := y.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m2)
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_lt0) ?_
  by_cases hneg : y.dictSize < 0
  · rw [show decide (y.dictSize < 0) = true by simp [hneg]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    refine wp_ret_loc' hL2 rfl
      (show semCast (.Vint (Wrd.repr 32 0)) T17 T17 m2 = some (.Vint (Wrd.repr 32 0)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod : Pure m₀ m' := (ret_modif hL2 hK2 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)
    show setStreamDecodeSpec.Post y _ m₀ E0 (.Vint (Wrd.repr 32 0)) m'
    dsimp only [setStreamDecodeSpec]
    rw [ite_eq_left hneg]
    exact ⟨rfl, rfl, hmod⟩
  · rw [show decide (y.dictSize < 0) = false by simp [hneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    have hds_nn : 0 ≤ y.dictSize := by omega
    -- Widen write footprint from `False` to `streamFootprint y.bStream y.sOff`
    have hL2s : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m2 _ :=
      hL2.mono (fun _ _ h => h.elim)
    -- Step 3: `lz4sd->prefixSize = (size_t)dictSize;` (offset 24, `Mint64`)
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_lz4sd2 := ev_loc_of_getElem? hL2s (x := 1299204309) (ty := T52)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hlv_ps2 := lv_sd_field (fTy := T8) hev_lz4sd2 foff_sd_prefixSize
    have hcast_ds : semCast (.Vint (Wrd.repr 32 y.dictSize)) T17 T8 m2 =
        some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) := by
      have hsi : Wrd.signed (Wrd.repr 32 y.dictSize) = y.dictSize :=
        LibMem.signed_repr32 (by omega) (by omega)
      simp only [semCast, classifyCast, T17, T8, castIntLong, hsi]
      congr 1; congr 1; congr 1; omega
    obtain ⟨m3, hst3⟩ := stream_store_exists (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) hSW2
      (.Vlong (Wrd.repr 64 y.dictSize.toNat))
    have hu24 := ptrofs_unsigned_sd hsOff_bd (delta := 24) ⟨by omega, by omega⟩
    have hass3 : AssignLoc ge T8 m2 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full
        (.Vlong (Wrd.repr 64 y.dictSize.toNat)) E0 m3 (.Vlong (Wrd.repr 64 y.dictSize.toNat)) :=
      .assign_loc_value (.Vlong (Wrd.repr 64 y.dictSize.toNat)) .Mint64 m3 rfl rfl
        (by simp only [Mem.storev, hu24]; exact hst3)
    refine wp_assign_at (C := id) rfl hlv_ps2 (ev_cast hev_ds2 hcast_ds) rfl hass3 rfl rfl ?_
    have hL3 : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m3 _ :=
      (loc_store_caller hL2s hst3 hbStream_pos hnb0).mono fun b o h => by
        rcases h with h | ⟨rfl, h1, h2⟩
        · exact h
        · have hsz : MemoryChunk.Mint64.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 (link_store hbStream_pos hst3)
    have hSW3 : StreamWritable m3 y.bStream y.sOff := streamWritable_of_store hSW2 hst3
    have hld_ps3 : Mem.load .Mint64 m3 y.bStream ((y.sOff : Int) + 24) =
        some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) := by
      have h := load_of_store hbStream_pos hst3
      simpa [Val.loadResult] using h
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Step 4: `if (dictSize) { (void)0; lz4sd->prefixEnd = (const BYTE*)dictionary + dictSize; }
    --          else { lz4sd->prefixEnd = (const BYTE*)dictionary; }`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_ds3 := ev_loc_of_getElem? hL3 (x := 345473050526861) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ds3) ?_
    -- Shared continuation after storing `lz4sd->prefixEnd = setStreamExpectedPrefixEnd y`
    have hAfterPrefixEnd :
        ∀ (m4 : Mem),
          StreamWritable m4 y.bStream y.sOff →
          PermsGe (fun _ _ => True) m₀ m4 →
          Mem.load .Mptr m4 y.bStream ((y.sOff : Int) + 8) = some (setStreamExpectedPrefixEnd y) →
          Mem.load .Mint64 m4 y.bStream ((y.sOff : Int) + 24) = some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) →
          Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m4
            [some (.Vptr y.bStream (Ptrofs.repr y.sOff)),
             some y.dictVal,
             some (.Vint (Wrd.repr 32 y.dictSize)),
             some (.Vptr y.bStream (Ptrofs.repr y.sOff))] →
          Wp (ctx S hS) (setStreamDecodeSpec.Post y
              [.Vptr y.bStream (Ptrofs.repr y.sOff), y.dictVal, .Vint (Wrd.repr 32 y.dictSize)] m₀) n E0
            (.State fn_LZ4_setStreamDecode .Sskip
              (.Kseq (.Ssequence
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
                  6876359183243822094414 T3) (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T13) T3))
                (.Ssequence
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
                    90563687357320386638 T8) (.Eval (.Vint (Wrd.repr 32 0)) T17) T8))
                  (.Sreturn (some (.Eval (.Vint (Wrd.repr 32 1)) T17))))) .Kstop) e m4) := by
      intro m4 hSW4 hK4 hld_pe4 hld_ps4 hL4
      refine wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_))
      -- Step 5: `lz4sd->externalDict = NULL;` (offset 0, `Mptr`)
      have hev_lz4sd4 := ev_loc_of_getElem? hL4 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_ed4 := lv_sd_field (fTy := T3) hev_lz4sd4 foff_sd_extDict
      obtain ⟨m5, hst5⟩ := stream_store_exists (Or.inl rfl) (Or.inl rfl) hSW4 (.Vlong (Wrd.repr 64 0))
      have hu0 := ptrofs_unsigned_sd hsOff_bd (delta := 0) ⟨by omega, by omega⟩
      have hass5 : AssignLoc ge T3 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 0)) .Full
          (.Vlong (Wrd.repr 64 0)) E0 m5 (.Vlong (Wrd.repr 64 0)) :=
        .assign_loc_value (.Vlong (Wrd.repr 64 0)) .Mptr m5 rfl rfl
          (by simp only [Mem.storev, hu0]; exact hst5)
      have hcast_null : semCast (.Vint (Wrd.repr 32 0)) T17 T13 m4 = some (.Vlong (Wrd.repr 64 0)) := rfl
      refine wp_assign_at (C := id) rfl hlv_ed4 (ev_cast (.esr_val _ _) hcast_null) rfl hass5 rfl rfl ?_
      have hL5 : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m5 _ :=
        (loc_store_caller hL4 hst5 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 (link_store hbStream_pos hst5)
      have hSW5 : StreamWritable m5 y.bStream y.sOff := streamWritable_of_store hSW4 hst5
      have hld_ed5 : Mem.load .Mptr m5 y.bStream ((y.sOff : Int) + 0) = some (.Vlong (Wrd.repr 64 0)) :=
        load_of_store hbStream_pos hst5
      have hld_pe5 : Mem.load .Mptr m5 y.bStream ((y.sOff : Int) + 8) = some (setStreamExpectedPrefixEnd y) :=
        stream_load_other (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) hbStream_pos hst5 hld_pe4
      have hld_ps5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 24) = some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst5 hld_ps4
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- Step 6: `lz4sd->extDictSize = 0;` (offset 16, `Mint64`)
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_lz4sd5 := ev_loc_of_getElem? hL5 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_eds5 := lv_sd_field (fTy := T8) hev_lz4sd5 foff_sd_extDictSize
      obtain ⟨m6, hst6⟩ := stream_store_exists (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl))) hSW5
        (.Vlong (Wrd.repr 64 0))
      have hu16 := ptrofs_unsigned_sd hsOff_bd (delta := 16) ⟨by omega, by omega⟩
      have hass6 : AssignLoc ge T8 m5 y.bStream (Ptrofs.repr ((y.sOff : Int) + 16)) .Full
          (.Vlong (Wrd.repr 64 0)) E0 m6 (.Vlong (Wrd.repr 64 0)) :=
        .assign_loc_value (.Vlong (Wrd.repr 64 0)) .Mint64 m6 rfl rfl
          (by simp only [Mem.storev, hu16]; exact hst6)
      refine wp_assign_at (C := id) rfl hlv_eds5 (.esr_val _ _)
        (show semCast (.Vint (Wrd.repr 32 0)) T17 T8 m5 = some (.Vlong (Wrd.repr 64 0)) from rfl)
        hass6 rfl rfl ?_
      have hL6 : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m6 _ :=
        (loc_store_caller hL5 hst6 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint64.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 (link_store hbStream_pos hst6)
      have hld_ed6 : Mem.load .Mptr m6 y.bStream ((y.sOff : Int) + 0) = some (.Vlong (Wrd.repr 64 0)) :=
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (by omega) hbStream_pos hst6 hld_ed5
      have hld_pe6 : Mem.load .Mptr m6 y.bStream ((y.sOff : Int) + 8) = some (setStreamExpectedPrefixEnd y) :=
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) (by omega) hbStream_pos hst6 hld_pe5
      have hld_eds6 : Mem.load .Mint64 m6 y.bStream ((y.sOff : Int) + 16) = some (.Vlong (Wrd.repr 64 0)) := by
        have h := load_of_store hbStream_pos hst6
        simpa [Val.loadResult] using h
      have hld_ps6 : Mem.load .Mint64 m6 y.bStream ((y.sOff : Int) + 24) = some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) :=
        stream_load_other (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst6 hld_ps5
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- Step 7: `return 1;`
      refine wp_det det_return_some ?_
      refine wp_ret_loc' hL6 rfl
        (show semCast (.Vint (Wrd.repr 32 1)) T17 T17 m6 = some (.Vint (Wrd.repr 32 1)) from rfl)
        fun m' hu' hu'' => ?_
      have hmod := ret_modif hL6 hK6 hu' hu''
      have hvb6 : Mem.validBlock m6 y.bStream = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL6.next; bomega
      dsimp only [setStreamDecodeSpec]
      rw [ite_eq_right hneg]
      refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, hmod⟩
      · exact load_unchanged hu'' hvb6 (fun _ _ _ => Or.inl hnb0) hld_ed6
      · exact load_unchanged hu'' hvb6 (fun _ _ _ => Or.inl hnb0) hld_pe6
      · exact load_unchanged hu'' hvb6 (fun _ _ _ => Or.inl hnb0) hld_eds6
      · exact load_unchanged hu'' hvb6 (fun _ _ _ => Or.inl hnb0) hld_ps6
    by_cases hpos : 0 < y.dictSize
    · -- Branch `dictSize > 0`: `(void)0; lz4sd->prefixEnd = (const BYTE*)dictionary + dictSize;`
      have hb_true : boolVal (.Vint (Wrd.repr 32 y.dictSize)) T17 m3 = some true := by
        have hsi : Wrd.signed (Wrd.repr 32 y.dictSize) = y.dictSize :=
          LibMem.signed_repr32 (by omega) (by omega)
        unfold boolVal
        rw [show classifyBool T17 = .i from rfl]
        have hne : Wrd.repr 32 y.dictSize ≠ (Wrd.zero : Wrd 32) := by
          intro heq
          have := congrArg Wrd.signed heq
          rw [hsi] at this
          have hz : Wrd.signed (Wrd.zero : Wrd 32) = 0 := by decide
          omega
        change some (!Wrd.eq (Wrd.repr 32 y.dictSize) (Wrd.zero : Wrd 32)) = some true
        congr 1
        simp only [Bool.not_eq_true', Wrd.eq]
        exact beq_eq_false_iff_ne.mpr hne
      obtain ⟨hdictV, hdict_bd⟩ := hposDict hpos
      refine wp_det (det_val_if (b := true) hb_true) (wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_)))
      refine wp_det det_do ?_
      have hev_lz4sd3 := ev_loc_of_getElem? hL3 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_pe3 := lv_sd_field (fTy := T3) hev_lz4sd3 foff_sd_prefixEnd
      have hev_dict3 := ev_loc_of_getElem? hL3 (x := 1773056465392944269) (ty := T19)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hdict_load : Val.loadResult .Mptr y.dictVal = .Vptr y.bDict (Ptrofs.repr y.dictOff) := by
        rw [hdictV]; rfl
      have hev_dict3' : Cstrategy.EvalSimpleRvalue ge e m3
          (.Ecast (.Evalof (.Evar 1773056465392944269 T19) T19) T3)
          (.Vptr y.bDict (Ptrofs.repr y.dictOff)) :=
        ev_cast hev_dict3 (by simp only [hdict_load]; rfl)
      have hev_pe_val : Cstrategy.EvalSimpleRvalue ge e m3
          (.Ebinop .Oadd (.Ecast (.Evalof (.Evar 1773056465392944269 T19) T19) T3)
            (.Evalof (.Evar 345473050526861 T17) T17) T3)
          (.Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize))) :=
        ev_binop hev_dict3' hev_ds3
          (semAdd_T3_int ge.genvCenv (b := y.bDict) (s := y.dictOff) (d := y.dictSize) ⟨hds_lo, hds_hi⟩ m3)
      obtain ⟨m4, hst4⟩ := stream_store_exists (Or.inl rfl) (Or.inr (Or.inl rfl)) hSW3
        (.Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize)))
      have hu8 := ptrofs_unsigned_sd hsOff_bd (delta := 8) ⟨by omega, by omega⟩
      have hass4 : AssignLoc ge T3 m3 y.bStream (Ptrofs.repr ((y.sOff : Int) + 8)) .Full
          (.Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize))) E0 m4
          (.Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize))) :=
        .assign_loc_value (.Vptr y.bDict (Ptrofs.repr ((y.dictOff : Int) + y.dictSize))) .Mptr m4 rfl rfl
          (by simp only [Mem.storev, hu8]; exact hst4)
      refine wp_assign_at (C := id) rfl hlv_pe3 hev_pe_val rfl hass4 rfl rfl ?_
      have hL4 : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m4 _ :=
        (loc_store_caller hL3 hst4 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 (link_store hbStream_pos hst4)
      have hSW4 : StreamWritable m4 y.bStream y.sOff := streamWritable_of_store hSW3 hst4
      have hld_pe4 : Mem.load .Mptr m4 y.bStream ((y.sOff : Int) + 8) = some (setStreamExpectedPrefixEnd y) := by
        unfold setStreamExpectedPrefixEnd; rw [ite_eq_left hpos]
        exact load_of_store hbStream_pos hst4
      have hld_ps4 : Mem.load .Mint64 m4 y.bStream ((y.sOff : Int) + 24) = some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst4 hld_ps3
      refine wp_det det_val_do ?_
      have hL4' : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m4
          [some (.Vptr y.bStream (Ptrofs.repr y.sOff)),
           some y.dictVal,
           some (.Vint (Wrd.repr 32 y.dictSize)),
           some (.Vptr y.bStream (Ptrofs.repr y.sOff))] := by
        loc_norm at hL4; rw [hdictV] at hL4 ⊢; exact hL4
      exact hAfterPrefixEnd m4 hSW4 hK4 hld_pe4 hld_ps4 hL4'
    · -- Branch `dictSize == 0`: `lz4sd->prefixEnd = (const BYTE*)dictionary;`
      have hzero : y.dictSize = 0 := by omega
      have hb_false : boolVal (.Vint (Wrd.repr 32 y.dictSize)) T17 m3 = some false := by
        rw [hzero]; rfl
      refine wp_det (det_val_if (b := false) hb_false) (wp_det det_do ?_)
      have hev_lz4sd3 := ev_loc_of_getElem? hL3 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_pe3 := lv_sd_field (fTy := T3) hev_lz4sd3 foff_sd_prefixEnd
      have hev_dict3 := ev_loc_of_getElem? hL3 (x := 1773056465392944269) (ty := T19)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hdict_ld : Val.loadResult .Mptr y.dictVal = y.dictVal := by
        rcases hzeroDict hzero with ⟨b, o, hdv⟩ | hdv <;> (rw [hdv]; rfl)
      have hdict_cast : semCast (Val.loadResult .Mptr y.dictVal) T19 T3 m3 = some y.dictVal := by
        rw [hdict_ld]
        rcases hzeroDict hzero with ⟨b, o, hdv⟩ | hdv <;> (rw [hdv]; rfl)
      have hev_pe_val : Cstrategy.EvalSimpleRvalue ge e m3
          (.Ecast (.Evalof (.Evar 1773056465392944269 T19) T19) T3) y.dictVal :=
        ev_cast hev_dict3 hdict_cast
      obtain ⟨m4, hst4⟩ := stream_store_exists (Or.inl rfl) (Or.inr (Or.inl rfl)) hSW3 y.dictVal
      have hu8 := ptrofs_unsigned_sd hsOff_bd (delta := 8) ⟨by omega, by omega⟩
      have hass4 : AssignLoc ge T3 m3 y.bStream (Ptrofs.repr ((y.sOff : Int) + 8)) .Full
          y.dictVal E0 m4 y.dictVal :=
        .assign_loc_value y.dictVal .Mptr m4 rfl rfl (by simp only [Mem.storev, hu8]; exact hst4)
      have hcast_id : semCast y.dictVal T3 T3 m3 = some y.dictVal := by
        rcases hzeroDict hzero with ⟨b, o, hdv⟩ | hdv <;> (rw [hdv]; rfl)
      refine wp_assign_at (C := id) rfl hlv_pe3 hev_pe_val hcast_id hass4 rfl rfl ?_
      have hL4 : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m4 _ :=
        (loc_store_caller hL3 hst4 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 (link_store hbStream_pos hst4)
      have hSW4 : StreamWritable m4 y.bStream y.sOff := streamWritable_of_store hSW3 hst4
      have hld_pe4 : Mem.load .Mptr m4 y.bStream ((y.sOff : Int) + 8) = some (setStreamExpectedPrefixEnd y) := by
        have h := load_of_store hbStream_pos hst4
        unfold setStreamExpectedPrefixEnd; rw [ite_eq_right hpos, hdict_ld] at *
        exact h
      have hld_ps4 : Mem.load .Mint64 m4 y.bStream ((y.sOff : Int) + 24) = some (.Vlong (Wrd.repr 64 y.dictSize.toNat)) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst4 hld_ps3
      refine wp_det det_val_do ?_
      have hL4' : Loc ge fn_LZ4_setStreamDecode e m₀ (streamFootprint y.bStream y.sOff) m4
          [some (.Vptr y.bStream (Ptrofs.repr y.sOff)),
           some y.dictVal,
           some (.Vint (Wrd.repr 32 y.dictSize)),
           some (.Vptr y.bStream (Ptrofs.repr y.sOff))] := by
        loc_norm at hL4
        have hld64 : Val.loadResult .Mint64 y.dictVal = y.dictVal := hdict_ld
        rw [hld64] at hL4
        exact hL4
      exact hAfterPrefixEnd m4 hSW4 hK4 hld_pe4 hld_ps4 hL4'

/-- End-to-end `Transport.SpecOK` for `LZ4_setStreamDecode` (`lib/lz4.c`). -/
theorem LZ4_setStreamDecode_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_setStreamDecode
      (setStreamDecodeSpec.full ge fdC_LZ4_setStreamDecode) :=
  (LZ4_setStreamDecode_body S hS).ok

/-! ## 5. `LZ4_decompress_safe_continue` (rolling contiguous `prefixSize ≥ 64 KiB - 1`) -/

/-- Arguments for `LZ4_decompress_safe_continue(LZ4_streamDecode, source, dest, compressedSize,
    maxOutputSize)` in the contiguous rolling `prefixSize ≥ 64 KiB - 1` mode. -/
structure DecompressContinueArgs where
  x : Decompress64kArgs
  bStream : Block
  sOff : Nat
  extDictVal : Val
  extDictSize : Nat
  prefixSize : Nat

/-- Combined write footprint for `LZ4_decompress_safe_continue`: output buffer `dest` plus the
    32-byte `LZ4_streamDecode_t` state struct. -/
def continueFootprint (y : DecompressContinueArgs) : Mem.LocPred :=
  fun b o => outFootprint y.x b o ∨ streamFootprint y.bStream y.sOff b o

/-- Valid precondition for `LZ4_decompress_safe_continue` in rolling `prefixSize ≥ 64 KiB - 1` mode:
    - `x.partialDecode = false` and `Decompress64kValid m x`,
    - `LZ4_streamDecode` is a writable 32-byte struct disjoint from `outFootprint x`,
    - `lz4sd->prefixSize ≥ 65535`, `lz4sd->prefixEnd == dest`, and `prefixSize + outCap x < 2^64`. -/
def DecompressContinueValid (m : Mem) (y : DecompressContinueArgs) : Prop :=
  y.x.partialDecode = false ∧
  Decompress64kValid m y.x ∧
  StreamWritable m y.bStream y.sOff ∧
  StreamDecodeState m y.bStream y.sOff
    y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize ∧
  65535 ≤ y.prefixSize ∧
  (y.prefixSize : Int) + (outCap y.x : Int) < 2 ^ 64 ∧
  (∀ b o, streamFootprint y.bStream y.sOff b o → ¬ outFootprint y.x b o)

/-- Postcondition for `LZ4_decompress_safe_continue` in rolling `prefixSize ≥ 64 KiB - 1` mode:
    - `ret ≤ 0`: stream state `lz4sd` is **unchanged**,
    - `ret > 0`: `prefixSize` and `prefixEnd` advance by `ret`, `externalDict` and `extDictSize`
      are preserved, and `dest` holds the decoded output `out` (`Lz4DecodesBlock`). -/
def DecompressContinuePost (y : DecompressContinueArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (outCap y.x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4DecodesBlock y.x.prefix64k y.x.srcBytes out ∧
        BytesIn m' y.x.bDst y.x.dstOff out) ∧
    (ret ≤ 0 →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize) ∧
    (0 < ret →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
        y.extDictSize (y.prefixSize + ret.toNat))) ∧
  Modif (continueFootprint y) m m'

def decompressSafeContinueSpec : WP.Spec where
  X := DecompressContinueArgs
  Pre := fun m args y =>
    args = [.Vptr y.bStream (Ptrofs.repr y.sOff),
            .Vptr y.x.bSrc (Ptrofs.repr y.x.srcOff),
            .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff),
            .Vint (Wrd.repr 32 y.x.srcSize),
            .Vint (Wrd.repr 32 y.x.outputSize)] ∧
    DecompressContinueValid m y
  Post := fun y _ m t v m' => DecompressContinuePost y m m' t v

/-- Body proof of `LZ4_decompress_safe_continue` (`lib/lz4.c`) on all inputs in the contiguous
    rolling `prefixSize ≥ 64 KiB - 1` mode. -/
theorem LZ4_decompress_safe_continue_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_continue decompressSafeContinueSpec := by
  rintro m₀ args (y : DecompressContinueArgs)
    ⟨rfl, hpd_f, hValid0, hSW0, hSD0, hps64, hps_bd, hdisj⟩ hflat n
  have hwf₀ : Mem.Wf m₀ := hflat.1
  have hnb0 : y.bStream < m₀.nextblock := hSW0.2.1
  have hbStream_pos : 1 ≤ y.bStream := hSW0.1
  have hsOff_bd : (y.sOff : Int) + 32 < 2 ^ 64 := hSW0.2.2.2.1
  have hvb0_s : Mem.validBlock m₀ y.bStream = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hnb0
  refine wp_entry_loc (c := ctx S hS) entryCheck_safe_continue frameCheck_safe_continue
    rfl hwf₀ fun e m1 hL_entry => ?_
  refine wp_wf_state fun hwf1 => ?_
  have hK1 : PermsGe (fun _ _ => True) m₀ m1 := Loc.pk_entry hL_entry
  have hSW1 : StreamWritable m1 y.bStream y.sOff :=
    streamWritable_of_permsGe hSW0 hK1 (Nat.le_trans (Nat.le_add_right _ _) hL_entry.next)
  have hSD1 : StreamDecodeState m1 y.bStream y.sOff
      y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize :=
    ⟨load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.2.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.2.2⟩
  -- Step 1: `lz4sd = &LZ4_streamDecode->internal_donotuse;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_sd1 := ev_loc_of_getElem? hL_entry (x := 96818090936435788305340583791) (ty := T49)
    (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL_entry (x := 1299204309) (by decide) rfl rfl rfl rfl
    (ev_addrof_internal hev_sd1) rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hSW2 : StreamWritable m2 y.bStream y.sOff := streamWritable_of_store hSW1 hst2
  have hvb1_s : Mem.validBlock m1 y.bStream = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; have := hL_entry.next; bomega
  have hSD2 : StreamDecodeState m2 y.bStream y.sOff
      y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize :=
    ⟨load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.2.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.2.2⟩
  have hValid1 : Decompress64kValid m1 y.x := decompress64kValid_of_entry hwf₀ hL_entry hValid0
  have hValid2 : Decompress64kValid m2 y.x := by
    obtain ⟨hC1, hI, hD, hR, hsL, hsH, hoL, hoH, h64', hpL, hp1, hSV, hOV, hwS, hwD, hDj, hsO, hdO⟩ := hValid1
    have hbDst_lt : y.x.bDst < m₀.nextblock :=
      (block_of_bytesIn hwf₀ hValid0.2.2.2.2.2.2.2.2.2.2.1 (by omega)).2
    refine ⟨?_, hI, hD, hR, hsL, hsH, hoL, hoH, h64', hpL, ?_, ?_, ?_,
      weakValid_of_permsGe hlink2.perm hwS, weakValid_of_permsGe hlink2.perm hwD, hDj, hsO, hdO⟩
    · obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hValid0.1.blocks hwf₀
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · exact load_unchanged hlink2.unch (by simp [Mem.validBlock]; have := hL_entry.next; bomega)
          (fun _ _ _ => by bomega) (hC1.inc32 i hi)
      · exact load_unchanged hlink2.unch (by simp [Mem.validBlock]; have := hL_entry.next; bomega)
          (fun _ _ _ => by bomega) (hC1.dec64 i hi)
      · exact load_unchanged hlink2.unch (by simp [Mem.validBlock]; have := hL_entry.next; bomega)
          (fun _ _ _ => by bomega) hC1.rvlErr
    · exact hlink2.bytesIn hwf1 hp1 fun _ _ _ => by bomega
    · intro hsp
      obtain ⟨hl, hb, hbd⟩ := hSV hsp
      have hbSrc_lt : y.x.bSrc < m₀.nextblock := by
        obtain ⟨_, hb0, _⟩ := hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hsp
        exact (block_of_bytesIn hwf₀ hb0 (by omega)).2
      exact ⟨hl, hlink2.bytesIn hwf1 hb fun _ _ _ => by bomega, hbd⟩
    · intro hop
      obtain ⟨hw, hbd⟩ := hOV hop
      exact ⟨hlink2.rangePerm hwf1 hw fun _ _ _ => trivial, hbd⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwD2, _, _, hdstOff_lt⟩ := hValid2
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 2: `if (lz4sd->prefixSize == 0)` -> false (`prefixSize ≥ 65535`)
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_lz4sd2 := ev_loc_of_getElem? hL2 (x := 1299204309) (ty := T52)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hu24 := ptrofs_unsigned_sd hsOff_bd (delta := 24) ⟨by omega, by omega⟩
  have hu8 := ptrofs_unsigned_sd hsOff_bd (delta := 8) ⟨by omega, by omega⟩
  have hev_ps2 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
        1415057619352872665 T8) T8)
      (.Vlong (Wrd.repr 64 y.prefixSize)) :=
    ev_load (lv_sd_field (fTy := T8) hev_lz4sd2 foff_sd_prefixSize) rfl rfl rfl
      (by simp only [Mem.loadv, hu24]; exact hSD2.2.2.2)
  have hev_ps_eq0 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Oeq (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
        1415057619352872665 T8) T8) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool false) := by
    have h := sem_u64_cmp_i32 ge.genvCenv .Oeq .Ceq (Or.inl ⟨rfl, rfl⟩)
      (a := y.prefixSize) (b := 0) (by omega) (by omega) m2
    rw [show (match Comparison.Ceq with | .Ceq => decide (y.prefixSize = 0) | .Cge => decide (0 ≤ y.prefixSize) | _ => false) = false by
      simp; omega] at h
    exact ev_binop hev_ps2 (.esr_val _ _) h
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ps_eq0) ?_
  refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
  -- Step 3: `else if (lz4sd->prefixEnd == (BYTE*)dest)` -> true
  have hev_pe2 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
        21777512795006681 T3) T3)
      (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) :=
    ev_load (lv_sd_field (fTy := T3) hev_lz4sd2 foff_sd_prefixEnd) rfl rfl rfl
      (by simp only [Mem.loadv, hu8]; exact hSD2.2.1)
  have hev_dest2 := ev_loc_of_getElem? hL2 (x := 24494989) (ty := T19)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hev_pe_eq_dest : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Oeq (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
        21777512795006681 T3) T3)
        (.Ecast (.Evalof (.Evar 24494989 T19) T19) T3) T17)
      (Val.ofBool true) := by
    have h := semEq_T3 ge.genvCenv (m := m2) (b := y.x.bDst) (x := y.x.dstOff) (y := y.x.dstOff)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hwD2 hwD2
    simp only [decide_true] at h
    exact ev_binop hev_pe2 (ev_cast hev_dest2 rfl) h
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_pe_eq_dest) ?_
  refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
  -- Step 4: `if (lz4sd->prefixSize >= (64 * (1 << 10)) - 1)` -> true
  have hev_65535 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
        (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
          (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
        (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
      (.Vint (Wrd.repr 32 65535)) :=
    ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
      (.esr_val _ _) rfl
  have hev_ps_ge64 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Oge (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T52) T52) T10) T10)
        1415057619352872665 T8) T8)
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
            (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T17)
      (Val.ofBool true) := by
    have h := sem_u64_cmp_i32 ge.genvCenv .Oge .Cge (Or.inr ⟨rfl, rfl⟩)
      (a := y.prefixSize) (b := 65535) (by omega) (by omega) m2
    rw [show (match Comparison.Cge with | .Ceq => decide (y.prefixSize = 65535) | .Cge => decide (65535 ≤ y.prefixSize) | _ => false) = true by
      simp; omega] at h
    exact ev_binop hev_ps2 hev_65535 h
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ps_ge64) ?_
  refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
  -- Step 5: `result = LZ4_decompress_safe_withPrefix64k(source, dest, compressedSize, maxOutputSize);`
  have hL2c : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueFootprint y) m2 _ :=
    hL2.mono (fun _ _ h => h.elim)
  csp_call (LZ4_decompress_safe_withPrefix64k_ok S hS hC)
  refine ⟨y.x, ?_, ?_⟩
  · spec_open
    exact ⟨hpd_f, rfl, hValid2⟩
  · intro t' v' m3 hpost3 _
    apply wp_mem_wf; intro hwf3
    dsimp only [decompressSafeWithPrefix64kSpec, Decompress64kPost] at hpost3
    rcases hpost3 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod3⟩
    have hbDst_lt : y.x.bDst < m₀.nextblock :=
      (block_of_bytesIn hwf₀ hValid0.2.2.2.2.2.2.2.2.2.2.1 (by omega)).2
    have hL3 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueFootprint y) m3 _ :=
      (loc_modifies hL2c hmod3.unch fun i _ _ ⟨hEq, _, _⟩ => absurd hEq.symm (by bomega)).mono
        fun b o h => by rcases h with h | h; exact h; exact Or.inl h
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hmod3
    have hSW3 : StreamWritable m3 y.bStream y.sOff :=
      streamWritable_of_permsGe hSW2 hmod3.perm hmod3.unch.nextblock
    have hvb2_s : Mem.validBlock m2 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    have hSD3 : StreamDecodeState m3 y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize := by
      have hszP : MemoryChunk.Mptr.size = 8 := rfl
      have hszI : MemoryChunk.Mint64.size = 8 := rfl
      exact
        ⟨load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.2⟩
    -- Store `result` into local slot 6 (`100218291099`)
    refine wp_set_loc_at' (C := id) rfl hL3 (x := 100218291099) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => ?_
    have hlink4 := local_store_link hst4
    have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
    have hSW4 : StreamWritable m4 y.bStream y.sOff := streamWritable_of_store hSW3 hst4
    have hvb3_s : Mem.validBlock m3 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL3.next; bomega
    have hSD4 : StreamDecodeState m4 y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize :=
      ⟨load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.2⟩
    have hret_ok4 : 0 ≤ ret →
        ret ≤ (outCap y.x : Int) ∧
        ∃ out : List UInt8,
          out.length = ret.toNat ∧
          Lz4DecodesBlock y.x.prefix64k y.x.srcBytes out ∧
          BytesIn m4 y.x.bDst y.x.dstOff out := by
      intro hge
      obtain ⟨hcap, out, hlen, hdec, hout3⟩ := hret_ok hge
      unfold DecodesSpec at hdec; rw [hpd_f] at hdec; simp only [Bool.false_eq_true, ite_false] at hdec
      exact ⟨hcap, out, hlen, hdec, hlink4.bytesIn hwf3 hout3 fun _ _ _ => by bomega⟩
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- Step 6: `if (result <= 0) return result;`
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_res4 := ev_loc_of_getElem? hL4 (x := 100218291099) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_le0 : Cstrategy.EvalSimpleRvalue ge e m4
        (.Ebinop .Ole (.Evalof (.Evar 100218291099 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool (decide (ret ≤ 0))) :=
      ev_binop hev_res4 (.esr_val _ _)
        (sem_i32_cmp ge.genvCenv .Ole .Cle (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (a := ret) (b := 0) ⟨hret_lo, hret_hi⟩ ⟨by omega, by omega⟩ m4)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_le0) ?_
    by_cases hle0 : ret ≤ 0
    · -- Error or empty block (`ret ≤ 0`): `return result;` with stream state preserved!
      rw [show decide (ret ≤ 0) = true by simp [hle0]]
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_res4) ?_
      refine wp_ret_loc' hL4 rfl
        (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m4 = some (.Vint (Wrd.repr 32 ret)) from rfl)
        fun m' hu' hu'' => ?_
      have hmod := ret_modif hL4 hK4 hu' hu''
      have hvb4_s : Mem.validBlock m4 y.bStream = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL4.next; bomega
      have hvb4_d : Mem.validBlock m4 y.x.bDst = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL4.next; bomega
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge => ?_, fun _ => ?_, fun hpos => by omega⟩, hmod⟩
      · obtain ⟨hcap, out, hlen, hdec, hout4⟩ := hret_ok4 hge
        exact ⟨hcap, out, hlen, hdec,
          Mem.loadbytes_unchangedOn hu'' hvb4_d (fun _ _ _ => Or.inl hbDst_lt) hout4⟩
      · exact ⟨load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.2.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.2.2⟩
    · -- Success with `ret > 0`: update `prefixSize += (size_t)result` and `prefixEnd += result`!
      have hpos : 0 < ret := by omega
      obtain ⟨hcap_ret, out, hlen_ret, hdec_ret, hout4⟩ := hret_ok4 (by omega)
      rw [show decide (ret ≤ 0) = false by simp [hle0]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- Step 7: `lz4sd->prefixSize += (size_t)result;` (offset 24, `Mint64`)
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_lz4sd4 := ev_loc_of_getElem? hL4 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_ps4 := lv_sd_field (fTy := T8) hev_lz4sd4 foff_sd_prefixSize
      have hderef_ps4 : DerefLoc ge T8 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full E0
          (.Vlong (Wrd.repr 64 y.prefixSize)) :=
        .deref_loc_value .Mint64 (.Vlong (Wrd.repr 64 y.prefixSize)) rfl rfl
          (by simp only [Mem.loadv, hu24]; exact hSD4.2.2.2)
      have hcast_ret : semCast (.Vint (Wrd.repr 32 ret)) T17 T8 m4 =
          some (.Vlong (Wrd.repr 64 ret.toNat)) := by
        have hsi : Wrd.signed (Wrd.repr 32 ret) = ret := LibMem.signed_repr32 (by omega) (by omega)
        simp only [semCast, classifyCast, T17, T8, castIntLong, hsi]
        congr 1; congr 1; congr 1; omega
      have hadd_ps : semBinaryOperation ge.genvCenv .Oadd
          (.Vlong (Wrd.repr 64 y.prefixSize)) T8
          (.Vlong (Wrd.repr 64 ret.toNat)) T8 m4 =
          some (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) := by
        unfold semBinaryOperation semAdd
        rw [show classifyAdd T8 T8 = .default from rfl]
        unfold semBinarith
        rw [show classifyBinarith T8 T8 = .l .Unsigned from rfl]
        dsimp only [binarithType]
        have hc1 : semCast (.Vlong (Wrd.repr 64 y.prefixSize)) T8 (.Tlong .Unsigned noattr) m4 =
            some (.Vlong (Wrd.repr 64 y.prefixSize)) := rfl
        have hc2 : semCast (.Vlong (Wrd.repr 64 ret.toNat)) T8 (.Tlong .Unsigned noattr) m4 =
            some (.Vlong (Wrd.repr 64 ret.toNat)) := rfl
        rw [hc1, hc2]; dsimp only
        congr 1; congr 1
        simpa [Int.natCast_add] using add_repr (w := 64) (y.prefixSize : Int) (ret.toNat : Int)
      obtain ⟨m5, hst5⟩ := stream_store_exists (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) hSW4
        (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat)))
      have hass5 : AssignLoc ge T8 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full
          (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) E0 m5
          (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) :=
        .assign_loc_value (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) .Mint64 m5 rfl rfl
          (by simp only [Mem.storev, hu24]; exact hst5)
      refine wp_assignop_at (C := id) rfl hlv_ps4 hderef_ps4 (ev_cast hev_res4 hcast_ret)
        hadd_ps rfl hass5 rfl rfl ?_
      have hL5 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueFootprint y) m5 _ :=
        (loc_store_caller hL4 hst5 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint64.size = 8 := rfl; exact Or.inr ⟨rfl, by omega, by omega⟩
      have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 (link_store hbStream_pos hst5)
      have hSW5 : StreamWritable m5 y.bStream y.sOff := streamWritable_of_store hSW4 hst5
      have hld_ed5 : Mem.load .Mptr m5 y.bStream ((y.sOff : Int) + 0) = some y.extDictVal :=
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (by omega) hbStream_pos hst5 hSD4.1
      have hld_pe5 : Mem.load .Mptr m5 y.bStream ((y.sOff : Int) + 8) =
          some (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) :=
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (by omega) hbStream_pos hst5 hSD4.2.1
      have hld_eds5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 16) =
          some (.Vlong (Wrd.repr 64 y.extDictSize)) :=
        stream_load_other (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (by omega) hbStream_pos hst5 hSD4.2.2.1
      have hld_ps5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 24) =
          some (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) := by
        have h := load_of_store hbStream_pos hst5
        simpa [Val.loadResult] using h
      have hlink5 := link_store hbStream_pos hst5
      have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
      have hout5 : BytesIn m5 y.x.bDst y.x.dstOff out :=
        hlink5.bytesIn hwf4 hout4 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mint64.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- Step 8: `lz4sd->prefixEnd += result;` (offset 8, `Mptr`)
      refine wp_det det_do ?_
      have hev_lz4sd5 := ev_loc_of_getElem? hL5 (x := 1299204309) (ty := T52)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hev_res5 := ev_loc_of_getElem? hL5 (x := 100218291099) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_pe5 := lv_sd_field (fTy := T3) hev_lz4sd5 foff_sd_prefixEnd
      have hderef_pe5 : DerefLoc ge T3 m5 y.bStream (Ptrofs.repr ((y.sOff : Int) + 8)) .Full E0
          (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) :=
        .deref_loc_value .Mptr (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) rfl rfl
          (by simp only [Mem.loadv, hu8]; exact hld_pe5)
      have hadd_pe := semAdd_T3_int ge.genvCenv (b := y.x.bDst) (s := y.x.dstOff) (d := ret)
        ⟨hret_lo, hret_hi⟩ m5
      obtain ⟨m6, hst6⟩ := stream_store_exists (Or.inl rfl) (Or.inr (Or.inl rfl)) hSW5
        (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
      have hass6 : AssignLoc ge T3 m5 y.bStream (Ptrofs.repr ((y.sOff : Int) + 8)) .Full
          (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) E0 m6
          (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) :=
        .assign_loc_value (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) .Mptr m6 rfl rfl
          (by simp only [Mem.storev, hu8]; exact hst6)
      refine wp_assignop_at (C := id) rfl hlv_pe5 hderef_pe5 hev_res5 hadd_pe rfl hass6 rfl rfl ?_
      have hL6 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueFootprint y) m6 _ :=
        (loc_store_caller hL5 hst6 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact Or.inr ⟨rfl, by omega, by omega⟩
      have hK6 : PermsGe (fun _ _ => True) m₀ m6 := pk_link hK5 (link_store hbStream_pos hst6)
      have hld_ed6 : Mem.load .Mptr m6 y.bStream ((y.sOff : Int) + 0) = some y.extDictVal :=
        stream_load_other (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) hbStream_pos hst6 hld_ed5
      have hld_pe6 : Mem.load .Mptr m6 y.bStream ((y.sOff : Int) + 8) =
          some (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) :=
        load_of_store hbStream_pos hst6
      have hld_eds6 : Mem.load .Mint64 m6 y.bStream ((y.sOff : Int) + 16) =
          some (.Vlong (Wrd.repr 64 y.extDictSize)) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (by omega) hbStream_pos hst6 hld_eds5
      have hld_ps6 : Mem.load .Mint64 m6 y.bStream ((y.sOff : Int) + 24) =
          some (.Vlong (Wrd.repr 64 (y.prefixSize + ret.toNat))) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst6 hld_ps5
      have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
      have hlink6 := link_store hbStream_pos hst6
      have hout6 : BytesIn m6 y.x.bDst y.x.dstOff out :=
        hlink6.bytesIn hwf5 hout5 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mptr.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
      -- Step 9: `return result;`
      have hev_res6 := ev_loc_of_getElem? hL6 (x := 100218291099) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl rfl
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_res6) ?_
      refine wp_ret_loc' hL6 rfl
        (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m6 = some (.Vint (Wrd.repr 32 ret)) from rfl)
        fun m' hu' hu'' => ?_
      have hmod := ret_modif hL6 hK6 hu' hu''
      have hvb6_s : Mem.validBlock m6 y.bStream = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL6.next; bomega
      have hvb6_d : Mem.validBlock m6 y.x.bDst = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL6.next; bomega
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun _ => ?_, fun hle => by omega, fun _ => ?_⟩, hmod⟩
      · exact ⟨hcap_ret, out, hlen_ret, hdec_ret,
          Mem.loadbytes_unchangedOn hu'' hvb6_d (fun _ _ _ => Or.inl hbDst_lt) hout6⟩
      · exact ⟨load_unchanged hu'' hvb6_s (fun _ _ _ => Or.inl hnb0) hld_ed6,
               load_unchanged hu'' hvb6_s (fun _ _ _ => Or.inl hnb0) hld_pe6,
               load_unchanged hu'' hvb6_s (fun _ _ _ => Or.inl hnb0) hld_eds6,
               load_unchanged hu'' hvb6_s (fun _ _ _ => Or.inl hnb0) hld_ps6⟩

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_continue` (`lib/lz4.c`) on all inputs
    in the contiguous rolling `prefixSize ≥ 64 KiB - 1` mode. -/
theorem LZ4_decompress_safe_continue_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_continue
      (decompressSafeContinueSpec.full ge fdC_LZ4_decompress_safe_continue) :=
  (LZ4_decompress_safe_continue_body S hS hC).ok

end Lz4Proof
