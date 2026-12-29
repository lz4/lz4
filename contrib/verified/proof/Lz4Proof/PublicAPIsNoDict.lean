import Lz4Proof.DecompressNoDict.Entry
import Lz4Proof.PublicAPIs

/-!
# Verification of Public LZ4 Block Decoder APIs (`noDict` & `withSmallPrefix` paths)

Extends `Lz4Proof/PublicAPIs.lean` (which covers the `≥ 64 KiB - 1` contiguous prefix path) to
all remaining non-extDict modes of the public dictionary and streaming decoder APIs directly on
unmodified `lib/lz4.c`, on **all inputs** (valid and malicious):

- `LZ4_decompress_safe_usingDict`:
  - `dictSize < 0` → returns `-1` with pure memory,
  - `dictSize == 0` (arbitrary `dictStart`, including `NULL`) → delegates to `LZ4_decompress_safe`,
  - `0 < dictSize < 65535` with contiguous prefix `dictStart + dictSize == dest` →
    delegates to `LZ4_decompress_safe_withSmallPrefix`.
- `LZ4_decompress_safe_partial_usingDict`:
  - same three branches (`dictSize < 0`, `dictSize == 0`, `0 < dictSize < 65535` contiguous).
- `LZ4_decompress_safe_continue`:
  - initial call `prefixSize == 0` (arbitrary `prefixEnd`, including `NULL`) →
    delegates to `LZ4_decompress_safe`, preserves `lz4sd` on `ret ≤ 0`, and sets
    `prefixSize = ret`, `prefixEnd = dest + ret` on `ret > 0`,
  - rolling contiguous small-prefix call `0 < prefixSize < 65535`, `prefixEnd == dest`,
    `extDictSize == 0` → delegates to `LZ4_decompress_safe_withSmallPrefix`, preserves `lz4sd`
    on `ret ≤ 0`, and advances `prefixSize += ret`, `prefixEnd += ret` on `ret > 0`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open Lz4Proof.DecompressNoDict
open Lz4Proof.Decompress64k (ev_loc_of_getElem? semAdd_T3_int local_store_link wp_mem_wf)

set_option maxRecDepth 400000

/-! ## Shared helpers for `DecompressNoDictValid` preservation -/

private theorem bytesIn_empty_nd (m : Mem) (b : Block) (o : Int) : BytesIn m b o [] := by
  unfold BytesIn Mem.loadbytes
  simp [Mem.rangePerm, Mem.getN]

private theorem decompressNoDictValid_of_link {m₀ m1 : Mem} {x : DecompressNoDictArgs}
    (hwf₀ : Mem.Wf m₀)
    (hunch : Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m₀ m1)
    (hperm : PermsGe (fun _ _ => True) m₀ m1)
    (hValid0 : DecompressNoDictValid m₀ x) :
    DecompressNoDictValid m1 x := by
  have hlink : Link (fun b _ => b < m₀.nextblock) (fun _ _ => True) m₀ m1 := ⟨hunch, hperm⟩
  obtain ⟨hC0, hI, hD, hR, hsL, hsH, hoL, hoH, hpl, hp0, hSV, hOV, hwS, hwD, hwLow, hDj, hsO, hdO⟩ := hValid0
  refine ⟨?_, hI, hD, hR, hsL, hsH, hoL, hoH, hpl, ?_, ?_, ?_,
    weakValid_of_permsGe hperm hwS, weakValid_of_permsGe hperm hwD,
    weakValid_of_permsGe hperm hwLow, hDj, hsO, hdO⟩
  · obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC0.blocks hwf₀
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact load_unchanged hunch (by simp [Mem.validBlock]; exact hInc_lt)
        (fun _ _ _ => hInc_lt) (hC0.inc32 i hi)
    · exact load_unchanged hunch (by simp [Mem.validBlock]; exact hDec_lt)
        (fun _ _ _ => hDec_lt) (hC0.dec64 i hi)
    · exact load_unchanged hunch (by simp [Mem.validBlock]; exact hRvl_lt)
        (fun _ _ _ => hRvl_lt) hC0.rvlErr
  · by_cases hpe : x.prefixBytes = []
    · rw [hpe]; exact bytesIn_empty_nd _ _ _
    · have hpos : 0 < x.prefixBytes.length := by
        cases h : x.prefixBytes with
        | nil => exact absurd h hpe
        | cons _ _ => simp
      have hlt := (block_of_bytesIn hwf₀ hp0 hpos).2
      exact hlink.bytesIn hwf₀ hp0 fun _ _ _ => hlt
  · intro hsp
    obtain ⟨hl, hb, hbd⟩ := hSV hsp
    have hlt := (block_of_bytesIn hwf₀ hb (by omega)).2
    exact ⟨hl, hlink.bytesIn hwf₀ hb fun _ _ _ => hlt, hbd⟩
  · intro hop
    obtain ⟨hw, hbd⟩ := hOV hop
    exact ⟨hlink.rangePerm hwf₀ hw fun _ _ _ => trivial, hbd⟩

private theorem decompressNoDictValid_of_entry {f : CompCert.Function} {e : CEnv}
    {m₀ m1 : Mem} {vs : List (Option Val)} {x : DecompressNoDictArgs}
    (hwf₀ : Mem.Wf m₀) (hL_entry : Loc ge f e m₀ (fun _ _ => False) m1 vs)
    (hValid0 : DecompressNoDictValid m₀ x) :
    DecompressNoDictValid m1 x :=
  decompressNoDictValid_of_link hwf₀
    (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h, fun f => f⟩)
    (Loc.pk_entry hL_entry) hValid0

private theorem outFootprint_block_lt {m₀ : Mem} {x : DecompressNoDictArgs}
    (hwf₀ : Mem.Wf m₀) (hValid0 : DecompressNoDictValid m₀ x)
    {b : Block} {o : Int} (hf : DecompressNoDict.outFootprint x b o) :
    b < m₀.nextblock := by
  rcases hf with ⟨rfl, h1, h2⟩
  by_cases hop : 0 < x.outputSize
  · exact (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hop).1 (by omega)).2
  · have hcap0 : DecompressNoDict.outCap x = 0 := by unfold DecompressNoDict.outCap; simp [hop]
    rw [hcap0] at h2; omega

private theorem cast_i32_to_u64_nonneg (m : Mem) {d : Int} (hd0 : 0 ≤ d) (hdhi : d < 2 ^ 31) :
    semCast (.Vint (Wrd.repr 32 d)) T17 T8 m = some (.Vlong (Wrd.repr 64 d.toNat)) := by
  have hsi : Wrd.signed (Wrd.repr 32 d) = d := LibMem.signed_repr32 (by omega) (by omega)
  simp only [semCast, classifyCast, T17, T8, castIntLong, hsi]
  congr 1; congr 1; congr 1; omega

/-! ## 1. `LZ4_decompress_safe_usingDict` (`dictSize < 0`, `dictSize == 0`, `0 < dictSize < 65535`) -/

/-- Arguments for `LZ4_decompress_safe_usingDict(source, dest, compressedSize, maxOutputSize,
    dictStart, dictSize)` covering `dictSize < 0`, `dictSize == 0` (with arbitrary `dictStart`,
    including `NULL`), and `0 < dictSize < 65535` (contiguous small prefix). -/
structure DecompressUsingDictNoDictArgs where
  x : DecompressNoDictArgs
  dictVal : Val
  dictSize : Int

/-- Valid precondition for `LZ4_decompress_safe_usingDict` in the `dictSize < 0`, `dictSize == 0`,
    and `0 < dictSize < 65535` contiguous prefix modes. -/
def DecompressUsingDictNoDictValid (m : Mem) (y : DecompressUsingDictNoDictArgs) : Prop :=
  -2 ^ 31 ≤ y.dictSize ∧ y.dictSize < 2 ^ 31 ∧
  Val.loadResult .Mptr y.dictVal = y.dictVal ∧
  (y.dictSize < 0 ∨
    (y.dictSize = 0 ∧
     y.x.partialDecode = false ∧
     y.x.prefixBytes = [] ∧
     DecompressNoDictValid m y.x) ∨
    (0 < y.dictSize ∧ y.dictSize < 65535 ∧
     y.x.partialDecode = false ∧
     y.dictSize = (y.x.prefixBytes.length : Int) ∧
     y.dictVal = .Vptr y.x.bDst (Ptrofs.repr (lowPrefixOff y.x)) ∧
     DecompressNoDictValid m y.x))

/-- Postcondition for `LZ4_decompress_safe_usingDict` (`noDict` / `withSmallPrefix`):
    - if `dictSize < 0`: returns `-1` with pure memory (`Pure m m'`);
    - otherwise (`dictSize == 0` or `0 < dictSize < 65535` contiguous): full `DecompressNoDictPost`. -/
def DecompressUsingDictNoDictPost (y : DecompressUsingDictNoDictArgs) (m m' : Mem)
    (t : Trace) (v : Val) : Prop :=
  if y.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressNoDictPost y.x m m' t v

def decompressSafeUsingDictNoDictSpec : WP.Spec where
  X := DecompressUsingDictNoDictArgs
  Pre := fun m args y =>
    args = [.Vptr y.x.bSrc (Ptrofs.repr y.x.srcOff),
            .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff),
            .Vint (Wrd.repr 32 y.x.srcSize),
            .Vint (Wrd.repr 32 y.x.outputSize),
            y.dictVal,
            .Vint (Wrd.repr 32 y.dictSize)] ∧
    DecompressUsingDictNoDictValid m y
  Post := fun y _ m t v m' => DecompressUsingDictNoDictPost y m m' t v

/-- Body proof of `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) on **all inputs** for
    `dictSize < 0`, `dictSize == 0` (arbitrary `dictStart`, including `NULL`), and
    `0 < dictSize < 65535` contiguous prefix. -/
theorem LZ4_decompress_safe_usingDict_noDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_usingDict decompressSafeUsingDictNoDictSpec := by
  rintro m₀ args (y : DecompressUsingDictNoDictArgs) ⟨rfl, hds_lo, hds_hi, hdict_ld, hcases⟩ hflat n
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
  rcases hcases with hneg | ⟨hds0, hpd_f, hpre_empty, hValid0⟩ |
    ⟨hds_pos, hds_lt64, hpd_f, hds_eq, hdict_ptr, hValid0⟩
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
    show DecompressUsingDictNoDictPost y m₀ m' E0 (.Vint (Wrd.repr 32 (-1)))
    unfold DecompressUsingDictNoDictPost
    rw [ite_eq_left hneg]
    exact ⟨rfl, rfl, hmod⟩
  · -- Branch `dictSize == 0`: `return LZ4_decompress_safe(source, dest, compressedSize, maxOutputSize);`
    have hnotneg : ¬ y.dictSize < 0 := by omega
    rw [show decide (y.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool true) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := y.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (y.dictSize = 0) = true by simp [hds0]] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    have hValid1 : DecompressNoDictValid m1 y.x := decompressNoDictValid_of_entry hwf₀ hL_entry hValid0
    have hL0 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (DecompressNoDict.outFootprint y.x) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 25389334373167405746942057370898287 T47) T47)
        (.Vptr LZ4_decompress_safe_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_entry.get_none (by decide)) symb_LZ4_decompress_safe) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL_entry (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dst := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL_entry (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_osz := ev_loc_of_getElem? hL_entry (x := 370948863495219461100182) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe) (sp := decompressSafeSpec)
      (C := id) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dst rfl (evl_cons hev_csz rfl (evl_cons hev_osz rfl evl_nil))))
      (findFunct_ptr fptr_LZ4_decompress_safe) rfl
      (LZ4_decompress_safe_ok S hS hC) ?_
    refine ⟨y.x, ⟨hpd_f, hpre_empty, rfl, hValid1⟩, fun t' v' m2 hpost2 _ => ?_⟩
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressSafeSpec, DecompressNoDictPost] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    have hL2 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (DecompressNoDict.outFootprint y.x) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    refine wp_ret_loc' hL2 rfl
      (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    show DecompressUsingDictNoDictPost y m₀ m' E0 (.Vint (Wrd.repr 32 ret))
    unfold DecompressUsingDictNoDictPost
    rw [ite_eq_right hnotneg]
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hcap, out, hlen, hdec, hout⟩ := hret_ok hge0
    refine ⟨hcap, out, hlen, hdec, ?_⟩
    by_cases hout_e : out = []
    · subst hout_e; exact bytesIn_empty_nd _ _ _
    · have hp : 0 < y.x.outputSize := by
        by_cases hnp : 0 < y.x.outputSize
        · exact hnp
        · exfalso
          have hcap0 : DecompressNoDict.outCap y.x = 0 := by unfold DecompressNoDict.outCap; simp [hnp]
          exact hout_e (List.eq_nil_of_length_eq_zero (by omega))
      have hbDst_lt : y.x.bDst < m₀.nextblock :=
        (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hp).1 (by omega)).2
      exact hlink'.bytesIn hwf2 hout fun _ _ _ => Or.inl hbDst_lt
  · -- Branch `0 < dictSize < 65535` contiguous prefix: `LZ4_decompress_safe_withSmallPrefix`
    have hnotneg : ¬ y.dictSize < 0 := by omega
    rw [show decide (y.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 2: `if (dictSize == 0)` -> false
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := y.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (y.dictSize = 0) = false by simp; omega] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 3: `(void)0;`
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_))
    -- Step 4: `if (dictStart + dictSize == dest)` -> true
    refine wp_det det_seq (wp_det det_if ?_)
    have hValid1 : DecompressNoDictValid m1 y.x := decompressNoDictValid_of_entry hwf₀ hL_entry hValid0
    have ⟨_, _, _, _, _, _, _, _, hpl, _, _, _, _, hwD1, _, _, _, hdstOff_lt⟩ := hValid1
    have hev_dict : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 26296639336793229 T19) T19)
        (.Vptr y.x.bDst (Ptrofs.repr (lowPrefixOff y.x))) := by
      have hL' := hL_entry; rw [hdict_ptr] at hL'
      exact ev_loc_of_getElem? hL' (x := 26296639336793229) (ty := T19)
        (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dest := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_add : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
        (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) := by
      have ha := semAdd_T19_i32 ge.genvCenv (m := m1) (b := y.x.bDst)
        (base := lowPrefixOff y.x) (d := y.dictSize) ⟨hds_lo, hds_hi⟩
      rw [show (lowPrefixOff y.x : Int) + y.dictSize = (y.x.dstOff : Int) by
        unfold lowPrefixOff; omega] at ha
      exact ev_binop hev_dict hev_ds ha
    have hev_eq_dest : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
          (.Evalof (.Evar 24494989 T19) T19) T17)
        (Val.ofBool true) :=
      ev_binop hev_add hev_dest (semEq_T19_refl ge.genvCenv (by omega) hwD1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_dest) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    -- Step 5: `if (dictSize >= 65535)` -> false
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
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oge .Cge (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        (a := y.dictSize) (b := 65535) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (65535 ≤ y.dictSize) = false by simp; omega] at h
      exact ev_binop hev_ds hev_65535 h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 6: `(void)0; return LZ4_decompress_safe_withSmallPrefix(..., (size_t)dictSize);`
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq (wp_det det_return_some ?_)))
    have hL0 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (DecompressNoDict.outFootprint y.x) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 2501294638137721512423565625888336371647777369723052815608729455 T57) T57)
        (.Vptr LZ4_decompress_safe_withSmallPrefix_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_entry.get_none (by decide)) symb_LZ4_decompress_safe_withSmallPrefix) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL_entry (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL_entry (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_osz := ev_loc_of_getElem? hL_entry (x := 370948863495219461100182) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ps : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ecast (.Evalof (.Evar 345473050526861 T17) T17) T8)
        (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) := by
      have hc := cast_i32_to_u64_nonneg m1 (d := y.dictSize) (by omega) (by omega)
      rw [show y.dictSize.toNat = y.x.prefixBytes.length by omega] at hc
      exact ev_cast hev_ds hc
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_withSmallPrefix)
      (sp := decompressSafeWithSmallPrefixSpec) (C := id) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dest rfl (evl_cons hev_csz rfl
        (evl_cons hev_osz rfl (evl_cons hev_ps rfl evl_nil)))))
      (findFunct_ptr fptr_LZ4_decompress_safe_withSmallPrefix) rfl
      (LZ4_decompress_safe_withSmallPrefix_ok S hS hC) ?_
    refine ⟨y.x, ⟨hpd_f, rfl, hValid1⟩, fun t' v' m2 hpost2 _ => ?_⟩
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressSafeWithSmallPrefixSpec, DecompressNoDictPost] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    have hL2 : Loc ge fn_LZ4_decompress_safe_usingDict e m₀ (DecompressNoDict.outFootprint y.x) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    refine wp_ret_loc' hL2 rfl
      (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    show DecompressUsingDictNoDictPost y m₀ m' E0 (.Vint (Wrd.repr 32 ret))
    unfold DecompressUsingDictNoDictPost
    rw [ite_eq_right hnotneg]
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hcap, out, hlen, hdec, hout⟩ := hret_ok hge0
    refine ⟨hcap, out, hlen, hdec, ?_⟩
    by_cases hout_e : out = []
    · subst hout_e; exact bytesIn_empty_nd _ _ _
    · have hp : 0 < y.x.outputSize := by
        by_cases hnp : 0 < y.x.outputSize
        · exact hnp
        · exfalso
          have hcap0 : DecompressNoDict.outCap y.x = 0 := by unfold DecompressNoDict.outCap; simp [hnp]
          exact hout_e (List.eq_nil_of_length_eq_zero (by omega))
      have hbDst_lt : y.x.bDst < m₀.nextblock :=
        (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hp).1 (by omega)).2
      exact hlink'.bytesIn hwf2 hout fun _ _ _ => Or.inl hbDst_lt

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) on **all
    inputs** for `dictSize < 0`, `dictSize == 0` (including `dictStart == NULL`), and
    `0 < dictSize < 65535` contiguous prefix. -/
theorem LZ4_decompress_safe_usingDict_noDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_usingDict
      (decompressSafeUsingDictNoDictSpec.full ge fdC_LZ4_decompress_safe_usingDict) :=
  (LZ4_decompress_safe_usingDict_noDict_body S hS hC).ok

/-! ## 2. `LZ4_decompress_safe_partial_usingDict` (`dictSize < 0`, `dictSize == 0`, `0 < dictSize < 65535`) -/

/-- Arguments for `LZ4_decompress_safe_partial_usingDict(source, dest, compressedSize,
    targetOutputSize, dstCapacity, dictStart, dictSize)` in the `dictSize < 0`, `dictSize == 0`,
    and `0 < dictSize < 65535` contiguous prefix modes. -/
structure DecompressPartialUsingDictNoDictArgs where
  y : DecompressPartialNoDictArgs
  dictVal : Val
  dictSize : Int

def DecompressPartialNoDictValid (m : Mem) (y : DecompressPartialNoDictArgs) : Prop :=
  -2 ^ 31 ≤ y.targetOutputSize ∧ y.targetOutputSize < 2 ^ 31 ∧
  -2 ^ 31 ≤ y.dstCapacity ∧ y.dstCapacity < 2 ^ 31 ∧
  DecompressNoDictValid m y.toGeneric

def DecompressPartialUsingDictNoDictValid (m : Mem) (z : DecompressPartialUsingDictNoDictArgs) : Prop :=
  -2 ^ 31 ≤ z.dictSize ∧ z.dictSize < 2 ^ 31 ∧
  Val.loadResult .Mptr z.dictVal = z.dictVal ∧
  (z.dictSize < 0 ∨
    (z.dictSize = 0 ∧
     z.y.prefixBytes = [] ∧
     DecompressPartialNoDictValid m z.y) ∨
    (0 < z.dictSize ∧ z.dictSize < 65535 ∧
     z.dictSize = (z.y.prefixBytes.length : Int) ∧
     z.dictVal = .Vptr z.y.bDst (Ptrofs.repr (lowPrefixOff z.y.toGeneric)) ∧
     DecompressPartialNoDictValid m z.y))

def DecompressPartialUsingDictNoDictPost (z : DecompressPartialUsingDictNoDictArgs) (m m' : Mem)
    (t : Trace) (v : Val) : Prop :=
  if z.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressNoDictPost z.y.toGeneric m m' t v

def decompressSafePartialUsingDictNoDictSpec : WP.Spec where
  X := DecompressPartialUsingDictNoDictArgs
  Pre := fun m args z =>
    args = [.Vptr z.y.bSrc (Ptrofs.repr z.y.srcOff),
            .Vptr z.y.bDst (Ptrofs.repr z.y.dstOff),
            .Vint (Wrd.repr 32 z.y.srcSize),
            .Vint (Wrd.repr 32 z.y.targetOutputSize),
            .Vint (Wrd.repr 32 z.y.dstCapacity),
            z.dictVal,
            .Vint (Wrd.repr 32 z.dictSize)] ∧
    DecompressPartialUsingDictNoDictValid m z
  Post := fun z _ m t v m' => DecompressPartialUsingDictNoDictPost z m m' t v

/-- Body proof of `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`) on **all inputs** for
    `dictSize < 0`, `dictSize == 0` (including `dictStart == NULL`), and `0 < dictSize < 65535`
    contiguous prefix. -/
theorem LZ4_decompress_safe_partial_usingDict_noDict_body (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_partial_usingDict
      decompressSafePartialUsingDictNoDictSpec := by
  rintro m₀ args (z : DecompressPartialUsingDictNoDictArgs) ⟨rfl, hds_lo, hds_hi, hdict_ld, hcases⟩ hflat n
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
  rcases hcases with hneg | ⟨hds0, hpre_empty, htLo, htHi, hdLo, hdHi, hValid0⟩ |
    ⟨hds_pos, hds_lt64, hds_eq, hdict_ptr, htLo, htHi, hdLo, hdHi, hValid0⟩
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
    show DecompressPartialUsingDictNoDictPost z m₀ m' E0 (.Vint (Wrd.repr 32 (-1)))
    unfold DecompressPartialUsingDictNoDictPost
    rw [ite_eq_left hneg]
    exact ⟨rfl, rfl, hmod⟩
  · -- Branch `dictSize == 0`: `return LZ4_decompress_safe_partial(...);`
    have hnotneg : ¬ z.dictSize < 0 := by omega
    rw [show decide (z.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool true) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := z.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (z.dictSize = 0) = true by simp [hds0]] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
    have hValid1 : DecompressNoDictValid m1 z.y.toGeneric :=
      decompressNoDictValid_of_entry hwf₀ hL_entry hValid0
    have hL0 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀
        (DecompressNoDict.outFootprint z.y.toGeneric) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 7778911591573434423983058121806968946353881239407 T46) T46)
        (.Vptr LZ4_decompress_safe_partial_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_entry.get_none (by decide)) symb_LZ4_decompress_safe_partial) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL_entry (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dst := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL_entry (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_to := ev_loc_of_getElem? hL_entry (x := 97242018872090810406416790173) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dc := ev_loc_of_getElem? hL_entry (x := 113513845048601073421) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_partial)
      (sp := decompressSafePartialSpec) (C := id) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dst rfl (evl_cons hev_csz rfl
        (evl_cons hev_to rfl (evl_cons hev_dc rfl evl_nil)))))
      (findFunct_ptr fptr_LZ4_decompress_safe_partial) rfl
      (LZ4_decompress_safe_partial_ok S hS hC) ?_
    refine ⟨z.y, ⟨hpre_empty, rfl, htLo, htHi, hdLo, hdHi, hValid1⟩, fun t' v' m2 hpost2 _ => ?_⟩
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressSafePartialSpec, DecompressNoDictPost] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    have hL2 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀
        (DecompressNoDict.outFootprint z.y.toGeneric) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    refine wp_ret_loc' hL2 rfl
      (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    show DecompressPartialUsingDictNoDictPost z m₀ m' E0 (.Vint (Wrd.repr 32 ret))
    unfold DecompressPartialUsingDictNoDictPost
    rw [ite_eq_right hnotneg]
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hcap, out, hlen, hdec, hout⟩ := hret_ok hge0
    refine ⟨hcap, out, hlen, hdec, ?_⟩
    by_cases hout_e : out = []
    · subst hout_e; exact bytesIn_empty_nd _ _ _
    · have hp : 0 < z.y.toGeneric.outputSize := by
        by_cases hnp : 0 < z.y.toGeneric.outputSize
        · exact hnp
        · exfalso
          have hcap0 : DecompressNoDict.outCap z.y.toGeneric = 0 := by
            unfold DecompressNoDict.outCap; simp [hnp]
          exact hout_e (List.eq_nil_of_length_eq_zero (by omega))
      have hbDst_lt : z.y.bDst < m₀.nextblock :=
        (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hp).1 (by
          dsimp only [DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
      exact hlink'.bytesIn hwf2 hout fun _ _ _ => Or.inl hbDst_lt
  · -- Branch `0 < dictSize < 65535` contiguous prefix: `LZ4_decompress_safe_partial_withSmallPrefix`
    have hnotneg : ¬ z.dictSize < 0 := by omega
    rw [show decide (z.dictSize < 0) = false by simp [hnotneg]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 2: `if (dictSize == 0)` -> false
    refine wp_det det_seq (wp_det det_if ?_)
    have hev_eq0 : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Evalof (.Evar 345473050526861 T17) T17)
          (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oeq .Ceq (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (a := z.dictSize) (b := 0) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (z.dictSize = 0) = false by simp; omega] at h
      exact ev_binop hev_ds (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq0) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 3: `(void)0;`
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_))
    -- Step 4: `if (dictStart + dictSize == dest)` -> true
    refine wp_det det_seq (wp_det det_if ?_)
    have hValid1 : DecompressNoDictValid m1 z.y.toGeneric :=
      decompressNoDictValid_of_entry hwf₀ hL_entry hValid0
    have ⟨_, _, _, _, _, _, _, _, hpl, _, _, _, _, hwD1, _, _, _, hdstOff_lt⟩ := hValid1
    have hev_dict : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 26296639336793229 T19) T19)
        (.Vptr z.y.bDst (Ptrofs.repr (lowPrefixOff z.y.toGeneric))) := by
      have hL' := hL_entry; rw [hdict_ptr] at hL'
      exact ev_loc_of_getElem? hL' (x := 26296639336793229) (ty := T19)
        (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dest := ev_loc_of_getElem? hL_entry (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_add : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
        (.Vptr z.y.bDst (Ptrofs.repr z.y.dstOff)) := by
      have ha := semAdd_T19_i32 ge.genvCenv (m := m1) (b := z.y.bDst)
        (base := lowPrefixOff z.y.toGeneric) (d := z.dictSize) ⟨hds_lo, hds_hi⟩
      rw [show (lowPrefixOff z.y.toGeneric : Int) + z.dictSize = (z.y.dstOff : Int) by
        dsimp only [lowPrefixOff, DecompressPartialNoDictArgs.toGeneric] at hpl ⊢; omega] at ha
      exact ev_binop hev_dict hev_ds ha
    have hev_eq_dest : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ebinop .Oeq (.Ebinop .Oadd (.Evalof (.Evar 26296639336793229 T19) T19)
          (.Evalof (.Evar 345473050526861 T17) T17) T19)
          (.Evalof (.Evar 24494989 T19) T19) T17)
        (Val.ofBool true) :=
      ev_binop hev_add hev_dest (semEq_T19_refl ge.genvCenv (by
        dsimp only [DecompressPartialNoDictArgs.toGeneric] at hdstOff_lt; omega) hwD1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eq_dest) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    -- Step 5: `if (dictSize >= 65535)` -> false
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
        (Val.ofBool false) := by
      have h := sem_i32_cmp ge.genvCenv .Oge .Cge (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        (a := z.dictSize) (b := 65535) ⟨hds_lo, hds_hi⟩ ⟨by omega, by omega⟩ m1
      dsimp only at h; rw [show decide (65535 ≤ z.dictSize) = false by simp; omega] at h
      exact ev_binop hev_ds hev_65535 h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ge64) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
    -- Step 6: `(void)0; return LZ4_decompress_safe_partial_withSmallPrefix(..., (size_t)dictSize);`
    refine wp_det det_seq (step_void_zero (wp_det det_skip_seq (wp_det det_return_some ?_)))
    have hL0 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀
        (DecompressNoDict.outFootprint z.y.toGeneric) m1 _ :=
      hL_entry.mono (fun _ _ h => h.elim)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Evar 704051850016303889764507455514858361610973869164944916929549266257469995765615 T60) T60)
        (.Vptr LZ4_decompress_safe_partial_withSmallPrefix_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL_entry.get_none (by decide)) symb_LZ4_decompress_safe_partial_withSmallPrefix) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL_entry (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL_entry (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_to := ev_loc_of_getElem? hL_entry (x := 97242018872090810406416790173) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dc := ev_loc_of_getElem? hL_entry (x := 113513845048601073421) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_ps : Cstrategy.EvalSimpleRvalue ge e m1
        (.Ecast (.Evalof (.Evar 345473050526861 T17) T17) T8)
        (.Vlong (Wrd.repr 64 z.y.prefixBytes.length)) := by
      have hc := cast_i32_to_u64_nonneg m1 (d := z.dictSize) (by omega) (by omega)
      rw [show z.dictSize.toNat = z.y.prefixBytes.length by omega] at hc
      exact ev_cast hev_ds hc
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_partial_withSmallPrefix)
      (sp := decompressSafePartialWithSmallPrefixSpec) (C := id) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dest rfl (evl_cons hev_csz rfl
        (evl_cons hev_to rfl (evl_cons hev_dc rfl (evl_cons hev_ps rfl evl_nil))))))
      (findFunct_ptr fptr_LZ4_decompress_safe_partial_withSmallPrefix) rfl
      (LZ4_decompress_safe_partial_withSmallPrefix_ok S hS hC) ?_
    refine ⟨z.y, ⟨rfl, htLo, htHi, hdLo, hdHi, hValid1⟩, fun t' v' m2 hpost2 _ => ?_⟩
    apply wp_mem_wf; intro hwf2
    dsimp only [decompressSafePartialWithSmallPrefixSpec, DecompressNoDictPost] at hpost2
    rcases hpost2 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod2⟩
    have hL2 : Loc ge fn_LZ4_decompress_safe_partial_usingDict e m₀
        (DecompressNoDict.outFootprint z.y.toGeneric) m2 _ :=
      (loc_modifies hL0 hmod2.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h <;> exact h
    have hK2 := pk_link hK1 hmod2
    refine wp_ret_loc' hL2 rfl
      (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m2 = some (.Vint (Wrd.repr 32 ret)) from rfl)
      fun m' hu' hu'' => ?_
    have hmod' := ret_modif hL2 hK2 hu' hu''
    have hlink' := ret_link hwf2 hu''
    show DecompressPartialUsingDictNoDictPost z m₀ m' E0 (.Vint (Wrd.repr 32 ret))
    unfold DecompressPartialUsingDictNoDictPost
    rw [ite_eq_right hnotneg]
    refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge0 => ?_⟩, hmod'⟩
    obtain ⟨hcap, out, hlen, hdec, hout⟩ := hret_ok hge0
    refine ⟨hcap, out, hlen, hdec, ?_⟩
    by_cases hout_e : out = []
    · subst hout_e; exact bytesIn_empty_nd _ _ _
    · have hp : 0 < z.y.toGeneric.outputSize := by
        by_cases hnp : 0 < z.y.toGeneric.outputSize
        · exact hnp
        · exfalso
          have hcap0 : DecompressNoDict.outCap z.y.toGeneric = 0 := by
            unfold DecompressNoDict.outCap; simp [hnp]
          exact hout_e (List.eq_nil_of_length_eq_zero (by omega))
      have hbDst_lt : z.y.bDst < m₀.nextblock :=
        (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hp).1 (by
          dsimp only [DecompressPartialNoDictArgs.toGeneric] at hp ⊢; omega)).2
      exact hlink'.bytesIn hwf2 hout fun _ _ _ => Or.inl hbDst_lt

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`) on
    **all inputs** for `dictSize < 0`, `dictSize == 0` (including `dictStart == NULL`), and
    `0 < dictSize < 65535` contiguous prefix. -/
theorem LZ4_decompress_safe_partial_usingDict_noDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_usingDict
      (decompressSafePartialUsingDictNoDictSpec.full ge fdC_LZ4_decompress_safe_partial_usingDict) :=
  (LZ4_decompress_safe_partial_usingDict_noDict_body S hS hC).ok

/-! ## 3. `LZ4_decompress_safe_continue` (`prefixSize == 0` & rolling `0 < prefixSize < 65535`) -/

/-- Arguments for `LZ4_decompress_safe_continue(LZ4_streamDecode, source, dest, compressedSize,
    maxOutputSize)` covering both the initial `prefixSize == 0` block (with arbitrary `prefixEnd`,
    including `NULL`) and the rolling contiguous `0 < prefixSize < 65535`, `extDictSize == 0`
    small-prefix blocks. -/
structure DecompressContinueNoDictArgs where
  x : DecompressNoDictArgs
  bStream : Block
  sOff : Nat
  extDictVal : Val
  prefixEndVal : Val
  extDictSize : Nat

/-- Combined write footprint: output buffer `dest` plus the 32-byte `LZ4_streamDecode_t`. -/
def continueNoDictFootprint (y : DecompressContinueNoDictArgs) : Mem.LocPred :=
  fun b o => DecompressNoDict.outFootprint y.x b o ∨ streamFootprint y.bStream y.sOff b o

/-- Valid precondition for `LZ4_decompress_safe_continue` in the initial (`prefixSize == 0`) or
    rolling small-prefix (`0 < prefixSize < 65535`, `prefixEnd == dest`, `extDictSize == 0`)
    modes. -/
def DecompressContinueNoDictValid (m : Mem) (y : DecompressContinueNoDictArgs) : Prop :=
  y.x.partialDecode = false ∧
  DecompressNoDictValid m y.x ∧
  StreamWritable m y.bStream y.sOff ∧
  StreamDecodeState m y.bStream y.sOff
    y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length ∧
  y.x.prefixBytes.length < 65535 ∧
  (y.x.prefixBytes.length = 0 ∨
    (y.prefixEndVal = .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff) ∧ y.extDictSize = 0)) ∧
  (∀ b o, streamFootprint y.bStream y.sOff b o → ¬ DecompressNoDict.outFootprint y.x b o)

/-- Postcondition for `LZ4_decompress_safe_continue` (`noDict` / `withSmallPrefix`):
    - `ret ≤ 0`: `lz4sd` is **unchanged**,
    - `ret > 0`: `dest` holds the decoded output `out` (`Lz4DecodesBlock`), `prefixSize` becomes
      `prefixBytes.length + ret`, `prefixEnd` becomes `dest + ret`, and `externalDict` /
      `extDictSize` are preserved. -/
def DecompressContinueNoDictPost (y : DecompressContinueNoDictArgs) (m m' : Mem)
    (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap y.x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4DecodesBlock y.x.prefixBytes y.x.srcBytes out ∧
        BytesIn m' y.x.bDst y.x.dstOff out) ∧
    (ret ≤ 0 →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length) ∧
    (0 < ret →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
        y.extDictSize (y.x.prefixBytes.length + ret.toNat))) ∧
  Modif (continueNoDictFootprint y) m m'

def decompressSafeContinueNoDictSpec : WP.Spec where
  X := DecompressContinueNoDictArgs
  Pre := fun m args y =>
    args = [.Vptr y.bStream (Ptrofs.repr y.sOff),
            .Vptr y.x.bSrc (Ptrofs.repr y.x.srcOff),
            .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff),
            .Vint (Wrd.repr 32 y.x.srcSize),
            .Vint (Wrd.repr 32 y.x.outputSize)] ∧
    DecompressContinueNoDictValid m y
  Post := fun y _ m t v m' => DecompressContinueNoDictPost y m m' t v

/-- Body proof of `LZ4_decompress_safe_continue` (`lib/lz4.c`) on **all inputs** for both
    `prefixSize == 0` (initial call) and `0 < prefixSize < 65535`, `prefixEnd == dest`,
    `extDictSize == 0` (rolling contiguous small-prefix calls). -/
theorem LZ4_decompress_safe_continue_noDict_body (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    BodyOK S hS fdC_LZ4_decompress_safe_continue decompressSafeContinueNoDictSpec := by
  rintro m₀ args (y : DecompressContinueNoDictArgs)
    ⟨rfl, hpd_f, hValid0, hSW0, hSD0, hps_lt64, hmode, hdisj⟩ hflat n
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
      y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length :=
    ⟨load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.2.1,
     load_unchanged hL_entry.fr hvb0_s (fun _ _ _ => ⟨hnb0, not_false⟩) hSD0.2.2.2⟩
  -- Step 1: `lz4sd = &LZ4_streamDecode->internal_donotuse;`
  refine wp_det det_seq (wp_det det_do ?_)
  have hev_sd1 := ev_loc_of_getElem? hL_entry (x := 96818090936435788305340583791) (ty := T53)
    (by decide) rfl rfl rfl rfl rfl rfl
  refine wp_set_loc_at' (C := id) rfl hL_entry (x := 1299204309) (by decide) rfl rfl rfl rfl
    (ev_addrof_internal hev_sd1) rfl rfl fun m2 hL2 hst2 => ?_
  have hlink2 := local_store_link hst2
  have hK2 : PermsGe (fun _ _ => True) m₀ m2 := pk_link hK1 hlink2
  have hSW2 : StreamWritable m2 y.bStream y.sOff := streamWritable_of_store hSW1 hst2
  have hvb1_s : Mem.validBlock m1 y.bStream = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; have := hL_entry.next; bomega
  have hSD2 : StreamDecodeState m2 y.bStream y.sOff
      y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length :=
    ⟨load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.2.1,
     load_unchanged hlink2.unch hvb1_s (fun _ _ _ => by bomega) hSD1.2.2.2⟩
  have hwf2 : Mem.Wf m2 := Mem.wf_store_of_success hwf1 hst2
  have hValid2 : DecompressNoDictValid m2 y.x :=
    decompressNoDictValid_of_link hwf₀
      (Mem.unchangedOn_trans (Mem.unchangedOn_mono hL_entry.fr fun _ _ h _ => ⟨h, fun f => f⟩)
        (Mem.unchangedOn_mono hlink2.unch fun _ _ h _ => h))
      hK2 hValid0
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwD2, _, _, _, hdstOff_lt⟩ := hValid2
  refine wp_det det_val_do (wp_det det_skip_seq ?_)
  -- Step 2: `if (lz4sd->prefixSize == 0)`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_lz4sd2 := ev_loc_of_getElem? hL2 (x := 1299204309) (ty := T56)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hu24 := ptrofs_unsigned_sd hsOff_bd (delta := 24) ⟨by omega, by omega⟩
  have hu16 := ptrofs_unsigned_sd hsOff_bd (delta := 16) ⟨by omega, by omega⟩
  have hu8 := ptrofs_unsigned_sd hsOff_bd (delta := 8) ⟨by omega, by omega⟩
  have hev_ps2 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
        1415057619352872665 T8) T8)
      (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) :=
    ev_load (lv_sd_field (fTy := T8) hev_lz4sd2 foff_sd_prefixSize) rfl rfl rfl
      (by simp only [Mem.loadv, hu24]; exact hSD2.2.2.2)
  have hev_ps_eq0 : Cstrategy.EvalSimpleRvalue ge e m2
      (.Ebinop .Oeq (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
        1415057619352872665 T8) T8) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
      (Val.ofBool (decide (y.x.prefixBytes.length = 0))) := by
    have h := sem_u64_cmp_i32 ge.genvCenv .Oeq .Ceq (Or.inl ⟨rfl, rfl⟩)
      (a := y.x.prefixBytes.length) (b := 0) (by omega) (by omega) m2
    exact ev_binop hev_ps2 (.esr_val _ _) h
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ps_eq0) ?_
  have hL2c : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m2 _ :=
    hL2.mono (fun _ _ h => h.elim)
  by_cases hps0 : y.x.prefixBytes.length = 0
  · -- Branch 1: `lz4sd->prefixSize == 0` (initial call, no dictionary yet)
    have hpre_empty : y.x.prefixBytes = [] := List.eq_nil_of_length_eq_zero hps0
    rw [show decide (y.x.prefixBytes.length = 0) = true by simp [hps0]]
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (step_void_zero (wp_det det_skip_seq ?_)))
    -- `result = LZ4_decompress_safe(source, dest, compressedSize, maxOutputSize);`
    refine wp_det det_seq (wp_det det_do ?_)
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m2
        (.Evalof (.Evar 25389334373167405746942057370898287 T47) T47)
        (.Vptr LZ4_decompress_safe_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL2.get_none (by decide)) symb_LZ4_decompress_safe) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL2 (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_dst := ev_loc_of_getElem? hL2 (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL2 (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_osz := ev_loc_of_getElem? hL2 (x := 370948863495219461100182) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe) (sp := decompressSafeSpec)
      (C := fun r => .Eassign (.Evar 100218291099 T17) r T17) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dst rfl (evl_cons hev_csz rfl (evl_cons hev_osz rfl evl_nil))))
      (findFunct_ptr fptr_LZ4_decompress_safe) rfl
      (LZ4_decompress_safe_ok S hS hC) ?_
    refine ⟨y.x, ⟨hpd_f, hpre_empty, rfl, hValid2⟩, fun t' v' m3 hpost3 _ => ?_⟩
    apply wp_mem_wf; intro hwf3
    dsimp only [decompressSafeSpec, DecompressNoDictPost] at hpost3
    rcases hpost3 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod3⟩
    have hL3 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m3 _ :=
      (loc_modifies hL2c hmod3.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hmod3
    have hSW3 : StreamWritable m3 y.bStream y.sOff :=
      streamWritable_of_permsGe hSW2 hmod3.perm hmod3.unch.nextblock
    have hvb2_s : Mem.validBlock m2 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    have hSD3 : StreamDecodeState m3 y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length := by
      have hszP : MemoryChunk.Mptr.size = 8 := rfl
      have hszI : MemoryChunk.Mint64.size = 8 := rfl
      exact
        ⟨load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.2⟩
    refine wp_set_loc_at' (C := id) rfl hL3 (x := 100218291099) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => ?_
    have hlink4 := local_store_link hst4
    have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
    have hSW4 : StreamWritable m4 y.bStream y.sOff := streamWritable_of_store hSW3 hst4
    have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
    have hvb3_s : Mem.validBlock m3 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL3.next; bomega
    have hSD4 : StreamDecodeState m4 y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length :=
      ⟨load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.2⟩
    have hret_ok4 : 0 ≤ ret →
        ret ≤ (DecompressNoDict.outCap y.x : Int) ∧
        ∃ out : List UInt8,
          out.length = ret.toNat ∧
          Lz4DecodesBlock y.x.prefixBytes y.x.srcBytes out ∧
          BytesIn m4 y.x.bDst y.x.dstOff out := by
      intro hge
      obtain ⟨hcap, out, hlen, hdec, hout3⟩ := hret_ok hge
      unfold DecodesSpec at hdec; rw [hpd_f] at hdec; simp only [Bool.false_eq_true, ite_false] at hdec
      refine ⟨hcap, out, hlen, hdec, ?_⟩
      by_cases hout_e : out = []
      · subst hout_e; exact bytesIn_empty_nd _ _ _
      · have hp : 0 < y.x.outputSize := by
          by_cases hnp : 0 < y.x.outputSize
          · exact hnp
          · exfalso
            have hcap0 : DecompressNoDict.outCap y.x = 0 := by unfold DecompressNoDict.outCap; simp [hnp]
            exact hout_e (List.eq_nil_of_length_eq_zero (by omega))
        have hbDst_lt : y.x.bDst < m₀.nextblock :=
          (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hp).1 (by omega)).2
        exact hlink4.bytesIn hwf3 hout3 fun _ _ _ => by bomega
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- `if (result <= 0) return result;`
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
    · rw [show decide (ret ≤ 0) = true by simp [hle0]]
      refine wp_det (det_val_if (b := true) rfl) (wp_det det_return_some ?_)
      refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_res4) ?_
      refine wp_ret_loc' hL4 rfl
        (show semCast (.Vint (Wrd.repr 32 ret)) T17 T17 m4 = some (.Vint (Wrd.repr 32 ret)) from rfl)
        fun m' hu' hu'' => ?_
      have hmod := ret_modif hL4 hK4 hu' hu''
      have hvb4_s : Mem.validBlock m4 y.bStream = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hL4.next; bomega
      refine ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, fun hge => ?_, fun _ => ?_, fun hpos => by omega⟩, hmod⟩
      · obtain ⟨hcap, out, hlen, hdec, _⟩ := hret_ok4 hge
        have hout_e : out = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hout_e; exact ⟨hcap, [], hlen, hdec, bytesIn_empty_nd _ _ _⟩
      · exact ⟨load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.2.1,
               load_unchanged hu'' hvb4_s (fun _ _ _ => Or.inl hnb0) hSD4.2.2.2⟩
    · -- `ret > 0`: `lz4sd->prefixSize = (size_t)result; lz4sd->prefixEnd = (BYTE*)dest + result; return result;`
      have hpos : 0 < ret := by omega
      obtain ⟨hcap_ret, out, hlen_ret, hdec_ret, hout4⟩ := hret_ok4 (by omega)
      have hop : 0 < y.x.outputSize := by
        by_cases hnp : 0 < y.x.outputSize
        · exact hnp
        · exfalso
          have hcap0 : DecompressNoDict.outCap y.x = 0 := by unfold DecompressNoDict.outCap; simp [hnp]
          omega
      have hbDst_lt : y.x.bDst < m₀.nextblock :=
        (block_of_rangePerm hwf₀ (hValid0.2.2.2.2.2.2.2.2.2.2.2.1 hop).1 (by omega)).2
      rw [show decide (ret ≤ 0) = false by simp [hle0]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      -- `lz4sd->prefixSize = (size_t)result;`
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_lz4sd4 := ev_loc_of_getElem? hL4 (x := 1299204309) (ty := T56)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_ps4 := lv_sd_field (fTy := T8) hev_lz4sd4 foff_sd_prefixSize
      have hcast_ret := cast_i32_to_u64_nonneg m4 (d := ret) (by omega) (by omega)
      obtain ⟨m5, hst5⟩ := stream_store_exists (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) hSW4
        (.Vlong (Wrd.repr 64 ret.toNat))
      have hass5 : AssignLoc ge T8 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full
          (.Vlong (Wrd.repr 64 ret.toNat)) E0 m5 (.Vlong (Wrd.repr 64 ret.toNat)) :=
        .assign_loc_value (.Vlong (Wrd.repr 64 ret.toNat)) .Mint64 m5 rfl rfl
          (by simp only [Mem.storev, hu24]; exact hst5)
      refine wp_assign_at (C := id) rfl hlv_ps4 (ev_cast hev_res4 hcast_ret) rfl hass5 rfl rfl ?_
      have hL5 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m5 _ :=
        (loc_store_caller hL4 hst5 hbStream_pos hnb0).mono fun b o h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint64.size = 8 := rfl; exact Or.inr ⟨rfl, by omega, by omega⟩
      have hK5 : PermsGe (fun _ _ => True) m₀ m5 := pk_link hK4 (link_store hbStream_pos hst5)
      have hSW5 : StreamWritable m5 y.bStream y.sOff := streamWritable_of_store hSW4 hst5
      have hld_ed5 : Mem.load .Mptr m5 y.bStream ((y.sOff : Int) + 0) = some y.extDictVal :=
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (by omega) hbStream_pos hst5 hSD4.1
      have hld_eds5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 16) =
          some (.Vlong (Wrd.repr 64 y.extDictSize)) :=
        stream_load_other (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (by omega) hbStream_pos hst5 hSD4.2.2.1
      have hld_ps5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 24) =
          some (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) := by
        have h := load_of_store hbStream_pos hst5
        simpa [Val.loadResult, hps0] using h
      have hlink5 := link_store hbStream_pos hst5
      have hout5 : BytesIn m5 y.x.bDst y.x.dstOff out :=
        hlink5.bytesIn hwf4 hout4 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mint64.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      -- `lz4sd->prefixEnd = (BYTE*)dest + result;`
      refine wp_det det_do ?_
      have hev_lz4sd5 := ev_loc_of_getElem? hL5 (x := 1299204309) (ty := T56)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hev_dst5 := ev_loc_of_getElem? hL5 (x := 24494989) (ty := T19)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hev_res5 := ev_loc_of_getElem? hL5 (x := 100218291099) (ty := T17)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_pe5 := lv_sd_field (fTy := T3) hev_lz4sd5 foff_sd_prefixEnd
      have hadd_pe := semAdd_T3_int ge.genvCenv (b := y.x.bDst) (s := y.x.dstOff) (d := ret)
        ⟨hret_lo, hret_hi⟩ m5
      obtain ⟨m6, hst6⟩ := stream_store_exists (Or.inl rfl) (Or.inr (Or.inl rfl)) hSW5
        (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
      have hass6 : AssignLoc ge T3 m5 y.bStream (Ptrofs.repr ((y.sOff : Int) + 8)) .Full
          (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) E0 m6
          (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) :=
        .assign_loc_value (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret))) .Mptr m6 rfl rfl
          (by simp only [Mem.storev, hu8]; exact hst6)
      refine wp_assign_at (C := id) rfl hlv_pe5
        (ev_binop (ev_cast hev_dst5 rfl) hev_res5 hadd_pe) rfl hass6 rfl rfl ?_
      have hL6 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m6 _ :=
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
          some (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst6 hld_ps5
      have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
      have hlink6 := link_store hbStream_pos hst6
      have hout6 : BytesIn m6 y.x.bDst y.x.dstOff out :=
        hlink6.bytesIn hwf5 hout5 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mptr.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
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
  · -- Branch 2: `0 < prefixSize < 65535`, `prefixEnd == dest`, `extDictSize == 0`
    obtain ⟨hpe_eq, heds0⟩ : y.prefixEndVal = .Vptr y.x.bDst (Ptrofs.repr y.x.dstOff) ∧ y.extDictSize = 0 :=
      hmode.resolve_left hps0
    rw [show decide (y.x.prefixBytes.length = 0) = false by simp [hps0]]
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
    -- `else if (lz4sd->prefixEnd == (BYTE*)dest)` -> true
    have hev_pe2 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
          21777512795006681 T3) T3)
        (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) :=
      ev_load (lv_sd_field (fTy := T3) hev_lz4sd2 foff_sd_prefixEnd) rfl rfl rfl
        (by simp only [Mem.loadv, hu8]; simpa [hpe_eq] using hSD2.2.1)
    have hev_dest2 := ev_loc_of_getElem? hL2 (x := 24494989) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_pe_eq_dest : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Oeq (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
          21777512795006681 T3) T3)
          (.Ecast (.Evalof (.Evar 24494989 T19) T19) T3) T17)
        (Val.ofBool true) := by
      have h := semEq_T3 ge.genvCenv (m := m2) (b := y.x.bDst) (x := y.x.dstOff) (y := y.x.dstOff)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hwD2 hwD2
      simp only [decide_true] at h
      exact ev_binop hev_pe2 (ev_cast hev_dest2 rfl) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_pe_eq_dest) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_if ?_))
    -- `if (lz4sd->prefixSize >= 65535)` -> false
    have hev_65535 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
            (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
          (.Eval (.Vint (Wrd.repr 32 1)) T17) T17)
        (.Vint (Wrd.repr 32 65535)) :=
      ev_binop (ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl)
        (.esr_val _ _) rfl
    have hev_ps_ge64 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Oge (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
          1415057619352872665 T8) T8)
          (.Ebinop .Osub (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T17)
            (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T17)
              (.Eval (.Vint (Wrd.repr 32 10)) T17) T17) T17)
            (.Eval (.Vint (Wrd.repr 32 1)) T17) T17) T17)
        (Val.ofBool false) := by
      have h := sem_u64_cmp_i32 ge.genvCenv .Oge .Cge (Or.inr ⟨rfl, rfl⟩)
        (a := y.x.prefixBytes.length) (b := 65535) (by omega) (by omega) m2
      dsimp only at h
      rw [show decide (65535 ≤ y.x.prefixBytes.length) = false by simp; omega] at h
      exact ev_binop hev_ps2 hev_65535 h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ps_ge64) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_if ?_)
    -- `else if (lz4sd->extDictSize == 0)` -> true
    have hev_eds2 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
          90563687357320386638 T8) T8)
        (.Vlong (Wrd.repr 64 0)) :=
      ev_load (lv_sd_field (fTy := T8) hev_lz4sd2 foff_sd_extDictSize) rfl rfl rfl
        (by simp only [Mem.loadv, hu16]; simpa [heds0] using hSD2.2.2.1)
    have hev_eds_eq0 : Cstrategy.EvalSimpleRvalue ge e m2
        (.Ebinop .Oeq (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 1299204309 T56) T56) T10) T10)
          90563687357320386638 T8) T8) (.Eval (.Vint (Wrd.repr 32 0)) T17) T17)
        (Val.ofBool true) := by
      have h := sem_u64_cmp_i32 ge.genvCenv .Oeq .Ceq (Or.inl ⟨rfl, rfl⟩)
        (a := 0) (b := 0) (by omega) (by omega) m2
      exact ev_binop hev_eds2 (.esr_val _ _) h
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_eds_eq0) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
    -- `result = LZ4_decompress_safe_withSmallPrefix(..., lz4sd->prefixSize);`
    have hev_fn : Cstrategy.EvalSimpleRvalue ge e m2
        (.Evalof (.Evar 2501294638137721512423565625888336371647777369723052815608729455 T57) T57)
        (.Vptr LZ4_decompress_safe_withSmallPrefix_blk Ptrofs.zero) :=
      ev_ref (lv_global (hL2.get_none (by decide)) symb_LZ4_decompress_safe_withSmallPrefix) rfl rfl rfl
    have hev_src := ev_loc_of_getElem? hL2 (x := 83960391196) (ty := T19)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_csz := ev_loc_of_getElem? hL2 (x := 23740726970973177583592972) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    have hev_osz := ev_loc_of_getElem? hL2 (x := 370948863495219461100182) (ty := T17)
      (by decide) rfl rfl rfl rfl rfl rfl
    refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_decompress_safe_withSmallPrefix)
      (sp := decompressSafeWithSmallPrefixSpec)
      (C := fun r => .Eassign (.Evar 100218291099 T17) r T17) rfl rfl hev_fn
      (evl_cons hev_src rfl (evl_cons hev_dest2 rfl (evl_cons hev_csz rfl
        (evl_cons hev_osz rfl (evl_cons hev_ps2 rfl evl_nil)))))
      (findFunct_ptr fptr_LZ4_decompress_safe_withSmallPrefix) rfl
      (LZ4_decompress_safe_withSmallPrefix_ok S hS hC) ?_
    refine ⟨y.x, ⟨hpd_f, rfl, hValid2⟩, fun t' v' m3 hpost3 _ => ?_⟩
    apply wp_mem_wf; intro hwf3
    dsimp only [decompressSafeWithSmallPrefixSpec, DecompressNoDictPost] at hpost3
    rcases hpost3 with ⟨rfl, ⟨ret, hret_lo, hret_hi, rfl, hret_ok⟩, hmod3⟩
    have hbDst_lt : y.x.bDst < m₀.nextblock :=
      (block_of_bytesIn hwf₀ hValid0.2.2.2.2.2.2.2.2.2.1 (by omega)).2
    have hL3 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m3 _ :=
      (loc_modifies hL2c hmod3.unch fun i _ _ hf => by
        have hlt := outFootprint_block_lt hwf₀ hValid0 hf; bomega).mono
        fun _ _ h => by rcases h with h | h; exact h; exact Or.inl h
    have hK3 : PermsGe (fun _ _ => True) m₀ m3 := pk_link hK2 hmod3
    have hSW3 : StreamWritable m3 y.bStream y.sOff :=
      streamWritable_of_permsGe hSW2 hmod3.perm hmod3.unch.nextblock
    have hvb2_s : Mem.validBlock m2 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    have hSD3 : StreamDecodeState m3 y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length := by
      have hszP : MemoryChunk.Mptr.size = 8 := rfl
      have hszI : MemoryChunk.Mint64.size = 8 := rfl
      exact
        ⟨load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.1,
         load_unchanged hmod3.unch hvb2_s (fun o h1 h2 => hdisj y.bStream o ⟨rfl, by omega, by omega⟩) hSD2.2.2.2⟩
    refine wp_set_loc_at' (C := id) rfl hL3 (x := 100218291099) (by decide) rfl rfl rfl rfl
      (.esr_val _ _) rfl rfl fun m4 hL4 hst4 => ?_
    have hlink4 := local_store_link hst4
    have hK4 : PermsGe (fun _ _ => True) m₀ m4 := pk_link hK3 hlink4
    have hSW4 : StreamWritable m4 y.bStream y.sOff := streamWritable_of_store hSW3 hst4
    have hwf4 : Mem.Wf m4 := Mem.wf_store_of_success hwf3 hst4
    have hvb3_s : Mem.validBlock m3 y.bStream = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL3.next; bomega
    have hSD4 : StreamDecodeState m4 y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length :=
      ⟨load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.1,
       load_unchanged hlink4.unch hvb3_s (fun _ _ _ => by bomega) hSD3.2.2.2⟩
    have hret_ok4 : 0 ≤ ret →
        ret ≤ (DecompressNoDict.outCap y.x : Int) ∧
        ∃ out : List UInt8,
          out.length = ret.toNat ∧
          Lz4DecodesBlock y.x.prefixBytes y.x.srcBytes out ∧
          BytesIn m4 y.x.bDst y.x.dstOff out := by
      intro hge
      obtain ⟨hcap, out, hlen, hdec, hout3⟩ := hret_ok hge
      unfold DecodesSpec at hdec; rw [hpd_f] at hdec; simp only [Bool.false_eq_true, ite_false] at hdec
      exact ⟨hcap, out, hlen, hdec, hlink4.bytesIn hwf3 hout3 fun _ _ _ => by bomega⟩
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    -- `if (result <= 0) return result;`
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
    · rw [show decide (ret ≤ 0) = true by simp [hle0]]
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
    · -- `ret > 0`: `lz4sd->prefixSize += (size_t)result; lz4sd->prefixEnd += result; return result;`
      have hpos : 0 < ret := by omega
      obtain ⟨hcap_ret, out, hlen_ret, hdec_ret, hout4⟩ := hret_ok4 (by omega)
      rw [show decide (ret ≤ 0) = false by simp [hle0]]
      refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq ?_)
      refine wp_det det_seq (wp_det det_do ?_)
      have hev_lz4sd4 := ev_loc_of_getElem? hL4 (x := 1299204309) (ty := T56)
        (by decide) rfl rfl rfl rfl rfl rfl
      have hlv_ps4 := lv_sd_field (fTy := T8) hev_lz4sd4 foff_sd_prefixSize
      have hderef_ps4 : DerefLoc ge T8 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full E0
          (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) :=
        .deref_loc_value .Mint64 (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) rfl rfl
          (by simp only [Mem.loadv, hu24]; exact hSD4.2.2.2)
      have hcast_ret := cast_i32_to_u64_nonneg m4 (d := ret) (by omega) (by omega)
      have hadd_ps : semBinaryOperation ge.genvCenv .Oadd
          (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) T8
          (.Vlong (Wrd.repr 64 ret.toNat)) T8 m4 =
          some (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) := by
        unfold semBinaryOperation semAdd
        rw [show classifyAdd T8 T8 = .default from rfl]
        unfold semBinarith
        rw [show classifyBinarith T8 T8 = .l .Unsigned from rfl]
        dsimp only [binarithType]
        have hc1 : semCast (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) T8
            (.Tlong .Unsigned noattr) m4 = some (.Vlong (Wrd.repr 64 y.x.prefixBytes.length)) := rfl
        have hc2 : semCast (.Vlong (Wrd.repr 64 ret.toNat)) T8
            (.Tlong .Unsigned noattr) m4 = some (.Vlong (Wrd.repr 64 ret.toNat)) := rfl
        rw [hc1, hc2]; dsimp only
        congr 1; congr 1
        simpa [Int.natCast_add] using add_repr (w := 64) (y.x.prefixBytes.length : Int) (ret.toNat : Int)
      obtain ⟨m5, hst5⟩ := stream_store_exists (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) hSW4
        (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat)))
      have hass5 : AssignLoc ge T8 m4 y.bStream (Ptrofs.repr ((y.sOff : Int) + 24)) .Full
          (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) E0 m5
          (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) :=
        .assign_loc_value (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) .Mint64 m5 rfl rfl
          (by simp only [Mem.storev, hu24]; exact hst5)
      refine wp_assignop_at (C := id) rfl hlv_ps4 hderef_ps4 (ev_cast hev_res4 hcast_ret)
        hadd_ps rfl hass5 rfl rfl ?_
      have hL5 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m5 _ :=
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
        stream_load_other (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (by omega) hbStream_pos hst5 (by simpa [hpe_eq] using hSD4.2.1)
      have hld_eds5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 16) =
          some (.Vlong (Wrd.repr 64 y.extDictSize)) :=
        stream_load_other (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) (by omega) hbStream_pos hst5 hSD4.2.2.1
      have hld_ps5 : Mem.load .Mint64 m5 y.bStream ((y.sOff : Int) + 24) =
          some (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) := by
        have h := load_of_store hbStream_pos hst5
        simpa [Val.loadResult] using h
      have hlink5 := link_store hbStream_pos hst5
      have hout5 : BytesIn m5 y.x.bDst y.x.dstOff out :=
        hlink5.bytesIn hwf4 hout4 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mint64.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq ?_)
      refine wp_det det_do ?_
      have hev_lz4sd5 := ev_loc_of_getElem? hL5 (x := 1299204309) (ty := T56)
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
      have hL6 : Loc ge fn_LZ4_decompress_safe_continue e m₀ (continueNoDictFootprint y) m6 _ :=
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
          some (.Vlong (Wrd.repr 64 (y.x.prefixBytes.length + ret.toNat))) :=
        stream_load_other (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega) hbStream_pos hst6 hld_ps5
      have hwf5 : Mem.Wf m5 := Mem.wf_store_of_success hwf4 hst5
      have hlink6 := link_store hbStream_pos hst6
      have hout6 : BytesIn m6 y.x.bDst y.x.dstOff out :=
        hlink6.bytesIn hwf5 hout5 fun o ho1 ho2 ⟨hEq, h1, h2⟩ => by
          have hsz : MemoryChunk.Mptr.size = 8 := rfl
          exact hdisj y.x.bDst o ⟨hEq, by omega, by omega⟩ ⟨rfl, ho1, by omega⟩
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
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

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_continue` (`lib/lz4.c`) on **all
    inputs** for both the initial `prefixSize == 0` block and rolling contiguous small-prefix
    (`0 < prefixSize < 65535`, `prefixEnd == dest`, `extDictSize == 0`) blocks. -/
theorem LZ4_decompress_safe_continue_noDict_ok (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_continue
      (decompressSafeContinueNoDictSpec.full ge fdC_LZ4_decompress_safe_continue) :=
  (LZ4_decompress_safe_continue_noDict_body S hS hC).ok

end Lz4Proof
