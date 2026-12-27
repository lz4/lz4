import Lz4Proof.Compress.MemOps

/-!
# Verification of Hash-Table Operations and Stream State Preparation (`lib/lz4.c`)

Proves absence of undefined behavior, exact slot/struct semantics, and strict memory framing
directly on `lib/lz4.c`:

- `LZ4_putIndexOnHash` (`byU32` and `byU16` modes, exact slot framing)
- `LZ4_getIndexOnHash` (`byU32` and `byU16` modes, memory purity `Pure`)
- `LZ4_clearHash` (`byU32` and `byU16` modes, exact slot framing)
- `LZ4_resetStream` (zero-initializes all 16416 bytes of `LZ4_stream_t_internal` via `memset`)
- `LZ4_prepareTable` (covers already-cleared table, reset with `memset(hashTable, 0, 16384)`,
  table reuse, `+64 KiB` `currentOffset` gap in `byU32`, and history clearing)
- `LZ4_resetStream_fast` (composes `&ctx->internal_donotuse` with `LZ4_prepareTable_ok`).
-/

namespace Lz4Proof.Compress

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Compress.Program.CompSrc WP
open SafeCompCert.Compress.MemSpec (byteMv)

set_option maxRecDepth 200000

/-! ## Shared helpers for hash-table slots & `LZ4_stream_t_internal` -/

/-- Helper: `zdivides al n = true` when `al ∣ n` and `al ≠ 0`. -/
private theorem zdivides_of_dvd {al n : Int} (hal : al ≠ 0) (hd : al ∣ n) :
    zdivides al n = true := by
  simp only [zdivides, zmod, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨hal, Int.fmod_eq_zero_of_dvd hd⟩

/-- Helper: `semAdd` of `U32*` (`T21`) + `U32` (`T0`), adding `4 * h`. -/
private theorem semAdd_u32ptr (ce : CompositeEnv) {b : Block} {o h : Nat}
    (hh : h < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr o)) T21 (.Vint (Wrd.repr 32 h)) T0 m =
      some (.Vptr b (Ptrofs.repr ((o : Int) + 4 * (h : Int)))) := by
  dsimp only [semBinaryOperation]; unfold semAdd
  rw [show classifyAdd T21 T0 = .pi T0 .Unsigned from rfl]
  simp only [semAddPtrInt, show sizeof ce T0 = 4 from rfl, ptrofsOfInt, Ptrofs.ofIntu, Ptrofs.ofInt]
  have huh : Wrd.unsigned (Wrd.repr 32 h) = (h : Int) := LibMem.unsigned_repr (by omega) (by omega)
  rw [huh]
  congr 1; congr 1
  simp only [Ptrofs.add, Ptrofs.mul, Ptrofs.repr, mul_repr, add_repr]

/-- Helper: `semAdd` of `U16*` (`T20`) + `U32` (`T0`), adding `2 * h`. -/
private theorem semAdd_u16ptr (ce : CompositeEnv) {b : Block} {o h : Nat}
    (hh : h < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr o)) T20 (.Vint (Wrd.repr 32 h)) T0 m =
      some (.Vptr b (Ptrofs.repr ((o : Int) + 2 * (h : Int)))) := by
  dsimp only [semBinaryOperation]; unfold semAdd
  rw [show classifyAdd T20 T0 = .pi T18 .Unsigned from rfl]
  simp only [semAddPtrInt, show sizeof ce T18 = 2 from rfl, ptrofsOfInt, Ptrofs.ofIntu, Ptrofs.ofInt]
  have huh : Wrd.unsigned (Wrd.repr 32 h) = (h : Int) := LibMem.unsigned_repr (by omega) (by omega)
  rw [huh]
  congr 1; congr 1
  simp only [Ptrofs.add, Ptrofs.mul, Ptrofs.repr, mul_repr, add_repr]

/-- Helper: `Mem.store` into an aligned, writable slot succeeds. -/
private theorem store_aligned_exists {m : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hrp : Mem.rangePerm m b o (o + ch.size) .Cur .Writable = true)
    (hal : ch.align ≠ 0) (hdvd : ch.align ∣ o) :
    ∃ m', Mem.store ch m b o v = some m' := by
  have hva : Mem.validAccess m ch b o .Writable = true := by
    simp only [Mem.validAccess, hrp, zdivides_of_dvd hal hdvd, Bool.and_self]
  exact ⟨_, by unfold Mem.store; rw [ite_eq_left hva]⟩

/-- Helper: `Mem.load` from the just-stored slot returns `Val.loadResult ch v`. -/
private theorem load_of_store_same {m m' : Mem} {ch : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hpos : 1 ≤ b) (hst : Mem.store ch m b o v = some m') :
    Mem.load ch m' b o = some (Val.loadResult ch v) :=
  Mem.load_store_same hpos hst

/-- Helper: sub-range of `Mem.rangePerm`. -/
private theorem rangePerm_sub {m : Mem} {b : Block} {lo hi lo' hi' : Int} {k : PermKind} {q : Permission}
    (h : Mem.rangePerm m b lo hi k q = true) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    Mem.rangePerm m b lo' hi' k q = true :=
  Mem.rangePerm_true_iff.mpr fun x hx => Mem.rangePerm_true_iff.mp h x ⟨by omega, by omega⟩

/-- Helper: `Mem.store` preserves `Mem.rangePerm`. -/
private theorem rangePerm_of_store {m m' : Mem} {ch : MemoryChunk} {b b' : Block} {o lo hi : Int}
    {v : Val} {k : PermKind} {q : Permission}
    (hst : Mem.store ch m b o v = some m')
    (hrp : Mem.rangePerm m b' lo hi k q = true) :
    Mem.rangePerm m' b' lo hi k q = true :=
  Mem.rangePerm_true_iff.mpr fun x hx => by
    rw [Mem.perm_store hst]; exact Mem.rangePerm_true_iff.mp hrp x hx

/-- Helper: `Mem.rangePerm` preserved across `Modif`. -/
private theorem rangePerm_of_modif {m m' : Mem} {W : Block → Int → Prop} {b : Block} {lo hi : Int}
    {k : PermKind} {q : Permission}
    (hmod : Modif W m m') (hrp : Mem.rangePerm m b lo hi k q = true) :
    Mem.rangePerm m' b lo hi k q = true :=
  Mem.rangePerm_true_iff.mpr fun x hx => hmod.2 b x k q trivial (Mem.rangePerm_true_iff.mp hrp x hx)

/-! ## 1. `LZ4_putIndexOnHash` (`byU32` and `byU16`) -/

/-- Slot byte width for `tableType` (`4` for `byU32` = `2`, `2` for `byU16` = `3`). -/
def slotWidth (tableType : Int) : Nat :=
  if tableType = 2 then 4 else 2

/-- Slot memory chunk for `tableType` (`.Mint32` for `byU32` = `2`, `.Mint16unsigned` for `byU16` = `3`). -/
def slotChunk (tableType : Int) : MemoryChunk :=
  if tableType = 2 then .Mint32 else .Mint16unsigned

structure PutIndexArgs where
  idxVal : Nat
  h : Nat
  bTbl : Block
  tblOff : Nat
  tableType : Int

def putIndexOnHashSpec : WP.Spec where
  X := PutIndexArgs
  Pre := fun m args x =>
    args = [.Vint (Wrd.repr 32 x.idxVal), .Vint (Wrd.repr 32 x.h),
            .Vptr x.bTbl (Ptrofs.repr x.tblOff), .Vint (Wrd.repr 32 x.tableType)] ∧
    ((x.tableType = 2 ∧ x.h < 4096 ∧ x.idxVal < 2 ^ 32 ∧ 4 ∣ x.tblOff) ∨
     (x.tableType = 3 ∧ x.h < 8192 ∧ x.idxVal < 2 ^ 16 ∧ 2 ∣ x.tblOff)) ∧
    Mem.rangePerm m x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h)
      ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h + (slotWidth x.tableType : Int))
      .Cur .Writable = true ∧
    x.tblOff + 16384 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    Mem.load (slotChunk x.tableType) m' x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h) =
      some (.Vint (Wrd.repr 32 x.idxVal)) ∧
    Modif (rng x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h)
      ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h + (slotWidth x.tableType : Int))) m m'

theorem LZ4_putIndexOnHash_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_putIndexOnHash putIndexOnHashSpec := by
  rintro m₀ args ⟨iv, h, bTbl, tblOff, tt⟩ ⟨rfl, htt, hW0, hbd⟩ hflat n
  dsimp only at htt hW0 hbd
  have hbTbl_pos : 1 ≤ bTbl := (block_of_rangePerm hflat.1 hW0 (by unfold slotWidth; split <;> omega)).1
  have hbTbl_lt : bTbl < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by unfold slotWidth; split <;> omega)).2
  cstep_entry LZ4_putIndexOnHash
  have hW_m : Mem.rangePerm m bTbl ((tblOff : Int) + (slotWidth tt : Int) * h)
      ((tblOff : Int) + (slotWidth tt : Int) * h + (slotWidth tt : Int)) .Cur .Writable = true := by
    mem_fact
  refine wp_det det_switch ?_
  have hev_tt : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
      (.Vint (Wrd.repr 32 tt)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_tt) ?_
  rcases htt with ⟨rfl, hh, hiv, ⟨k, hk⟩⟩ | ⟨rfl, hh, hiv, ⟨k, hk⟩⟩
  · -- Case `byU32` (`tableType == 2`)
    refine wp_det (det_val_switch (n := 2) rfl) ?_
    dsimp only [selectSwitch, seqOfLabeledStatement]
    refine wp_det det_seq (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hW1 : Mem.rangePerm m1 bTbl ((tblOff : Int) + 4 * h) ((tblOff : Int) + 4 * h + 4) .Cur .Writable = true :=
      rangePerm_of_store hst1 (by simpa [slotWidth] using hW_m)
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 22048174739145361 T21) T21)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_iv : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 398162 T0) T0) (.Vint (Wrd.repr 32 iv)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hlv_slot : Cstrategy.EvalSimpleLvalue ge e m1
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 22048174739145361 T21) T21) (.Evalof (.Evar 81 T0) T0) T21) T0)
        bTbl (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) .Full :=
      .esl_deref _ T0 _ _ (ev_binop hev_ht hev_h (semAdd_u32ptr ge.genvCenv (by omega) m1))
    obtain ⟨m2, hst2⟩ := store_aligned_exists (ch := .Mint32) (v := .Vint (Wrd.repr 32 iv))
      hW1 (by decide) ⟨(k : Int) + (h : Int), by show _ = 4 * _; omega⟩
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) = (tblOff : Int) + 4 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hass2 : AssignLoc ge T0 m1 bTbl (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) .Full
        (.Vint (Wrd.repr 32 iv)) E0 m2 (.Vint (Wrd.repr 32 iv)) :=
      .assign_loc_value _ .Mint32 m2 rfl rfl (by simp only [Mem.storev, hu]; exact hst2)
    refine wp_assign_at (C := id) rfl hlv_slot hev_iv rfl hass2 rfl rfl ?_
    have hL2 : Loc ge fn_LZ4_putIndexOnHash e m₀
        (rng bTbl ((tblOff : Int) + 4 * h) ((tblOff : Int) + 4 * h + 4)) m2 _ :=
      (loc_store_caller hL1 hst2 hbTbl_pos hbTbl_lt).mono fun b o ho => by
        rcases ho with ho | ⟨rfl, h1, h2⟩
        · exact absurd ho not_false
        · exact ⟨rfl, h1, by simpa [MemoryChunk.size] using h2⟩
    have hK2 := pk_link hK1 (link_store hbTbl_pos hst2)
    have hld2 : Mem.load .Mint32 m2 bTbl ((tblOff : Int) + 4 * h) = some (.Vint (Wrd.repr 32 iv)) :=
      load_of_store_same hbTbl_pos hst2
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    refine wp_ret_none_loc' hL2 rfl fun m' hu' hu'' => ?_
    have hmod := ret_modif hL2 hK2 hu' hu''
    have hvb2 : Mem.validBlock m2 bTbl = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change Mem.load .Mint32 m' bTbl ((tblOff : Int) + 4 * h) = some (.Vint (Wrd.repr 32 iv))
      exact load_unchanged hu'' hvb2 (fun _ _ _ => Or.inl hbTbl_lt) hld2
    · exact hmod
  · -- Case `byU16` (`tableType == 3`)
    refine wp_det (det_val_switch (n := 3) rfl) ?_
    dsimp only [selectSwitch, seqOfLabeledStatement]
    refine wp_det det_seq (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hW1 : Mem.rangePerm m1 bTbl ((tblOff : Int) + 2 * h) ((tblOff : Int) + 2 * h + 2) .Cur .Writable = true :=
      rangePerm_of_store hst1 (by simpa [slotWidth] using hW_m)
    -- Skip `(void)0;` from `assert(idx < 65536)`
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T15 T9 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)) ?_
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 4868755518933925479057 T20) T20)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_iv : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 398162 T0) T0) (.Vint (Wrd.repr 32 iv)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hlv_slot : Cstrategy.EvalSimpleLvalue ge e m1
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 4868755518933925479057 T20) T20) (.Evalof (.Evar 81 T0) T0) T20) T18)
        bTbl (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) .Full :=
      .esl_deref _ T18 _ _ (ev_binop hev_ht hev_h (semAdd_u16ptr ge.genvCenv (by omega) m1))
    have hze : Wrd.zeroExt 16 (Wrd.repr 32 iv) = Wrd.repr 32 iv :=
      LibMem.zeroExt16_repr (by omega) (by omega)
    have hcast16 : semCast (.Vint (Wrd.repr 32 iv)) T0 T18 m1 = some (.Vint (Wrd.repr 32 iv)) := by
      dsimp only [semCast, classifyCast, castIntInt, T0, T18]; rw [hze]
    have hcast16_id : semCast (.Vint (Wrd.repr 32 iv)) T18 T18 m1 = some (.Vint (Wrd.repr 32 iv)) := by
      dsimp only [semCast, classifyCast, castIntInt, T18]; rw [hze]
    obtain ⟨m2, hst2⟩ := store_aligned_exists (ch := .Mint16unsigned) (v := .Vint (Wrd.repr 32 iv))
      hW1 (by decide) ⟨(k : Int) + (h : Int), by show _ = 2 * _; omega⟩
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) = (tblOff : Int) + 2 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hass2 : AssignLoc ge T18 m1 bTbl (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) .Full
        (.Vint (Wrd.repr 32 iv)) E0 m2 (.Vint (Wrd.repr 32 iv)) :=
      .assign_loc_value _ .Mint16unsigned m2 rfl rfl (by simp only [Mem.storev, hu]; exact hst2)
    refine wp_assign_at (C := id) rfl hlv_slot (ev_cast hev_iv hcast16) hcast16_id hass2 rfl rfl ?_
    have hL2 : Loc ge fn_LZ4_putIndexOnHash e m₀
        (rng bTbl ((tblOff : Int) + 2 * h) ((tblOff : Int) + 2 * h + 2)) m2 _ :=
      (loc_store_caller hL1 hst2 hbTbl_pos hbTbl_lt).mono fun b o ho => by
        rcases ho with ho | ⟨rfl, h1, h2⟩
        · exact absurd ho not_false
        · exact ⟨rfl, h1, by simpa [MemoryChunk.size] using h2⟩
    have hK2 := pk_link hK1 (link_store hbTbl_pos hst2)
    have hld2 : Mem.load .Mint16unsigned m2 bTbl ((tblOff : Int) + 2 * h) = some (.Vint (Wrd.repr 32 iv)) := by
      have h := load_of_store_same hbTbl_pos hst2
      simpa [Val.loadResult, hze] using h
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    refine wp_ret_none_loc' hL2 rfl fun m' hu' hu'' => ?_
    have hmod := ret_modif hL2 hK2 hu' hu''
    have hvb2 : Mem.validBlock m2 bTbl = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change Mem.load .Mint16unsigned m' bTbl ((tblOff : Int) + 2 * h) = some (.Vint (Wrd.repr 32 iv))
      exact load_unchanged hu'' hvb2 (fun _ _ _ => Or.inl hbTbl_lt) hld2
    · exact hmod

theorem LZ4_putIndexOnHash_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_putIndexOnHash
      (putIndexOnHashSpec.full ge fdC_LZ4_putIndexOnHash) :=
  (LZ4_putIndexOnHash_body S hS).ok

/-! ## 2. `LZ4_getIndexOnHash` (`byU32` and `byU16`) -/

structure GetIndexArgs where
  h : Nat
  bTbl : Block
  tblOff : Nat
  tableType : Int
  val : Wrd 32

def getIndexOnHashSpec : WP.Spec where
  X := GetIndexArgs
  Pre := fun m args x =>
    args = [.Vint (Wrd.repr 32 x.h), .Vptr x.bTbl (Ptrofs.repr x.tblOff), .Vint (Wrd.repr 32 x.tableType)] ∧
    ((x.tableType = 2 ∧ x.h < 4096) ∨ (x.tableType = 3 ∧ x.h < 8192)) ∧
    Mem.load (slotChunk x.tableType) m x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h) =
      some (.Vint x.val) ∧
    x.tblOff + 16384 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vint x.val ∧ Pure m m'

theorem LZ4_getIndexOnHash_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_getIndexOnHash getIndexOnHashSpec := by
  rintro m₀ args ⟨h, bTbl, tblOff, tt, val⟩ ⟨rfl, htt, hld0, hbd⟩ hflat n
  dsimp only at htt hld0 hbd
  have hbTbl_lt : bTbl < m₀.nextblock := by
    have hperm : Mem.validAccess m₀ (slotChunk tt) bTbl ((tblOff : Int) + (slotWidth tt : Int) * h) .Readable = true := by
      unfold Mem.load at hld0; split at hld0
      · assumption
      · cases hld0
    have hrp := ((Bool.and_eq_true _ _).mp hperm).1
    have hsz_pos : (0 : Int) < (slotChunk tt).size := by
      unfold slotChunk; split <;> decide
    exact (block_of_rangePerm hflat.1 hrp (by omega)).2
  have hvb0 : Mem.validBlock m₀ bTbl = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hbTbl_lt
  cstep_entry LZ4_getIndexOnHash
  have hld_m : Mem.load (slotChunk tt) m bTbl ((tblOff : Int) + (slotWidth tt : Int) * h) = some (.Vint val) :=
    load_unchanged hL.fr hvb0 (fun _ _ _ => ⟨hbTbl_lt, not_false⟩) hld0
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_tt : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
      (.Vint (Wrd.repr 32 tt)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  rcases htt with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · -- Case `byU32` (`tableType == 2`)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_binop hev_tt (.esr_val _ _) (show semBinaryOperation ge.genvCenv .Oeq (.Vint (Wrd.repr 32 2)) T15
        (.Vint (Wrd.repr 32 2)) T15 m = some (Val.ofBool true) from rfl)) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hidx3 : idx fn_LZ4_getIndexOnHash 22048174739145361 = 3 := by decide
    have hpos3 : 1 ≤ m₀.nextblock + idx fn_LZ4_getIndexOnHash 22048174739145361 := by
      rw [hidx3]; bomega
    have hne3 : bTbl ≠ m₀.nextblock + idx fn_LZ4_getIndexOnHash 22048174739145361 := by
      rw [hidx3]; bomega
    have hld1 : Mem.load .Mint32 m1 bTbl ((tblOff : Int) + 4 * h) = some (.Vint val) :=
      Mem.load_store_other hpos3 hst1 (by simpa [slotChunk, slotWidth] using hld_m) (Or.inl hne3)
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T15 T9 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)) ?_
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 22048174739145361 T21) T21)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) = (tblOff : Int) + 4 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 22048174739145361 T21) T21)
          (.Evalof (.Evar 81 T0) T0) T21) T0) T0) (.Vint val) :=
      ev_load (.esl_deref _ T0 _ _ (ev_binop hev_ht hev_h (semAdd_u32ptr ge.genvCenv (by omega) m1)))
        rfl rfl rfl (by simp only [Mem.loadv, hu]; exact hld1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL1 rfl rfl fun m' hu' hu'' =>
      ⟨rfl, rfl, (ret_modif hL1 hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩
  · -- Case `byU16` (`tableType == 3`)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_binop hev_tt (.esr_val _ _) (show semBinaryOperation ge.genvCenv .Oeq (.Vint (Wrd.repr 32 3)) T15
        (.Vint (Wrd.repr 32 2)) T15 m = some (Val.ofBool false) from rfl)) ?_
    refine wp_det (det_val_if (b := false) rfl) (wp_det det_skip_seq (wp_det det_seq (wp_det det_if ?_)))
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_binop hev_tt (.esr_val _ _) (show semBinaryOperation ge.genvCenv .Oeq (.Vint (Wrd.repr 32 3)) T15
        (.Vint (Wrd.repr 32 3)) T15 m = some (Val.ofBool true) from rfl)) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hidx4 : idx fn_LZ4_getIndexOnHash 4868755518933925479057 = 4 := by decide
    have hpos4 : 1 ≤ m₀.nextblock + idx fn_LZ4_getIndexOnHash 4868755518933925479057 := by
      rw [hidx4]; bomega
    have hne4 : bTbl ≠ m₀.nextblock + idx fn_LZ4_getIndexOnHash 4868755518933925479057 := by
      rw [hidx4]; bomega
    have hld1 : Mem.load .Mint16unsigned m1 bTbl ((tblOff : Int) + 2 * h) = some (.Vint val) :=
      Mem.load_store_other hpos4 hst1 (by simpa [slotChunk, slotWidth] using hld_m) (Or.inl hne4)
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T15 T9 m1 = some (.Vint (Wrd.repr 32 0)) from rfl)) ?_
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_return_some ?_))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 4868755518933925479057 T20) T20)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) = (tblOff : Int) + 2 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hev_ret : Cstrategy.EvalSimpleRvalue ge e m1
        (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 4868755518933925479057 T20) T20)
          (.Evalof (.Evar 81 T0) T0) T20) T18) T18) (.Vint val) :=
      ev_load (.esl_deref _ T18 _ _ (ev_binop hev_ht hev_h (semAdd_u16ptr ge.genvCenv (by omega) m1)))
        rfl rfl rfl (by simp only [Mem.loadv, hu]; exact hld1)
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_ret) ?_
    refine wp_ret_loc' hL1 rfl rfl fun m' hu' hu'' =>
      ⟨rfl, rfl, (ret_modif hL1 hK1 hu' hu'').mono (fun _ _ _ => not_false) (fun _ _ h => h)⟩

theorem LZ4_getIndexOnHash_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_getIndexOnHash
      (getIndexOnHashSpec.full ge fdC_LZ4_getIndexOnHash) :=
  (LZ4_getIndexOnHash_body S hS).ok

/-! ## 3. `LZ4_clearHash` (`byU32` and `byU16`) -/

structure ClearHashArgs where
  h : Nat
  bTbl : Block
  tblOff : Nat
  tableType : Int

def clearHashSpec : WP.Spec where
  X := ClearHashArgs
  Pre := fun m args x =>
    args = [.Vint (Wrd.repr 32 x.h), .Vptr x.bTbl (Ptrofs.repr x.tblOff), .Vint (Wrd.repr 32 x.tableType)] ∧
    ((x.tableType = 2 ∧ x.h < 4096 ∧ 4 ∣ x.tblOff) ∨
     (x.tableType = 3 ∧ x.h < 8192 ∧ 2 ∣ x.tblOff)) ∧
    Mem.rangePerm m x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h)
      ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h + (slotWidth x.tableType : Int))
      .Cur .Writable = true ∧
    x.tblOff + 16384 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    Mem.load (slotChunk x.tableType) m' x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h) =
      some (.Vint (Wrd.repr 32 0)) ∧
    Modif (rng x.bTbl ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h)
      ((x.tblOff : Int) + (slotWidth x.tableType : Int) * x.h + (slotWidth x.tableType : Int))) m m'

theorem LZ4_clearHash_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_LZ4_clearHash clearHashSpec := by
  rintro m₀ args ⟨h, bTbl, tblOff, tt⟩ ⟨rfl, htt, hW0, hbd⟩ hflat n
  dsimp only at htt hW0 hbd
  have hbTbl_pos : 1 ≤ bTbl := (block_of_rangePerm hflat.1 hW0 (by unfold slotWidth; split <;> omega)).1
  have hbTbl_lt : bTbl < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by unfold slotWidth; split <;> omega)).2
  cstep_entry LZ4_clearHash
  have hW_m : Mem.rangePerm m bTbl ((tblOff : Int) + (slotWidth tt : Int) * h)
      ((tblOff : Int) + (slotWidth tt : Int) * h + (slotWidth tt : Int)) .Cur .Writable = true := by
    mem_fact
  refine wp_det det_switch ?_
  have hev_tt : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
      (.Vint (Wrd.repr 32 tt)) :=
    ev_loc hL (by decide) rfl rfl rfl rfl rfl
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_tt) ?_
  rcases htt with ⟨rfl, hh, ⟨k, hk⟩⟩ | ⟨rfl, hh, ⟨k, hk⟩⟩
  · -- Case `byU32` (`tableType == 2`)
    refine wp_det (det_val_switch (n := 2) rfl) ?_
    dsimp only [selectSwitch, seqOfLabeledStatement]
    refine wp_det det_seq (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hW1 : Mem.rangePerm m1 bTbl ((tblOff : Int) + 4 * h) ((tblOff : Int) + 4 * h + 4) .Cur .Writable = true :=
      rangePerm_of_store hst1 (by simpa [slotWidth] using hW_m)
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 4868755518933925479057 T21) T21)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hlv_slot : Cstrategy.EvalSimpleLvalue ge e m1
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 4868755518933925479057 T21) T21) (.Evalof (.Evar 81 T0) T0) T21) T0)
        bTbl (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) .Full :=
      .esl_deref _ T0 _ _ (ev_binop hev_ht hev_h (semAdd_u32ptr ge.genvCenv (by omega) m1))
    obtain ⟨m2, hst2⟩ := store_aligned_exists (ch := .Mint32) (v := .Vint (Wrd.repr 32 0))
      hW1 (by decide) ⟨(k : Int) + (h : Int), by show _ = 4 * _; omega⟩
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) = (tblOff : Int) + 4 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hass2 : AssignLoc ge T0 m1 bTbl (Ptrofs.repr ((tblOff : Int) + 4 * (h : Int))) .Full
        (.Vint (Wrd.repr 32 0)) E0 m2 (.Vint (Wrd.repr 32 0)) :=
      .assign_loc_value _ .Mint32 m2 rfl rfl (by simp only [Mem.storev, hu]; exact hst2)
    refine wp_assign_at (C := id) rfl hlv_slot (.esr_val _ _) rfl hass2 rfl rfl ?_
    have hL2 : Loc ge fn_LZ4_clearHash e m₀
        (rng bTbl ((tblOff : Int) + 4 * h) ((tblOff : Int) + 4 * h + 4)) m2 _ :=
      (loc_store_caller hL1 hst2 hbTbl_pos hbTbl_lt).mono fun b o ho => by
        rcases ho with ho | ⟨rfl, h1, h2⟩
        · exact absurd ho not_false
        · exact ⟨rfl, h1, by simpa [MemoryChunk.size] using h2⟩
    have hK2 := pk_link hK1 (link_store hbTbl_pos hst2)
    have hld2 : Mem.load .Mint32 m2 bTbl ((tblOff : Int) + 4 * h) = some (.Vint (Wrd.repr 32 0)) :=
      load_of_store_same hbTbl_pos hst2
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    refine wp_ret_none_loc' hL2 rfl fun m' hu' hu'' => ?_
    have hmod := ret_modif hL2 hK2 hu' hu''
    have hvb2 : Mem.validBlock m2 bTbl = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change Mem.load .Mint32 m' bTbl ((tblOff : Int) + 4 * h) = some (.Vint (Wrd.repr 32 0))
      exact load_unchanged hu'' hvb2 (fun _ _ _ => Or.inl hbTbl_lt) hld2
    · exact hmod
  · -- Case `byU16` (`tableType == 3`)
    refine wp_det (det_val_switch (n := 3) rfl) ?_
    dsimp only [selectSwitch, seqOfLabeledStatement]
    refine wp_det det_seq (wp_det det_seq (wp_det det_do ?_))
    have hev_tb : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22078920649388701 T10) T10)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL (by decide) rfl rfl rfl rfl rfl
    refine wp_set_loc_at' (C := id) rfl hL (by decide) rfl rfl rfl rfl
      (ev_cast hev_tb rfl) rfl rfl fun m1 hL1 hst1 => ?_
    have hK1 := pk_link hK (link_store_block hst1)
    loc_norm at hL1
    have hW1 : Mem.rangePerm m1 bTbl ((tblOff : Int) + 2 * h) ((tblOff : Int) + 2 * h + 2) .Cur .Writable = true :=
      rangePerm_of_store hst1 (by simpa [slotWidth] using hW_m)
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
    have hev_ht : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 4942542495228763685521 T20) T20)
        (.Vptr bTbl (Ptrofs.repr tblOff)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hev_h : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 81 T0) T0) (.Vint (Wrd.repr 32 h)) :=
      ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
    have hlv_slot : Cstrategy.EvalSimpleLvalue ge e m1
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar 4942542495228763685521 T20) T20) (.Evalof (.Evar 81 T0) T0) T20) T18)
        bTbl (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) .Full :=
      .esl_deref _ T18 _ _ (ev_binop hev_ht hev_h (semAdd_u16ptr ge.genvCenv (by omega) m1))
    obtain ⟨m2, hst2⟩ := store_aligned_exists (ch := .Mint16unsigned) (v := .Vint (Wrd.repr 32 0))
      hW1 (by decide) ⟨(k : Int) + (h : Int), by show _ = 2 * _; omega⟩
    have hu : Ptrofs.unsigned (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) = (tblOff : Int) + 2 * (h : Int) :=
      LibMem.unsigned_repr64 (by omega) (by omega)
    have hass2 : AssignLoc ge T18 m1 bTbl (Ptrofs.repr ((tblOff : Int) + 2 * (h : Int))) .Full
        (.Vint (Wrd.repr 32 0)) E0 m2 (.Vint (Wrd.repr 32 0)) :=
      .assign_loc_value _ .Mint16unsigned m2 rfl rfl (by simp only [Mem.storev, hu]; exact hst2)
    refine wp_assign_at (C := id) rfl hlv_slot (.esr_val _ _) rfl hass2 rfl rfl ?_
    have hL2 : Loc ge fn_LZ4_clearHash e m₀
        (rng bTbl ((tblOff : Int) + 2 * h) ((tblOff : Int) + 2 * h + 2)) m2 _ :=
      (loc_store_caller hL1 hst2 hbTbl_pos hbTbl_lt).mono fun b o ho => by
        rcases ho with ho | ⟨rfl, h1, h2⟩
        · exact absurd ho not_false
        · exact ⟨rfl, h1, by simpa [MemoryChunk.size] using h2⟩
    have hK2 := pk_link hK1 (link_store hbTbl_pos hst2)
    have hld2 : Mem.load .Mint16unsigned m2 bTbl ((tblOff : Int) + 2 * h) = some (.Vint (Wrd.repr 32 0)) :=
      load_of_store_same hbTbl_pos hst2
    refine wp_det det_val_do (wp_det det_skip_seq ?_)
    refine wp_ret_none_loc' hL2 rfl fun m' hu' hu'' => ?_
    have hmod := ret_modif hL2 hK2 hu' hu''
    have hvb2 : Mem.validBlock m2 bTbl = true := by
      simp only [Mem.validBlock, decide_eq_true_eq]; have := hL2.next; bomega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change Mem.load .Mint16unsigned m' bTbl ((tblOff : Int) + 2 * h) = some (.Vint (Wrd.repr 32 0))
      exact load_unchanged hu'' hvb2 (fun _ _ _ => Or.inl hbTbl_lt) hld2
    · exact hmod

theorem LZ4_clearHash_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_LZ4_clearHash
      (clearHashSpec.full ge fdC_LZ4_clearHash) :=
  (LZ4_clearHash_body S hS).ok

/-! ## 4. `LZ4_resetStream` -/

/-- Footprint of an `LZ4_stream_t_internal` (16416 bytes = 16384-byte `hashTable` + 32-byte header). -/
def cctxFootprint (b : Block) (o : Nat) : Block → Int → Prop :=
  rng b o (o + 16416)

structure ResetStreamArgs where
  b : Block
  o : Nat

def resetStreamSpec : WP.Spec where
  X := ResetStreamArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o)] ∧
    Mem.rangePerm m x.b x.o (x.o + 16416) .Cur .Writable = true ∧
    x.o + 16416 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.o (List.replicate 16416 0) ∧
    Modif (cctxFootprint x.b x.o) m m'

theorem LZ4_resetStream_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_resetStream resetStreamSpec := by
  rintro m₀ args ⟨b, o⟩ ⟨rfl, hW0, hbd⟩ hflat n
  dsimp only at hW0 hbd
  cstep_entry LZ4_resetStream
  have hW_m : Mem.rangePerm m b o (o + 16416) .Cur .Writable = true := by mem_fact
  have hw_dst : Mem.weakValidPointer m b o = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memset_ok S hC)
  refine ⟨⟨b, o, 0, 16416⟩, ?_, ?_⟩
  · spec_open
    exact ⟨by step_val, hW_m, hw_dst, hbd⟩
  step_after ⟨rfl, -, hzero, hmod⟩
  step_link hmod
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by unfold cctxFootprint; step_frame⟩
  mem_fact

theorem LZ4_resetStream_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_resetStream
      (resetStreamSpec.full ge fdC_LZ4_resetStream) :=
  (LZ4_resetStream_body S hS hC).ok

/-! ## 5. `LZ4_prepareTable` and `LZ4_resetStream_fast` -/

private def id_cctx : Ident := 113199673494603366970663976589298519919
private def co_cctx : Composite := (ge.genvCenv.get id_cctx).getD default
private theorem get_co_cctx : ge.genvCenv.get id_cctx = some co_cctx := by with_unfolding_all rfl

private theorem foff_hashTable : fieldOffset ge.genvCenv 22048174739145361 co_cctx.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl
private theorem foff_dictionary : fieldOffset ge.genvCenv 1773056465392944269 co_cctx.coMembers = .OK (16384, .Full) := by
  with_unfolding_all rfl
private theorem foff_dictCtx : fieldOffset ge.genvCenv 6697572942989 co_cctx.coMembers = .OK (16392, .Full) := by
  with_unfolding_all rfl
private theorem foff_currentOffset : fieldOffset ge.genvCenv 440245657037156152883084 co_cctx.coMembers = .OK (16400, .Full) := by
  with_unfolding_all rfl
private theorem foff_tableType : fieldOffset ge.genvCenv 22067395104649885 co_cctx.coMembers = .OK (16404, .Full) := by
  with_unfolding_all rfl
private theorem foff_dictSize : fieldOffset ge.genvCenv 345473050526861 co_cctx.coMembers = .OK (16408, .Full) := by
  with_unfolding_all rfl

private def id_stream_u : Ident := 7007856099977093205871
private def co_stream_u : Composite := (ge.genvCenv.get id_stream_u).getD default
private theorem get_co_stream_u : ge.genvCenv.get id_stream_u = some co_stream_u := by with_unfolding_all rfl
private theorem uoff_internal : unionFieldOffset ge.genvCenv 6215048161380034099522811057618 co_stream_u.coMembers = .OK (0, .Full) := by
  with_unfolding_all rfl

/-- Helper: lvalue of `cctx->field` at offset `delta`. -/
private theorem lv_cctx_field {e : CEnv} {m : Mem} {b : Block} {o : Nat} {delta : Int}
    {fId : Ident} {fTy : CType}
    (hev_cctx : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 25547532 T5) T5) (.Vptr b (Ptrofs.repr o)))
    (hfoff : fieldOffset ge.genvCenv fId co_cctx.coMembers = .OK (delta, .Full)) :
    Cstrategy.EvalSimpleLvalue ge e m
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) fId fTy)
      b (Ptrofs.repr ((o : Int) + delta)) .Full := by
  have hrv := ev_copy (.esl_deref _ T4 b (Ptrofs.repr o) hev_cctx) rfl rfl rfl
  have h := Cstrategy.EvalSimpleLvalue.esl_field_struct
    (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
    fId fTy b (Ptrofs.repr o) id_cctx co_cctx noattr delta .Full hrv rfl get_co_cctx hfoff
  have hadd : Ptrofs.add (Ptrofs.repr o) (Ptrofs.repr delta) = Ptrofs.repr ((o : Int) + delta) := by
    simp only [Ptrofs.add, Ptrofs.repr, add_repr]
  rwa [hadd] at h

/-- When `LZ4_prepareTable` needs to clear the 16 KiB `hashTable` (assuming `oldTableType ≠ 0`,
    `0 ≤ inputSize`, and `reqTableType ∈ {2, 3}`). -/
def prepareNeedsReset (oldTT : Nat) (oldCurOff : Nat) (inputSize : Int) (reqTT : Int) : Bool :=
  (oldTT != 0) &&
  ((oldTT : Int) != reqTT ||
   (reqTT == 3 && ((oldCurOff + inputSize.toNat) % 2 ^ 32 ≥ 65535)) ||
   (reqTT == 2 && (oldCurOff > 2 ^ 30)) ||
   (inputSize ≥ 1024))

/-- Expected `currentOffset` after `LZ4_prepareTable`. -/
def prepareExpectedCurOff (oldTT : Nat) (oldCurOff : Nat) (inputSize : Int) (reqTT : Int) : Wrd 32 :=
  let afterReset : Wrd 32 :=
    if prepareNeedsReset oldTT oldCurOff inputSize reqTT then Wrd.repr 32 0 else Wrd.repr 32 oldCurOff
  if afterReset ≠ Wrd.repr 32 0 ∧ reqTT = 2 then
    Wrd.add afterReset (Wrd.repr 32 65536)
  else afterReset

/-- Expected `tableType` after `LZ4_prepareTable`. -/
def prepareExpectedTT (oldTT : Nat) (oldCurOff : Nat) (inputSize : Int) (reqTT : Int) : Wrd 32 :=
  if prepareNeedsReset oldTT oldCurOff inputSize reqTT then Wrd.repr 32 0 else Wrd.repr 32 oldTT

/-- Post-state predicate for the header fields of `LZ4_stream_t_internal` after `LZ4_prepareTable`:
    - `dictionary == NULL`, `dictCtx == NULL`, `dictSize == 0`,
    - `currentOffset` and `tableType` match `prepareExpectedCurOff` / `prepareExpectedTT`,
    - if reset occurred, all 16384 bytes of `hashTable` are zeroed. -/
def PrepareTablePostState (m : Mem) (b : Block) (o : Nat)
    (oldTT oldCurOff : Nat) (inputSize reqTT : Int) : Prop :=
  Mem.load .Mptr m b ((o : Int) + 16384) = some (.Vlong (Wrd.repr 64 0)) ∧
  Mem.load .Mptr m b ((o : Int) + 16392) = some (.Vlong (Wrd.repr 64 0)) ∧
  Mem.load .Mint32 m b ((o : Int) + 16400) = some (.Vint (prepareExpectedCurOff oldTT oldCurOff inputSize reqTT)) ∧
  Mem.load .Mint32 m b ((o : Int) + 16404) = some (.Vint (prepareExpectedTT oldTT oldCurOff inputSize reqTT)) ∧
  Mem.load .Mint32 m b ((o : Int) + 16408) = some (.Vint (Wrd.repr 32 0)) ∧
  (prepareNeedsReset oldTT oldCurOff inputSize reqTT = true →
    BytesIn m b o (List.replicate 16384 0))

structure PrepareTableArgs where
  b : Block
  o : Nat
  inputSize : Int
  reqTT : Int
  oldTT : Nat
  oldCurOff : Nat

def prepareTableSpec : WP.Spec where
  X := PrepareTableArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o), .Vint (Wrd.repr 32 x.inputSize), .Vint (Wrd.repr 32 x.reqTT)] ∧
    (x.reqTT = 2 ∨ x.reqTT = 3) ∧
    0 ≤ x.inputSize ∧ x.inputSize < 2 ^ 31 ∧
    x.oldTT ≤ 3 ∧ x.oldCurOff < 2 ^ 32 ∧
    8 ∣ x.o ∧ x.o + 16416 < 2 ^ 64 ∧
    Mem.rangePerm m x.b x.o (x.o + 16416) .Cur .Writable = true ∧
    Mem.load .Mint32 m x.b ((x.o : Int) + 16400) = some (.Vint (Wrd.repr 32 x.oldCurOff)) ∧
    Mem.load .Mint32 m x.b ((x.o : Int) + 16404) = some (.Vint (Wrd.repr 32 x.oldTT))
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    PrepareTablePostState m' x.b x.o x.oldTT x.oldCurOff x.inputSize x.reqTT ∧
    Modif (cctxFootprint x.b x.o) m m'

/-- Helper: storing a header field (`16384, 16392, 16400, 16404, 16408`) preserves any other
    disjoint header field. -/
private theorem cctx_load_other {m m' : Mem} {b : Block} {o : Nat}
    {dS dL : Int} {cS cL : MemoryChunk} {vS vL : Val}
    (hcS : (cS = .Mptr ∧ (dS = 16384 ∨ dS = 16392)) ∨ (cS = .Mint32 ∧ (dS = 16400 ∨ dS = 16404 ∨ dS = 16408)))
    (hcL : (cL = .Mptr ∧ (dL = 16384 ∨ dL = 16392)) ∨ (cL = .Mint32 ∧ (dL = 16400 ∨ dL = 16404 ∨ dL = 16408)))
    (hne : dL ≠ dS) (hpos : 1 ≤ b)
    (hst : Mem.store cS m b ((o : Int) + dS) vS = some m')
    (hld : Mem.load cL m b ((o : Int) + dL) = some vL) :
    Mem.load cL m' b ((o : Int) + dL) = some vL := by
  refine Mem.load_store_other hpos hst hld (Or.inr ?_)
  rcases hcS with ⟨rfl, hdS⟩ | ⟨rfl, hdS⟩ <;> rcases hcL with ⟨rfl, hdL⟩ | ⟨rfl, hdL⟩
  · have h1 : MemoryChunk.Mptr.size = 8 := rfl; rw [h1]
    rcases hdS with rfl | rfl <;> rcases hdL with rfl | rfl <;>
      (try exact absurd rfl hne) <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · have h1 : MemoryChunk.Mptr.size = 8 := rfl; have h2 : MemoryChunk.Mint32.size = 4 := rfl
    rw [h1, h2]
    rcases hdS with rfl | rfl <;> rcases hdL with rfl | rfl | rfl <;> exact Or.inr (by omega)
  · have h1 : MemoryChunk.Mptr.size = 8 := rfl; have h2 : MemoryChunk.Mint32.size = 4 := rfl
    rw [h1, h2]
    rcases hdS with rfl | rfl | rfl <;> rcases hdL with rfl | rfl <;> exact Or.inl (by omega)
  · have h2 : MemoryChunk.Mint32.size = 4 := rfl; rw [h2]
    rcases hdS with rfl | rfl | rfl <;> rcases hdL with rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)

/-- Helper: storing a header field (`dS ≥ 16384`) preserves `BytesIn m b o (List.replicate 16384 0)`. -/
private theorem cctx_hashTable_of_header_store {m m' : Mem} {b : Block} {o : Nat}
    {dS : Int} {cS : MemoryChunk} {vS : Val}
    (hdS : 16384 ≤ dS) (hpos : 1 ≤ b) (hwf : Mem.Wf m)
    (hst : Mem.store cS m b ((o : Int) + dS) vS = some m')
    (hB : BytesIn m b o (List.replicate 16384 0)) :
    BytesIn m' b o (List.replicate 16384 0) :=
  (link_store hpos hst).bytesIn hwf hB fun x hx1 hx2 ⟨_, h1, _⟩ => by
    simp only [List.length_replicate] at hx2; omega

theorem LZ4_prepareTable_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_prepareTable prepareTableSpec := by
  rintro m₀ args ⟨b, o, inputSize, reqTT, oldTT, oldCurOff⟩
    ⟨rfl, hreq, hin_lo, hin_hi, holdTT, holdCur, ⟨k8, hk8⟩, hbd, hW0, hld_cur0, hld_tt0⟩ hflat n
  dsimp only at hreq hin_lo hin_hi holdTT holdCur hk8 hbd hW0 hld_cur0 hld_tt0
  have hb_pos : 1 ≤ b := (block_of_rangePerm hflat.1 hW0 (by omega)).1
  have hb_lt : b < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by omega)).2
  have hvb0 : Mem.validBlock m₀ b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hb_lt
  cstep_entry LZ4_prepareTable
  have hW_m : Mem.rangePerm m b o (o + 16416) .Cur .Writable = true := by mem_fact
  have hld_cur_m : Mem.load .Mint32 m b ((o : Int) + 16400) = some (.Vint (Wrd.repr 32 oldCurOff)) :=
    load_unchanged hL.fr hvb0 (fun _ _ _ => ⟨hb_lt, not_false⟩) hld_cur0
  have hld_tt_m : Mem.load .Mint32 m b ((o : Int) + 16404) = some (.Vint (Wrd.repr 32 oldTT)) :=
    load_unchanged hL.fr hvb0 (fun _ _ _ => ⟨hb_lt, not_false⟩) hld_tt0
  -- Ptrofs unsigned facts for the 5 header field offsets
  have hu16384 : Ptrofs.unsigned (Ptrofs.repr ((o : Int) + 16384)) = (o : Int) + 16384 :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  have hu16392 : Ptrofs.unsigned (Ptrofs.repr ((o : Int) + 16392)) = (o : Int) + 16392 :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  have hu16400 : Ptrofs.unsigned (Ptrofs.repr ((o : Int) + 16400)) = (o : Int) + 16400 :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  have hu16404 : Ptrofs.unsigned (Ptrofs.repr ((o : Int) + 16404)) = (o : Int) + 16404 :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  have hu16408 : Ptrofs.unsigned (Ptrofs.repr ((o : Int) + 16408)) = (o : Int) + 16408 :=
    LibMem.unsigned_repr64 (by omega) (by omega)
  -- Shared tail after the first `if (cctx->tableType != clearedTable) { ... }` block:
  -- runs `if (cctx->currentOffset != 0 && tableType == byU32) cctx->currentOffset += 64 KB;`
  -- followed by `cctx->dictCtx = NULL; cctx->dictionary = NULL; cctx->dictSize = 0;`.
  have hTail :
      ∀ (mA : Mem) (curA ttA : Wrd 32),
        curA = (if prepareNeedsReset oldTT oldCurOff inputSize reqTT then Wrd.repr 32 0 else Wrd.repr 32 oldCurOff) →
        ttA = prepareExpectedTT oldTT oldCurOff inputSize reqTT →
        Mem.Wf mA →
        Mem.rangePerm mA b o (o + 16416) .Cur .Writable = true →
        PermsGe (fun _ _ => True) m₀ mA →
        Mem.load .Mint32 mA b ((o : Int) + 16400) = some (.Vint curA) →
        Mem.load .Mint32 mA b ((o : Int) + 16404) = some (.Vint ttA) →
        (prepareNeedsReset oldTT oldCurOff inputSize reqTT = true →
          BytesIn mA b o (List.replicate 16384 0)) →
        Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mA
          [some (.Vptr b (Ptrofs.repr o)), some (.Vint (Wrd.repr 32 inputSize)),
           some (.Vint (Wrd.repr 32 reqTT))] →
        Wp (ctx S hS) (prepareTableSpec.Post ⟨b, o, inputSize, reqTT, oldTT, oldCurOff⟩
            [.Vptr b (Ptrofs.repr o), .Vint (Wrd.repr 32 inputSize), .Vint (Wrd.repr 32 reqTT)] m₀) n E0
          (.State fn_LZ4_prepareTable .Sskip
            (.Kseq (.Ssequence
              (.Sifthenelse
                (.Eseqand
                  (.Ebinop .One (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
                    440245657037156152883084 T0) T0) (.Eval (.Vint (Wrd.repr 32 0)) T15) T15)
                  (.Ebinop .Oeq (.Evalof (.Evar 22067395104649885 T15) T15) (.Eval (.Vint (Wrd.repr 32 2)) T15) T15) T15)
                (.Sdo (.Eassignop .Oadd
                  (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 440245657037156152883084 T0)
                  (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T15)
                    (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 10)) T15) T15) T15) T0 T0))
                .Sskip)
              (.Ssequence
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 6697572942989 T5)
                  (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T5))
                (.Ssequence
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 1773056465392944269 T3)
                    (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T3))
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 345473050526861 T0)
                    (.Eval (.Vint (Wrd.repr 32 0)) T15) T0))))) .Kstop) e mA) := by
    intro mA curA ttA hcurA httA hwfA hWA hKA hld_curA hld_ttA hhtA hLA
    -- Shared suffix after the `+64 KB` gap `if`: stores `dictCtx = NULL`, `dictionary = NULL`, `dictSize = 0`
    have hClearHist :
        ∀ (mB : Mem),
          Mem.Wf mB →
          Mem.rangePerm mB b o (o + 16416) .Cur .Writable = true →
          PermsGe (fun _ _ => True) m₀ mB →
          Mem.load .Mint32 mB b ((o : Int) + 16400) =
            some (.Vint (prepareExpectedCurOff oldTT oldCurOff inputSize reqTT)) →
          Mem.load .Mint32 mB b ((o : Int) + 16404) =
            some (.Vint (prepareExpectedTT oldTT oldCurOff inputSize reqTT)) →
          (prepareNeedsReset oldTT oldCurOff inputSize reqTT = true →
            BytesIn mB b o (List.replicate 16384 0)) →
          Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mB
            [some (.Vptr b (Ptrofs.repr o)), some (.Vint (Wrd.repr 32 inputSize)),
             some (.Vint (Wrd.repr 32 reqTT))] →
          Wp (ctx S hS) (prepareTableSpec.Post ⟨b, o, inputSize, reqTT, oldTT, oldCurOff⟩
              [.Vptr b (Ptrofs.repr o), .Vint (Wrd.repr 32 inputSize), .Vint (Wrd.repr 32 reqTT)] m₀) n E0
            (.State fn_LZ4_prepareTable .Sskip
              (.Kseq (.Ssequence
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 6697572942989 T5)
                  (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T5))
                (.Ssequence
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 1773056465392944269 T3)
                    (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T3))
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 345473050526861 T0)
                    (.Eval (.Vint (Wrd.repr 32 0)) T15) T0)))) .Kstop) e mB) := by
      intro mB hwfB hWB hKB hld_curB hld_ttB hhtB hLB
      -- 1) `cctx->dictCtx = NULL;` (offset 16392, Mptr)
      refine wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_))
      have hev_cctxB : Cstrategy.EvalSimpleRvalue ge e mB (.Evalof (.Evar 25547532 T5) T5)
          (.Vptr b (Ptrofs.repr o)) := ev_loc hLB (by decide) rfl rfl rfl rfl rfl
      have hlv_dctx := lv_cctx_field (fTy := T5) hev_cctxB foff_dictCtx
      obtain ⟨mC, hstC⟩ := store_aligned_exists (ch := .Mptr) (o := (o : Int) + 16392) (v := .Vlong (Wrd.repr 64 0))
        (rangePerm_sub hWB (by omega) (by show (o : Int) + 16392 + 8 ≤ o + 16416; omega))
        (by decide) ⟨(k8 : Int) + 2049, by have : MemoryChunk.Mptr.align = 8 := rfl; rw [this]; omega⟩
      have hassC : AssignLoc ge T5 mB b (Ptrofs.repr ((o : Int) + 16392)) .Full
          (.Vlong (Wrd.repr 64 0)) E0 mC (.Vlong (Wrd.repr 64 0)) :=
        .assign_loc_value _ .Mptr mC rfl rfl (by simp only [Mem.storev, hu16392]; exact hstC)
      refine wp_assign_at (C := id) rfl hlv_dctx (ev_cast (.esr_val _ _) rfl) rfl hassC rfl rfl ?_
      have hLC : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mC _ :=
        (loc_store_caller hLB hstC hb_pos hb_lt).mono fun b' o' h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hKC := pk_link hKB (link_store hb_pos hstC)
      have hWC := rangePerm_of_store hstC hWB
      have hwfC := Mem.wf_store_of_success hwfB hstC
      have hld_dctxC : Mem.load .Mptr mC b ((o : Int) + 16392) = some (.Vlong (Wrd.repr 64 0)) :=
        load_of_store_same hb_pos hstC
      have hld_curC := cctx_load_other (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) (by omega) hb_pos hstC hld_curB
      have hld_ttC := cctx_load_other (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) (by omega) hb_pos hstC hld_ttB
      have hhtC : prepareNeedsReset oldTT oldCurOff inputSize reqTT = true → BytesIn mC b o (List.replicate 16384 0) :=
        fun h => cctx_hashTable_of_header_store (by omega) hb_pos hwfB hstC (hhtB h)
      -- 2) `cctx->dictionary = NULL;` (offset 16384, Mptr)
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
      have hev_cctxC : Cstrategy.EvalSimpleRvalue ge e mC (.Evalof (.Evar 25547532 T5) T5)
          (.Vptr b (Ptrofs.repr o)) := ev_loc hLC (by decide) rfl rfl rfl rfl rfl
      have hlv_dict := lv_cctx_field (fTy := T3) hev_cctxC foff_dictionary
      obtain ⟨mD, hstD⟩ := store_aligned_exists (ch := .Mptr) (o := (o : Int) + 16384) (v := .Vlong (Wrd.repr 64 0))
        (rangePerm_sub hWC (by omega) (by show (o : Int) + 16384 + 8 ≤ o + 16416; omega))
        (by decide) ⟨(k8 : Int) + 2048, by have : MemoryChunk.Mptr.align = 8 := rfl; rw [this]; omega⟩
      have hassD : AssignLoc ge T3 mC b (Ptrofs.repr ((o : Int) + 16384)) .Full
          (.Vlong (Wrd.repr 64 0)) E0 mD (.Vlong (Wrd.repr 64 0)) :=
        .assign_loc_value _ .Mptr mD rfl rfl (by simp only [Mem.storev, hu16384]; exact hstD)
      refine wp_assign_at (C := id) rfl hlv_dict (ev_cast (.esr_val _ _) rfl) rfl hassD rfl rfl ?_
      have hLD : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mD _ :=
        (loc_store_caller hLC hstD hb_pos hb_lt).mono fun b' o' h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mptr.size = 8 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hKD := pk_link hKC (link_store hb_pos hstD)
      have hWD := rangePerm_of_store hstD hWC
      have hwfD := Mem.wf_store_of_success hwfC hstD
      have hld_dictD : Mem.load .Mptr mD b ((o : Int) + 16384) = some (.Vlong (Wrd.repr 64 0)) :=
        load_of_store_same hb_pos hstD
      have hld_dctxD := cctx_load_other (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) hb_pos hstD hld_dctxC
      have hld_curD := cctx_load_other (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) (by omega) hb_pos hstD hld_curC
      have hld_ttD := cctx_load_other (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) (by omega) hb_pos hstD hld_ttC
      have hhtD : prepareNeedsReset oldTT oldCurOff inputSize reqTT = true → BytesIn mD b o (List.replicate 16384 0) :=
        fun h => cctx_hashTable_of_header_store (by omega) hb_pos hwfC hstD (hhtC h)
      -- 3) `cctx->dictSize = 0;` (offset 16408, Mint32)
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
      have hev_cctxD : Cstrategy.EvalSimpleRvalue ge e mD (.Evalof (.Evar 25547532 T5) T5)
          (.Vptr b (Ptrofs.repr o)) := ev_loc hLD (by decide) rfl rfl rfl rfl rfl
      have hlv_dsz := lv_cctx_field (fTy := T0) hev_cctxD foff_dictSize
      obtain ⟨mE, hstE⟩ := store_aligned_exists (ch := .Mint32) (o := (o : Int) + 16408) (v := .Vint (Wrd.repr 32 0))
        (rangePerm_sub hWD (by omega) (by show (o : Int) + 16408 + 4 ≤ o + 16416; omega))
        (by decide) ⟨2 * (k8 : Int) + 4102, by have : MemoryChunk.Mint32.align = 4 := rfl; rw [this]; omega⟩
      have hassE : AssignLoc ge T0 mD b (Ptrofs.repr ((o : Int) + 16408)) .Full
          (.Vint (Wrd.repr 32 0)) E0 mE (.Vint (Wrd.repr 32 0)) :=
        .assign_loc_value _ .Mint32 mE rfl rfl (by simp only [Mem.storev, hu16408]; exact hstE)
      refine wp_assign_at (C := id) rfl hlv_dsz (.esr_val _ _) rfl hassE rfl rfl ?_
      have hLE : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mE _ :=
        (loc_store_caller hLD hstE hb_pos hb_lt).mono fun b' o' h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint32.size = 4 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hKE := pk_link hKD (link_store hb_pos hstE)
      have hld_dszE : Mem.load .Mint32 mE b ((o : Int) + 16408) = some (.Vint (Wrd.repr 32 0)) :=
        load_of_store_same hb_pos hstE
      have hld_dictE := cctx_load_other (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (by omega) hb_pos hstE hld_dictD
      have hld_dctxE := cctx_load_other (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) (Or.inl ⟨rfl, Or.inr rfl⟩) (by omega) hb_pos hstE hld_dctxD
      have hld_curE := cctx_load_other (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) (by omega) hb_pos hstE hld_curD
      have hld_ttE := cctx_load_other (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) (by omega) hb_pos hstE hld_ttD
      have hhtE : prepareNeedsReset oldTT oldCurOff inputSize reqTT = true → BytesIn mE b o (List.replicate 16384 0) :=
        fun h => cctx_hashTable_of_header_store (by omega) hb_pos hwfD hstE (hhtD h)
      refine wp_det det_val_do ?_
      refine wp_skip_ret_loc' hLE fun m' hu' hu'' => ?_
      have hmod := ret_modif hLE hKE hu' hu''
      have hvbE : Mem.validBlock mE b = true := by
        simp only [Mem.validBlock, decide_eq_true_eq]; have := hLE.next; bomega
      refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hmod⟩
      · exact load_unchanged hu'' hvbE (fun _ _ _ => Or.inl hb_lt) hld_dictE
      · exact load_unchanged hu'' hvbE (fun _ _ _ => Or.inl hb_lt) hld_dctxE
      · exact load_unchanged hu'' hvbE (fun _ _ _ => Or.inl hb_lt) hld_curE
      · exact load_unchanged hu'' hvbE (fun _ _ _ => Or.inl hb_lt) hld_ttE
      · exact load_unchanged hu'' hvbE (fun _ _ _ => Or.inl hb_lt) hld_dszE
      · intro hnr
        exact Mem.loadbytes_unchangedOn hu'' hvbE (fun _ _ _ => Or.inl hb_lt) (hhtE hnr)
    -- Evaluate `if (cctx->currentOffset != 0 && tableType == byU32)`
    refine wp_det det_skip_seq (wp_det det_seq (wp_det det_if ?_))
    have hev_cctxA : Cstrategy.EvalSimpleRvalue ge e mA (.Evalof (.Evar 25547532 T5) T5)
        (.Vptr b (Ptrofs.repr o)) := ev_loc hLA (by decide) rfl rfl rfl rfl rfl
    have hev_curA : Cstrategy.EvalSimpleRvalue ge e mA
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
          440245657037156152883084 T0) T0) (.Vint curA) :=
      ev_load (lv_cctx_field (fTy := T0) hev_cctxA foff_currentOffset) rfl rfl rfl
        (by simp only [Mem.loadv, hu16400]; exact hld_curA)
    have hne0 : semBinaryOperation ge.genvCenv .One (.Vint curA) T0 (.Vint (Wrd.repr 32 0)) T15 mA =
        some (Val.ofBool (decide (curA ≠ Wrd.repr 32 0))) := by
      dsimp only [semBinaryOperation]; unfold semCmp
      rw [show classifyCmp T0 T15 = .default from rfl]; unfold semBinarith
      rw [show classifyBinarith T0 T15 = .i .Unsigned from rfl]; dsimp only [binarithType]
      rw [show semCast (.Vint curA) T0 (.Tint .I32 .Unsigned noattr) mA = some (.Vint curA) from rfl,
          show semCast (.Vint (Wrd.repr 32 0)) T15 (.Tint .I32 .Unsigned noattr) mA = some (.Vint (Wrd.repr 32 0)) from rfl]
      simp only [Wrd.cmpu, Wrd.eq]
      apply congrArg (fun b => some (Val.ofBool b))
      by_cases h : curA = Wrd.repr 32 0
      · subst h; decide
      · have hne : (curA == Wrd.repr 32 0) = false := beq_eq_false_iff_ne.mpr h
        rw [hne, decide_eq_true h]; rfl
    by_cases hcur0 : curA = Wrd.repr 32 0
    · have hne0_f : semBinaryOperation ge.genvCenv .One (.Vint curA) T0 (.Vint (Wrd.repr 32 0)) T15 mA =
          some (Val.ofBool false) := by simpa [hcur0] using hne0
      refine wp_seqand_at (C := id) (b := false) rfl (ev_binop hev_curA (.esr_val _ _) hne0_f) rfl ?_
      refine wp_det (det_val_if (b := false) rfl) ?_
      have hexp : prepareExpectedCurOff oldTT oldCurOff inputSize reqTT = curA := by
        unfold prepareExpectedCurOff; rw [← hcurA, ite_eq_right (by intro h; exact h.1 hcur0)]
      rw [← hexp] at hld_curA; rw [httA] at hld_ttA
      exact hClearHist mA hwfA hWA hKA hld_curA hld_ttA hhtA hLA
    · have hne0_t : semBinaryOperation ge.genvCenv .One (.Vint curA) T0 (.Vint (Wrd.repr 32 0)) T15 mA =
          some (Val.ofBool true) := by simpa [hcur0] using hne0
      refine wp_seqand_at (C := id) (b := true) rfl (ev_binop hev_curA (.esr_val _ _) hne0_t) rfl ?_
      have hev_reqA : Cstrategy.EvalSimpleRvalue ge e mA (.Evalof (.Evar 22067395104649885 T15) T15)
          (.Vint (Wrd.repr 32 reqTT)) := ev_loc hLA (by decide) rfl rfl rfl rfl rfl
      rcases hreq with hreq2 | hreq3
      · subst hreq2
        have heq2 : semBinaryOperation ge.genvCenv .Oeq (.Vint (Wrd.repr 32 2)) T15
            (.Vint (Wrd.repr 32 2)) T15 mA = some (Val.ofBool true) := rfl
        refine wp_paren_at (C := id) rfl (ev_binop hev_reqA (.esr_val _ _) heq2) rfl ?_
        refine wp_det (det_val_if (b := true) rfl) (wp_det det_do ?_)
        -- `cctx->currentOffset += 64 * (1 << 10);`
        have hlv_cur := lv_cctx_field (fTy := T0) hev_cctxA foff_currentOffset
        have hderef_cur : DerefLoc ge T0 mA b (Ptrofs.repr ((o : Int) + 16400)) .Full E0 (.Vint curA) :=
          .deref_loc_value .Mint32 (.Vint curA) rfl rfl (by simp only [Mem.loadv, hu16400]; exact hld_curA)
        have h64k : Cstrategy.EvalSimpleRvalue ge e mA
            (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T15)
              (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 10)) T15) T15) T15)
            (.Vint (Wrd.repr 32 65536)) :=
          ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl
        have hadd_cur : semBinaryOperation ge.genvCenv .Oadd (.Vint curA) T0 (.Vint (Wrd.repr 32 65536)) T15 mA =
            some (.Vint (Wrd.add curA (Wrd.repr 32 65536))) := rfl
        obtain ⟨mB, hstB⟩ := store_aligned_exists (ch := .Mint32) (o := (o : Int) + 16400)
          (v := .Vint (Wrd.add curA (Wrd.repr 32 65536)))
          (rangePerm_sub hWA (by omega) (by show (o : Int) + 16400 + 4 ≤ o + 16416; omega))
          (by decide) ⟨2 * (k8 : Int) + 4100, by have : MemoryChunk.Mint32.align = 4 := rfl; rw [this]; omega⟩
        have hassB : AssignLoc ge T0 mA b (Ptrofs.repr ((o : Int) + 16400)) .Full
            (.Vint (Wrd.add curA (Wrd.repr 32 65536))) E0 mB (.Vint (Wrd.add curA (Wrd.repr 32 65536))) :=
          .assign_loc_value _ .Mint32 mB rfl rfl (by simp only [Mem.storev, hu16400]; exact hstB)
        refine wp_assignop_at (C := id) rfl hlv_cur hderef_cur h64k hadd_cur rfl hassB rfl rfl ?_
        have hLB : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) mB _ :=
          (loc_store_caller hLA hstB hb_pos hb_lt).mono fun b' o' h => by
            rcases h with h | ⟨rfl, h1, h2⟩
            · exact h
            · have hsz : MemoryChunk.Mint32.size = 4 := rfl; exact ⟨rfl, by omega, by omega⟩
        have hKB := pk_link hKA (link_store hb_pos hstB)
        have hWB := rangePerm_of_store hstB hWA
        have hwfB := Mem.wf_store_of_success hwfA hstB
        have hld_curB : Mem.load .Mint32 mB b ((o : Int) + 16400) =
            some (.Vint (prepareExpectedCurOff oldTT oldCurOff inputSize 2)) := by
          have h := load_of_store_same hb_pos hstB
          have hexp : prepareExpectedCurOff oldTT oldCurOff inputSize 2 = Wrd.add curA (Wrd.repr 32 65536) := by
            unfold prepareExpectedCurOff; rw [← hcurA, ite_eq_left ⟨hcur0, rfl⟩]
          rw [hexp]; exact h
        have hld_ttB := cctx_load_other (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
          (by omega) hb_pos hstB (httA ▸ hld_ttA)
        have hhtB : prepareNeedsReset oldTT oldCurOff inputSize 2 = true → BytesIn mB b o (List.replicate 16384 0) :=
          fun h => cctx_hashTable_of_header_store (by omega) hb_pos hwfA hstB (hhtA h)
        refine wp_det det_val_do ?_
        exact hClearHist mB hwfB hWB hKB hld_curB hld_ttB hhtB hLB
      · subst hreq3
        have heq2 : semBinaryOperation ge.genvCenv .Oeq (.Vint (Wrd.repr 32 3)) T15
            (.Vint (Wrd.repr 32 2)) T15 mA = some (Val.ofBool false) := rfl
        refine wp_paren_at (C := id) rfl (ev_binop hev_reqA (.esr_val _ _) heq2) rfl ?_
        refine wp_det (det_val_if (b := false) rfl) ?_
        have hexp : prepareExpectedCurOff oldTT oldCurOff inputSize 3 = curA := by
          unfold prepareExpectedCurOff; rw [← hcurA, ite_eq_right (by intro h; exact absurd h.2 (by omega))]
        rw [← hexp] at hld_curA; rw [httA] at hld_ttA
        exact hClearHist mA hwfA hWA hKA hld_curA hld_ttA hhtA hLA
  -- Now execute the first `if ((tableType_t)cctx->tableType != clearedTable)`
  refine wp_det det_seq (wp_det det_if ?_)
  have hev_cctx0 : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 25547532 T5) T5)
      (.Vptr b (Ptrofs.repr o)) := ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hev_tt0 : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
        22067395104649885 T0) T0) (.Vint (Wrd.repr 32 oldTT)) :=
    ev_load (lv_cctx_field (fTy := T0) hev_cctx0 foff_tableType) rfl rfl rfl
      (by simp only [Mem.loadv, hu16404]; exact hld_tt_m)
  have hcast_tt0 : semCast (.Vint (Wrd.repr 32 oldTT)) T0 T15 m = some (.Vint (Wrd.repr 32 oldTT)) := rfl
  by_cases hold0 : oldTT = 0
  · -- Branch `cctx->tableType == clearedTable` (already cleared, no reset needed)
    subst hold0
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_binop (ev_cast hev_tt0 hcast_tt0) (.esr_val _ _) rfl) ?_
    refine wp_det (det_val_if (b := false) rfl) ?_
    have hnr : prepareNeedsReset 0 oldCurOff inputSize reqTT = false := by simp [prepareNeedsReset]
    exact hTail m (Wrd.repr 32 oldCurOff) (Wrd.repr 32 0)
      (by rw [hnr]; rfl) (by unfold prepareExpectedTT; rw [hnr]; rfl)
      hwf hW_m hK hld_cur_m hld_tt_m (fun h => by rw [hnr] at h; cases h)
      (hL.mono fun _ _ h => absurd h not_false)
  · -- Branch `cctx->tableType != clearedTable`
    have hne_cleared : semBinaryOperation ge.genvCenv .One (.Vint (Wrd.repr 32 oldTT)) T15
        (.Vint (Wrd.repr 32 0)) T15 m = some (Val.ofBool true) := by
      have : oldTT = 1 ∨ oldTT = 2 ∨ oldTT = 3 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_binop (ev_cast hev_tt0 hcast_tt0) (.esr_val _ _) hne_cleared) ?_
    refine wp_det (det_val_if (b := true) rfl) (wp_det det_seq (wp_det det_do ?_))
    -- `(void)0;` from `assert(inputSize >= 0);`
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
      (hev := ev_cast (.esr_val _ _) (show semCast (.Vint (Wrd.repr 32 0)) T15 T9 m = some (.Vint (Wrd.repr 32 0)) from rfl)) ?_
    refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_if ?_))
    -- Shared reset body (`MEM_INIT(cctx->hashTable, 0, 16384); cctx->currentOffset = 0; cctx->tableType = 0;`)
    have hDoReset :
        prepareNeedsReset oldTT oldCurOff inputSize reqTT = true →
        Wp (ctx S hS) (prepareTableSpec.Post ⟨b, o, inputSize, reqTT, oldTT, oldCurOff⟩
            [.Vptr b (Ptrofs.repr o), .Vint (Wrd.repr 32 inputSize), .Vint (Wrd.repr 32 reqTT)] m₀) n E0
          (.State fn_LZ4_prepareTable
            (.Ssequence
              (.Sdo (.Ecall (.Evalof (.Evar 100100301718 T30) T30)
                (.Econs (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 22048174739145361 T1) T1)
                  (.Econs (.Eval (.Vint (Wrd.repr 32 0)) T15)
                    (.Econs (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 14)) T15) T15) .Enil))) T10))
              (.Ssequence
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 440245657037156152883084 T0)
                  (.Eval (.Vint (Wrd.repr 32 0)) T15) T0))
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 22067395104649885 T0)
                  (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T0) T0))))
            (.Kseq (.Ssequence
              (.Sifthenelse
                (.Eseqand
                  (.Ebinop .One (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
                    440245657037156152883084 T0) T0) (.Eval (.Vint (Wrd.repr 32 0)) T15) T15)
                  (.Ebinop .Oeq (.Evalof (.Evar 22067395104649885 T15) T15) (.Eval (.Vint (Wrd.repr 32 2)) T15) T15) T15)
                (.Sdo (.Eassignop .Oadd
                  (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 440245657037156152883084 T0)
                  (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 64)) T15)
                    (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 10)) T15) T15) T15) T0 T0))
                .Sskip)
              (.Ssequence
                (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 6697572942989 T5)
                  (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T5))
                (.Ssequence
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 1773056465392944269 T3)
                    (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T15) T10) T3))
                  (.Sdo (.Eassign (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 345473050526861 T0)
                    (.Eval (.Vint (Wrd.repr 32 0)) T15) T0))))) .Kstop) e m) := by
      intro hnr
      refine wp_det det_seq (wp_det det_do ?_)
      have hrv_ht : Cstrategy.EvalSimpleRvalue ge e m
          (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 22048174739145361 T1) T1)
          (.Vptr b (Ptrofs.repr o)) := by
        have hlv := lv_cctx_field (fTy := T1) hev_cctx0 foff_hashTable
        have hr := ev_ref hlv rfl rfl rfl
        have h0 : Ptrofs.repr ((o : Int) + 0) = Ptrofs.repr o := by simp
        rwa [h0] at hr
      have h16k : Cstrategy.EvalSimpleRvalue ge e m
          (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 14)) T15) T15)
          (.Vint (Wrd.repr 32 16384)) :=
        ev_binop (.esr_val _ _) (.esr_val _ _) rfl
      have hargs : Cstrategy.EvalSimpleList ge e m
          (.Econs (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4) 22048174739145361 T1) T1)
            (.Econs (.Eval (.Vint (Wrd.repr 32 0)) T15)
              (.Econs (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 14)) T15) T15) .Enil)))
          [T10, T15, T11] [.Vptr b (Ptrofs.repr o), .Vint (Wrd.repr 32 0), .Vlong (Wrd.repr 64 16384)] :=
        .esrl_cons _ _ _ _ _ _ _ hrv_ht rfl
          (.esrl_cons _ _ _ _ _ _ _ (.esr_val _ _) rfl
            (.esrl_cons _ _ _ _ _ _ _ h16k rfl .esrl_nil))
      have hW_ht : Mem.rangePerm m b o (o + 16384) .Cur .Writable = true :=
        rangePerm_sub hW_m (by omega) (by omega)
      have hw_ht : Mem.weakValidPointer m b o = true :=
        weakValid_of_rangePerm_le hW_ht (by omega) (by omega) (by omega)
      have hev_memset : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 100100301718 T30) T30)
          (.Vptr memset_blk Ptrofs.zero) :=
        ev_ref (lv_global (hL.get_none (by decide)) (by csp_fact)) rfl rfl rfl
      refine wp_call_ok (c := ctx S hS) (fd := fdC_memset) (sp := memsetSpec)
        (C := id) rfl rfl hev_memset hargs (by csp_fact) rfl (memset_ok S hC)
        ⟨⟨b, o, 0, 16384⟩, ⟨rfl, hW_ht, hw_ht, by dsimp only; omega⟩, fun t v m1 hpost _ => ?_⟩
      rcases hpost with ⟨rfl, rfl, hzero1, hmod1⟩
      have hL1 : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) m1 _ :=
        (loc_link hL hmod1 (fun _ _ _ => trivial)
          (fun i _ _ hfp => by have := hfp.1; bomega)).mono
          fun b' o' ho => by
            rcases ho with ho | ⟨rfl, h1, h2⟩
            · exact absurd ho not_false
            · exact ⟨rfl, h1, by dsimp only at h2; omega⟩
      have hK1 := pk_link hK hmod1
      have hW1 : Mem.rangePerm m1 b o (o + 16416) .Cur .Writable = true :=
        rangePerm_of_modif hmod1 hW_m
      -- `cctx->currentOffset = 0;`
      refine wp_det det_val_do (wp_wf_state fun hwf1 => wp_det det_skip_seq (wp_det det_seq (wp_det det_do ?_)))
      have hev_cctx1 : Cstrategy.EvalSimpleRvalue ge e m1 (.Evalof (.Evar 25547532 T5) T5)
          (.Vptr b (Ptrofs.repr o)) := ev_loc hL1 (by decide) rfl rfl rfl rfl rfl
      have hlv_cur1 := lv_cctx_field (fTy := T0) hev_cctx1 foff_currentOffset
      obtain ⟨m2, hst2⟩ := store_aligned_exists (ch := .Mint32) (o := (o : Int) + 16400) (v := .Vint (Wrd.repr 32 0))
        (rangePerm_sub hW1 (by omega) (by show (o : Int) + 16400 + 4 ≤ o + 16416; omega))
        (by decide) ⟨2 * (k8 : Int) + 4100, by have : MemoryChunk.Mint32.align = 4 := rfl; rw [this]; omega⟩
      have hass2 : AssignLoc ge T0 m1 b (Ptrofs.repr ((o : Int) + 16400)) .Full
          (.Vint (Wrd.repr 32 0)) E0 m2 (.Vint (Wrd.repr 32 0)) :=
        .assign_loc_value _ .Mint32 m2 rfl rfl (by simp only [Mem.storev, hu16400]; exact hst2)
      refine wp_assign_at (C := id) rfl hlv_cur1 (.esr_val _ _) rfl hass2 rfl rfl ?_
      have hL2 : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) m2 _ :=
        (loc_store_caller hL1 hst2 hb_pos hb_lt).mono fun b' o' h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint32.size = 4 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK2 := pk_link hK1 (link_store hb_pos hst2)
      have hW2 := rangePerm_of_store hst2 hW1
      have hwf2 := Mem.wf_store_of_success hwf1 hst2
      have hld_cur2 : Mem.load .Mint32 m2 b ((o : Int) + 16400) = some (.Vint (Wrd.repr 32 0)) :=
        load_of_store_same hb_pos hst2
      have hzero2 := cctx_hashTable_of_header_store (by omega) hb_pos hwf1 hst2 hzero1
      -- `cctx->tableType = 0;`
      refine wp_det det_val_do (wp_det det_skip_seq (wp_det det_do ?_))
      have hev_cctx2 : Cstrategy.EvalSimpleRvalue ge e m2 (.Evalof (.Evar 25547532 T5) T5)
          (.Vptr b (Ptrofs.repr o)) := ev_loc hL2 (by decide) rfl rfl rfl rfl rfl
      have hlv_tt2 := lv_cctx_field (fTy := T0) hev_cctx2 foff_tableType
      obtain ⟨m3, hst3⟩ := store_aligned_exists (ch := .Mint32) (o := (o : Int) + 16404) (v := .Vint (Wrd.repr 32 0))
        (rangePerm_sub hW2 (by omega) (by show (o : Int) + 16404 + 4 ≤ o + 16416; omega))
        (by decide) ⟨2 * (k8 : Int) + 4101, by have : MemoryChunk.Mint32.align = 4 := rfl; rw [this]; omega⟩
      have hass3 : AssignLoc ge T0 m2 b (Ptrofs.repr ((o : Int) + 16404)) .Full
          (.Vint (Wrd.repr 32 0)) E0 m3 (.Vint (Wrd.repr 32 0)) :=
        .assign_loc_value _ .Mint32 m3 rfl rfl (by simp only [Mem.storev, hu16404]; exact hst3)
      refine wp_assign_at (C := id) rfl hlv_tt2 (ev_cast (.esr_val _ _) rfl) rfl hass3 rfl rfl ?_
      have hL3 : Loc ge fn_LZ4_prepareTable e m₀ (cctxFootprint b o) m3 _ :=
        (loc_store_caller hL2 hst3 hb_pos hb_lt).mono fun b' o' h => by
          rcases h with h | ⟨rfl, h1, h2⟩
          · exact h
          · have hsz : MemoryChunk.Mint32.size = 4 := rfl; exact ⟨rfl, by omega, by omega⟩
      have hK3 := pk_link hK2 (link_store hb_pos hst3)
      have hW3 := rangePerm_of_store hst3 hW2
      have hwf3 := Mem.wf_store_of_success hwf2 hst3
      have hld_tt3 : Mem.load .Mint32 m3 b ((o : Int) + 16404) = some (.Vint (Wrd.repr 32 0)) :=
        load_of_store_same hb_pos hst3
      have hld_cur3 := cctx_load_other (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
        (by omega) hb_pos hst3 hld_cur2
      have hzero3 := cctx_hashTable_of_header_store (by omega) hb_pos hwf2 hst3 hzero2
      refine wp_det det_val_do ?_
      exact hTail m3 (Wrd.repr 32 0) (Wrd.repr 32 0)
        (by rw [hnr]; rfl) (by unfold prepareExpectedTT; rw [hnr]; rfl)
        hwf3 hW3 hK3 hld_cur3 hld_tt3 (fun _ => hzero3) hL3
    -- Evaluate the 5-way `||` condition in `LZ4_prepareTable`
    have hev_req0 : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22067395104649885 T15) T15)
        (.Vint (Wrd.repr 32 reqTT)) := ev_loc hL (by decide) rfl rfl rfl rfl rfl
    have hev_in0 : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 22110275238467026 T15) T15)
        (.Vint (Wrd.repr 32 inputSize)) := ev_loc hL (by decide) rfl rfl rfl rfl rfl
    have hev_cur0 : Cstrategy.EvalSimpleRvalue ge e m
        (.Evalof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 25547532 T5) T5) T4) T4)
          440245657037156152883084 T0) T0) (.Vint (Wrd.repr 32 oldCurOff)) :=
      ev_load (lv_cctx_field (fTy := T0) hev_cctx0 foff_currentOffset) rfl rfl rfl
        (by simp only [Mem.loadv, hu16400]; exact hld_cur_m)
    -- Disjunct 1: `(tableType_t)cctx->tableType != tableType`
    by_cases hdiff : (oldTT : Int) ≠ reqTT
    · have hne1 : semBinaryOperation ge.genvCenv .One (.Vint (Wrd.repr 32 oldTT)) T15
          (.Vint (Wrd.repr 32 reqTT)) T15 m = some (Val.ofBool true) := by
        have h1 : oldTT = 1 ∨ oldTT = 2 ∨ oldTT = 3 := by omega
        rcases h1 with rfl | rfl | rfl <;> rcases hreq with rfl | rfl <;>
          (try exact absurd rfl hdiff) <;> rfl
      -- Short-circuit all 4 outer `||` to `1`
      refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor (.Eseqor x _ T15) _ T15) _ T15) (b := true) rfl
        (ev_binop (ev_cast hev_tt0 hcast_tt0) hev_req0 hne1) rfl ?_
      refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) (b := true) rfl (.esr_val _ _) rfl ?_
      refine wp_seqor_at (C := fun x => .Eseqor x _ T15) (b := true) rfl (.esr_val _ _) rfl ?_
      refine wp_seqor_at (C := id) (b := true) rfl (.esr_val _ _) rfl ?_
      refine wp_det (det_val_if (b := true) rfl) ?_
      exact hDoReset (by simp [prepareNeedsReset, hold0, hdiff])
    · -- `oldTT == reqTT`
      have heq_tt : (oldTT : Int) = reqTT := Classical.byContradiction hdiff
      have hne1 : semBinaryOperation ge.genvCenv .One (.Vint (Wrd.repr 32 oldTT)) T15
          (.Vint (Wrd.repr 32 reqTT)) T15 m = some (Val.ofBool false) := by
        rcases hreq with rfl | rfl
        · have : oldTT = 2 := by omega
          subst this; rfl
        · have : oldTT = 3 := by omega
          subst this; rfl
      refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor (.Eseqor x _ T15) _ T15) _ T15) (b := false) rfl
        (ev_binop (ev_cast hev_tt0 hcast_tt0) hev_req0 hne1) rfl ?_
      -- Now evaluate disjunct 2 (`reqTT == 3 && curOff + inputSize >= 0xFFFF`) and disjunct 3 (`reqTT == 2 && curOff > 1GB`)
      rcases hreq with rfl | rfl
      · -- `reqTT = 2` (`byU32`), `oldTT = 2`
        have hold2 : oldTT = 2 := by omega
        subst hold2
        -- Disjunct 2: `2 == 3 && ...` -> false
        refine wp_seqand_at (C := fun x => .Eseqor (.Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) _ T15)
          (b := false) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
        refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eseqor x _ T15) _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
        refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) (b := false) rfl (.esr_val _ _) rfl ?_
        -- Disjunct 3: `2 == 2 && cctx->currentOffset > 1 GB`
        refine wp_seqand_at (C := fun x => .Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15)
          (b := true) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
        have h1gb : Cstrategy.EvalSimpleRvalue ge e m
            (.Ebinop .Omul (.Eval (.Vint (Wrd.repr 32 1)) T15)
              (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T0) (.Eval (.Vint (Wrd.repr 32 30)) T15) T0) T0)
            (.Vint (Wrd.repr 32 (2 ^ 30))) :=
          ev_binop (.esr_val _ _) (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) rfl
        have hgt_1gb : semBinaryOperation ge.genvCenv .Ogt (.Vint (Wrd.repr 32 oldCurOff)) T0
            (.Vint (Wrd.repr 32 (2 ^ 30))) T0 m = some (Val.ofBool (decide (oldCurOff > 2 ^ 30))) := by
          dsimp only [semBinaryOperation]; unfold semCmp
          rw [show classifyCmp T0 T0 = .default from rfl]; unfold semBinarith
          rw [show classifyBinarith T0 T0 = .i .Unsigned from rfl]; dsimp only [binarithType]
          rw [show semCast (.Vint (Wrd.repr 32 oldCurOff)) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 oldCurOff)) from rfl,
              show semCast (.Vint (Wrd.repr 32 (2 ^ 30))) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 (2 ^ 30))) from rfl]
          simp only [Wrd.cmpu, Wrd.ltu, LibMem.unsigned_repr (w := 32) (z := oldCurOff) (by omega) (by omega),
            LibMem.unsigned_repr (w := 32) (z := 2 ^ 30) (by omega) (by omega)]
          congr 1; congr 1; simp only [decide_eq_decide]; omega
        by_cases hbig : oldCurOff > 2 ^ 30
        · rw [decide_eq_true hbig] at hgt_1gb
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) rfl
            (ev_binop hev_cur0 h1gb hgt_1gb) rfl ?_
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor x _ T15) (b := true) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := id) (b := true) rfl (.esr_val _ _) rfl ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          exact hDoReset (by simp [prepareNeedsReset, hbig])
        · rw [decide_eq_false hbig] at hgt_1gb
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) rfl
            (ev_binop hev_cur0 h1gb hgt_1gb) rfl ?_
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor x _ T15) (b := false) rfl (.esr_val _ _) rfl ?_
          -- Disjunct 4: `2 == 1` -> false
          refine wp_paren_at (C := fun x => .Eseqor x _ T15) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
          refine wp_seqor_at (C := id) (b := false) rfl (.esr_val _ _) rfl ?_
          -- Disjunct 5: `inputSize >= (1 << 14) / 16` (`1024`)
          have h1024 : Cstrategy.EvalSimpleRvalue ge e m
              (.Ebinop .Odiv (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 14)) T15) T15)
                (.Eval (.Vint (Wrd.repr 32 16)) T15) T15)
              (.Vint (Wrd.repr 32 1024)) :=
            ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
          have hge1024 : semBinaryOperation ge.genvCenv .Oge (.Vint (Wrd.repr 32 inputSize)) T15
              (.Vint (Wrd.repr 32 1024)) T15 m = some (Val.ofBool (decide (inputSize ≥ 1024))) := by
            dsimp only [semBinaryOperation]; unfold semCmp
            rw [show classifyCmp T15 T15 = .default from rfl]; unfold semBinarith
            rw [show classifyBinarith T15 T15 = .i .Signed from rfl]; dsimp only [binarithType]
            rw [show semCast (.Vint (Wrd.repr 32 inputSize)) T15 (.Tint .I32 .Signed noattr) m =
                  some (.Vint (Wrd.repr 32 inputSize)) from rfl,
                show semCast (.Vint (Wrd.repr 32 1024)) T15 (.Tint .I32 .Signed noattr) m =
                  some (.Vint (Wrd.repr 32 1024)) from rfl]
            simp only [Wrd.cmp, Wrd.lt,
              LibMem.signed_repr32 (z := inputSize) (by omega) (by omega),
              show Wrd.signed (Wrd.repr 32 1024) = 1024 by decide]
            congr 1; congr 1
            by_cases h : inputSize ≥ 1024
            · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
          by_cases hbigIn : inputSize ≥ 1024
          · rw [decide_eq_true hbigIn] at hge1024
            refine wp_paren_at (C := id) rfl (ev_binop hev_in0 h1024 hge1024) rfl ?_
            refine wp_det (det_val_if (b := true) rfl) ?_
            exact hDoReset (by simp [prepareNeedsReset, hbigIn])
          · rw [decide_eq_false hbigIn] at hge1024
            refine wp_paren_at (C := id) rfl (ev_binop hev_in0 h1024 hge1024) rfl ?_
            refine wp_det (det_val_if (b := false) rfl) ?_
            have hnr : prepareNeedsReset 2 oldCurOff inputSize 2 = false := by
              simp [prepareNeedsReset, hbig, hbigIn]
            exact hTail m (Wrd.repr 32 oldCurOff) (Wrd.repr 32 2)
              (by rw [hnr]; rfl) (by unfold prepareExpectedTT; rw [hnr]; rfl)
              hwf hW_m hK hld_cur_m hld_tt_m (fun h => by rw [hnr] at h; cases h)
              (hL.mono fun _ _ h => absurd h not_false)
      · -- `reqTT = 3` (`byU16`), `oldTT = 3`
        have hold3 : oldTT = 3 := by omega
        subst hold3
        -- Disjunct 2: `3 == 3 && (cctx->currentOffset + (unsigned)inputSize >= 0xFFFFU)`
        refine wp_seqand_at (C := fun x => .Eseqor (.Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) _ T15)
          (b := true) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
        have hadd_u32 : semBinaryOperation ge.genvCenv .Oadd (.Vint (Wrd.repr 32 oldCurOff)) T0
            (.Vint (Wrd.repr 32 inputSize)) T0 m =
            some (.Vint (Wrd.repr 32 ((oldCurOff + inputSize.toNat : Nat) : Int))) := by
          dsimp only [semBinaryOperation]; unfold semAdd
          rw [show classifyAdd T0 T0 = .default from rfl]; unfold semBinarith
          rw [show classifyBinarith T0 T0 = .i .Unsigned from rfl]; dsimp only [binarithType]
          rw [show semCast (.Vint (Wrd.repr 32 oldCurOff)) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 oldCurOff)) from rfl,
              show semCast (.Vint (Wrd.repr 32 inputSize)) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 inputSize)) from rfl]
          dsimp only
          congr 1; congr 1
          rw [add_repr]; congr 1; omega
        have hge65535 : semBinaryOperation ge.genvCenv .Oge
            (.Vint (Wrd.repr 32 ((oldCurOff + inputSize.toNat : Nat) : Int))) T0
            (.Vint (Wrd.repr 32 65535)) T0 m =
            some (Val.ofBool (decide ((oldCurOff + inputSize.toNat) % 2 ^ 32 ≥ 65535))) := by
          dsimp only [semBinaryOperation]; unfold semCmp
          rw [show classifyCmp T0 T0 = .default from rfl]; unfold semBinarith
          rw [show classifyBinarith T0 T0 = .i .Unsigned from rfl]; dsimp only [binarithType]
          rw [show semCast (.Vint (Wrd.repr 32 ((oldCurOff + inputSize.toNat : Nat) : Int))) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 ((oldCurOff + inputSize.toNat : Nat) : Int))) from rfl,
              show semCast (.Vint (Wrd.repr 32 65535)) T0 (.Tint .I32 .Unsigned noattr) m =
                some (.Vint (Wrd.repr 32 65535)) from rfl]
          have hus : Wrd.unsigned (Wrd.repr 32 ((oldCurOff + inputSize.toNat : Nat) : Int)) =
              (((oldCurOff + inputSize.toNat) % 2 ^ 32 : Nat) : Int) := by
            simp only [Wrd.unsigned, Wrd.repr, BitVec.toNat_ofInt]
            have h1 : (((oldCurOff + inputSize.toNat : Nat) : Int) % ((2 ^ 32 : Nat) : Int)) =
                (((oldCurOff + inputSize.toNat) % 2 ^ 32 : Nat) : Int) :=
              (Int.natCast_emod _ _).symm
            rw [h1, Int.toNat_natCast]
          have hu65535 : Wrd.unsigned (Wrd.repr 32 65535) = 65535 :=
            LibMem.unsigned_repr (w := 32) (z := 65535) (by omega) (by omega)
          simp only [Wrd.cmpu, Wrd.ltu, hus, hu65535]
          apply congrArg (fun b => some (Val.ofBool b))
          by_cases h : (oldCurOff + inputSize.toNat) % 2 ^ 32 ≥ 65535
          · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
        by_cases hwrap16 : (oldCurOff + inputSize.toNat) % 2 ^ 32 ≥ 65535
        · rw [decide_eq_true hwrap16] at hge65535
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) _ T15) rfl
            (ev_binop (ev_binop hev_cur0 (ev_cast hev_in0 rfl) hadd_u32) (.esr_val _ _) hge65535) rfl ?_
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eseqor x _ T15) _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) (b := true) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor x _ T15) (b := true) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := id) (b := true) rfl (.esr_val _ _) rfl ?_
          refine wp_det (det_val_if (b := true) rfl) ?_
          exact hDoReset (by
            unfold prepareNeedsReset
            simp only [decide_eq_true hwrap16, bne_iff_ne, ne_eq, beq_self_eq_true,
              Bool.or_true, Bool.true_or, Bool.and_true]
            decide)
        · rw [decide_eq_false hwrap16] at hge65535
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15) _ T15) rfl
            (ev_binop (ev_binop hev_cur0 (ev_cast hev_in0 rfl) hadd_u32) (.esr_val _ _) hge65535) rfl ?_
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor (.Eseqor x _ T15) _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) (b := false) rfl (.esr_val _ _) rfl ?_
          -- Disjunct 3: `3 == 2 && ...` -> false
          refine wp_seqand_at (C := fun x => .Eseqor (.Eseqor (.Eparen x typeBool T15) _ T15) _ T15)
            (b := false) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
          refine wp_paren_at (C := fun x => .Eseqor (.Eseqor x _ T15) _ T15) rfl (.esr_val _ _) rfl ?_
          refine wp_seqor_at (C := fun x => .Eseqor x _ T15) (b := false) rfl (.esr_val _ _) rfl ?_
          -- Disjunct 4: `3 == 1` -> false
          refine wp_paren_at (C := fun x => .Eseqor x _ T15) rfl (ev_binop hev_req0 (.esr_val _ _) rfl) rfl ?_
          refine wp_seqor_at (C := id) (b := false) rfl (.esr_val _ _) rfl ?_
          -- Disjunct 5: `inputSize >= 1024`
          have h1024 : Cstrategy.EvalSimpleRvalue ge e m
              (.Ebinop .Odiv (.Ebinop .Oshl (.Eval (.Vint (Wrd.repr 32 1)) T15) (.Eval (.Vint (Wrd.repr 32 14)) T15) T15)
                (.Eval (.Vint (Wrd.repr 32 16)) T15) T15)
              (.Vint (Wrd.repr 32 1024)) :=
            ev_binop (ev_binop (.esr_val _ _) (.esr_val _ _) rfl) (.esr_val _ _) rfl
          have hge1024 : semBinaryOperation ge.genvCenv .Oge (.Vint (Wrd.repr 32 inputSize)) T15
              (.Vint (Wrd.repr 32 1024)) T15 m = some (Val.ofBool (decide (inputSize ≥ 1024))) := by
            dsimp only [semBinaryOperation]; unfold semCmp
            rw [show classifyCmp T15 T15 = .default from rfl]; unfold semBinarith
            rw [show classifyBinarith T15 T15 = .i .Signed from rfl]; dsimp only [binarithType]
            rw [show semCast (.Vint (Wrd.repr 32 inputSize)) T15 (.Tint .I32 .Signed noattr) m =
                  some (.Vint (Wrd.repr 32 inputSize)) from rfl,
                show semCast (.Vint (Wrd.repr 32 1024)) T15 (.Tint .I32 .Signed noattr) m =
                  some (.Vint (Wrd.repr 32 1024)) from rfl]
            simp only [Wrd.cmp, Wrd.lt,
              LibMem.signed_repr32 (z := inputSize) (by omega) (by omega),
              show Wrd.signed (Wrd.repr 32 1024) = 1024 by decide]
            congr 1; congr 1
            by_cases h : inputSize ≥ 1024
            · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
          by_cases hbigIn : inputSize ≥ 1024
          · rw [decide_eq_true hbigIn] at hge1024
            refine wp_paren_at (C := id) rfl (ev_binop hev_in0 h1024 hge1024) rfl ?_
            refine wp_det (det_val_if (b := true) rfl) ?_
            exact hDoReset (by simp [prepareNeedsReset, hbigIn])
          · rw [decide_eq_false hbigIn] at hge1024
            refine wp_paren_at (C := id) rfl (ev_binop hev_in0 h1024 hge1024) rfl ?_
            refine wp_det (det_val_if (b := false) rfl) ?_
            have hnr : prepareNeedsReset 3 oldCurOff inputSize 3 = false := by
              simp [prepareNeedsReset, hwrap16, hbigIn]
            exact hTail m (Wrd.repr 32 oldCurOff) (Wrd.repr 32 3)
              (by rw [hnr]; rfl) (by unfold prepareExpectedTT; rw [hnr]; rfl)
              hwf hW_m hK hld_cur_m hld_tt_m (fun h => by rw [hnr] at h; cases h)
              (hL.mono fun _ _ h => absurd h not_false)

theorem LZ4_prepareTable_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_prepareTable
      (prepareTableSpec.full ge fdC_LZ4_prepareTable) :=
  (LZ4_prepareTable_body S hS hC).ok

/-! ## 6. `LZ4_resetStream_fast` -/

structure ResetStreamFastArgs where
  b : Block
  o : Nat
  oldTT : Nat
  oldCurOff : Nat

def resetStreamFastSpec : WP.Spec where
  X := ResetStreamFastArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o)] ∧
    x.oldTT ≤ 3 ∧ x.oldCurOff < 2 ^ 32 ∧
    8 ∣ x.o ∧ x.o + 16416 < 2 ^ 64 ∧
    Mem.rangePerm m x.b x.o (x.o + 16416) .Cur .Writable = true ∧
    Mem.load .Mint32 m x.b ((x.o : Int) + 16400) = some (.Vint (Wrd.repr 32 x.oldCurOff)) ∧
    Mem.load .Mint32 m x.b ((x.o : Int) + 16404) = some (.Vint (Wrd.repr 32 x.oldTT))
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    PrepareTablePostState m' x.b x.o x.oldTT x.oldCurOff 0 2 ∧
    Modif (cctxFootprint x.b x.o) m m'

theorem LZ4_resetStream_fast_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_resetStream_fast resetStreamFastSpec := by
  rintro m₀ args ⟨b, o, oldTT, oldCurOff⟩ ⟨rfl, holdTT, holdCur, h8, hbd, hW0, hld_cur0, hld_tt0⟩ hflat n
  dsimp only at holdTT holdCur h8 hbd hW0 hld_cur0 hld_tt0
  have hb_lt : b < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by omega)).2
  have hvb0 : Mem.validBlock m₀ b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact hb_lt
  cstep_entry LZ4_resetStream_fast
  have hW_m : Mem.rangePerm m b o (o + 16416) .Cur .Writable = true := by mem_fact
  have hld_cur_m : Mem.load .Mint32 m b ((o : Int) + 16400) = some (.Vint (Wrd.repr 32 oldCurOff)) :=
    load_unchanged hL.fr hvb0 (fun _ _ _ => ⟨hb_lt, not_false⟩) hld_cur0
  have hld_tt_m : Mem.load .Mint32 m b ((o : Int) + 16404) = some (.Vint (Wrd.repr 32 oldTT)) :=
    load_unchanged hL.fr hvb0 (fun _ _ _ => ⟨hb_lt, not_false⟩) hld_tt0
  refine wp_det det_do ?_
  have hev_ctx : Cstrategy.EvalSimpleRvalue ge e m (.Evalof (.Evar 399180 T31) T31)
      (.Vptr b (Ptrofs.repr o)) := ev_loc hL (by decide) rfl rfl rfl rfl rfl
  have hlv_int : Cstrategy.EvalSimpleLvalue ge e m
      (.Efield (.Evalof (.Ederef (.Evalof (.Evar 399180 T31) T31) T28) T28)
        6215048161380034099522811057618 T4) b (Ptrofs.repr o) .Full := by
    have hrv := ev_copy (.esl_deref _ T28 b (Ptrofs.repr o) hev_ctx) rfl rfl rfl
    have h := Cstrategy.EvalSimpleLvalue.esl_field_union
      (.Evalof (.Ederef (.Evalof (.Evar 399180 T31) T31) T28) T28)
      6215048161380034099522811057618 T4 b (Ptrofs.repr o) id_stream_u co_stream_u noattr 0 .Full
      hrv rfl uoff_internal get_co_stream_u
    simpa only [show Ptrofs.add (Ptrofs.repr o) (Ptrofs.repr 0) = Ptrofs.repr o by
      simp [Ptrofs.add, Ptrofs.repr, add_repr]] using h
  have hargs : Cstrategy.EvalSimpleList ge e m
      (.Econs (.Eaddrof (.Efield (.Evalof (.Ederef (.Evalof (.Evar 399180 T31) T31) T28) T28)
          6215048161380034099522811057618 T4) T5)
        (.Econs (.Eval (.Vint (Wrd.repr 32 0)) T15)
          (.Econs (.Eval (.Vint (Wrd.repr 32 2)) T15) .Enil)))
      [T5, T15, T15] [.Vptr b (Ptrofs.repr o), .Vint (Wrd.repr 32 0), .Vint (Wrd.repr 32 2)] :=
    .esrl_cons _ _ _ _ _ _ _ (ev_addrof hlv_int) rfl
      (.esrl_cons _ _ _ _ _ _ _ (.esr_val _ _) rfl
        (.esrl_cons _ _ _ _ _ _ _ (.esr_val _ _) rfl .esrl_nil))
  have hev_prep : Cstrategy.EvalSimpleRvalue ge e m
      (.Evalof (.Evar 96968897984232857504298061679 T32) T32)
      (.Vptr LZ4_prepareTable_blk Ptrofs.zero) :=
    ev_ref (lv_global (hL.get_none (by decide)) (by csp_fact)) rfl rfl rfl
  refine wp_call_ok (c := ctx S hS) (fd := fdC_LZ4_prepareTable) (sp := prepareTableSpec)
    (C := id) rfl rfl hev_prep hargs (findFunct_ptr fptr_LZ4_prepareTable) rfl (LZ4_prepareTable_ok S hS hC)
    ⟨⟨b, o, 0, 2, oldTT, oldCurOff⟩,
     ⟨rfl, Or.inl rfl, Int.le_refl 0, by show (0 : Int) < 2 ^ 31; omega,
      holdTT, holdCur, h8, hbd, hW_m, hld_cur_m, hld_tt_m⟩,
     fun t v m1 hpost _ => ?_⟩
  rcases hpost with ⟨rfl, rfl, hst1, hmod1⟩
  have hL1 : Loc ge fn_LZ4_resetStream_fast e m₀ (cctxFootprint b o) m1 _ :=
    (loc_link hL hmod1 (fun _ _ _ => trivial)
      (fun i _ _ hfp => by have := hfp.1; bomega)).mono
      fun b' o' ho => by
        rcases ho with ho | ho
        · exact absurd ho not_false
        · exact ho
  have hK1 := pk_link hK hmod1
  refine wp_det det_val_do ?_
  refine wp_skip_ret_loc' hL1 fun m' hu' hu'' => ?_
  have hmod := ret_modif hL1 hK1 hu' hu''
  have hvb1 : Mem.validBlock m1 b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; have := hL1.next; bomega
  refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hmod⟩
  · exact load_unchanged hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) hst1.1
  · exact load_unchanged hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) hst1.2.1
  · exact load_unchanged hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) hst1.2.2.1
  · exact load_unchanged hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) hst1.2.2.2.1
  · exact load_unchanged hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) hst1.2.2.2.2.1
  · intro hnr
    exact Mem.loadbytes_unchangedOn hu'' hvb1 (fun _ _ _ => Or.inl hb_lt) (hst1.2.2.2.2.2 hnr)

theorem LZ4_resetStream_fast_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_resetStream_fast
      (resetStreamFastSpec.full ge fdC_LZ4_resetStream_fast) :=
  (LZ4_resetStream_fast_body S hS hC).ok

end Lz4Proof.Compress
