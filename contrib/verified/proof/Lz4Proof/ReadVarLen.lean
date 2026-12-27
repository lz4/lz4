import Lz4Proof.Program.Body
import Lz4Proof.Lib.PtrCmp
import Lz4Proof.Lib.Perm
import Lz4Proof.Lib.Loop

/-!
# Verification of `read_variable_length` (`lib/lz4.c`)

Proves absence of undefined behavior, exact variable-length decoding semantics, and memory framing
directly on the ProofCert-translated C function `fn_read_variable_length` from `lib/lz4.c`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Pure specification of LZ4 variable-length integer decoding -/

/-- The sentinel returned by `read_variable_length` on truncated input (`(size_t)(-1)`). -/
abbrev rvlErrorVal : Nat := 18446744073709551615

/-- Pure specification of `read_variable_length` on the remaining input bytes `bs`.
    - `none` means the input ended before a byte `< 255` was seen (returns `rvl_error`).
    - `some (len, consumed)` means `consumed` bytes (`1 ≤ consumed ≤ bs.length`) were read,
      the first `consumed - 1` bytes are `255`, the last byte is `< 255`, and `len` is their sum. -/
def readVarLenSpec : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
    if b.toNat = 255 then
      match readVarLenSpec rest with
      | none => none
      | some (len, n) => some (255 + len, n + 1)
    else
      some (b.toNat, 1)

theorem readVarLenSpec_bounds {bs : List UInt8} {len n : Nat}
    (h : readVarLenSpec bs = some (len, n)) :
    1 ≤ n ∧ n ≤ bs.length ∧ len < 255 * n := by
  induction bs generalizing len n with
  | nil => simp [readVarLenSpec] at h
  | cons b rest ih =>
    unfold readVarLenSpec at h
    split at h
    · rename_i hb
      cases hr : readVarLenSpec rest with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        cases h
        obtain ⟨h1, h2, h3⟩ := ih hr
        refine ⟨by omega, by simp; omega, by omega⟩
    · rename_i hb
      cases h
      have hlt : b.toNat < 255 := by have := b.toNat_lt; omega
      exact ⟨by omega, by simp, by omega⟩

/-- Stepping past a leading `255` byte in `readVarLenSpec`. -/
theorem readVarLenSpec_cons_255 {b : UInt8} {rest : List UInt8} (hb : b.toNat = 255) :
    readVarLenSpec (b :: rest) =
      (readVarLenSpec rest).map (fun p => (255 + p.1, p.2 + 1)) := by
  simp [readVarLenSpec, hb]
  cases readVarLenSpec rest <;> rfl

/-- Stepping past a leading byte `< 255` in `readVarLenSpec`. -/
theorem readVarLenSpec_cons_ne {b : UInt8} {rest : List UInt8} (hb : b.toNat ≠ 255) :
    readVarLenSpec (b :: rest) = some (b.toNat, 1) := by
  simp [readVarLenSpec, hb]

/-! ## Helper for `(*ipPtr)++` on a `BYTE*` cell in memory -/

/-- Post-increment `(*p)++` where `p` is a simple lvalue evaluating to a writable aligned
    `BYTE*` (`T3`) cell `(bPtr, oPtr)` in memory containing `(bIn, ip)`. -/
theorem wp_postincr_deref_T3 {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
    {k : Cont} {n : Nat} {t : Trace} {m : Mem} {a : Expr} {C : Expr → Expr} {l : Expr}
    {bPtr bIn : Block} {oPtr ip : Int}
    (hf : Exec.findRedex .RV a = some (C, .Epostincr .Incr l T3))
    (hl : Cstrategy.EvalSimpleLvalue c.ge e m l bPtr (Ptrofs.repr oPtr) .Full)
    (hty : T3 = l.typeof)
    (hload : Mem.load .Mptr m bPtr oPtr = some (.Vptr bIn (Ptrofs.repr ip)))
    (hva_w : Mem.validAccess m .Mptr bPtr oPtr .Writable = true)
    (hoPtr : UR 64 oPtr)
    (hw : ∀ m', Mem.store .Mptr m bPtr oPtr (.Vptr bIn (Ptrofs.repr (ip + 1))) = some m' →
      Wp c Q n t (.ExprState f (C (.Eval (.Vptr bIn (Ptrofs.repr ip)) T3)) k e m')) :
    Wp c Q n t (.ExprState f a k e m) := by
  have hst_ex : ∃ m', Mem.store .Mptr m bPtr oPtr (.Vptr bIn (Ptrofs.repr (ip + 1))) = some m' := by
    unfold Mem.store
    simp only [hva_w, ite_true]
    exact ⟨_, rfl⟩
  obtain ⟨m', hstore⟩ := hst_ex
  have ho_u : (Ptrofs.repr oPtr).unsigned = oPtr := ptrofs_unsigned_repr hoPtr
  have hd : DerefLoc c.ge T3 m bPtr (Ptrofs.repr oPtr) .Full E0 (.Vptr bIn (Ptrofs.repr ip)) :=
    .deref_loc_value .Mptr (.Vptr bIn (Ptrofs.repr ip)) rfl rfl
      (by simp only [Mem.loadv, ho_u]; exact hload)
  have hi : semIncrdecr c.ge.genvCenv .Incr (.Vptr bIn (Ptrofs.repr ip)) T3 m =
      some (.Vptr bIn (Ptrofs.repr (ip + 1))) := by
    unfold semIncrdecr semAdd
    rw [show classifyAdd T3 typeInt32s = AddCase.pi T2 .Signed from rfl]
    simp only [semAddPtrInt, Ptrofs.add, Ptrofs.mul]
    rw [show sizeof c.ge.genvCenv T2 = 1 from rfl]
    have h1 : Wrd.mul (Ptrofs.repr 1) (ptrofsOfInt .Signed (1 : Wrd 32)) = Wrd.repr 64 1 := by
      decide
    rw [h1]
    have h2 : Wrd.add (Ptrofs.repr ip) (Wrd.repr 64 1) = Ptrofs.repr (ip + 1) := add_repr ip 1
    rw [h2]
  have hc : semCast (.Vptr bIn (Ptrofs.repr (ip + 1))) (incrdecrType T3) T3 m =
      some (.Vptr bIn (Ptrofs.repr (ip + 1))) := by
    rfl
  have ha : AssignLoc c.ge T3 m bPtr (Ptrofs.repr oPtr) .Full
      (.Vptr bIn (Ptrofs.repr (ip + 1))) E0 m' (.Vptr bIn (Ptrofs.repr (ip + 1))) :=
    .assign_loc_value (.Vptr bIn (Ptrofs.repr (ip + 1))) .Mptr m' rfl rfl
      (by simp only [Mem.storev, ho_u]; exact hstore)
  exact wp_postincr_at hf hl hd hi hc ha (by rfl) hty (hw m' hstore)

/-! ## Specification and ProofCert theorem for `read_variable_length` -/

/-- Arguments for `read_variable_length(ipPtr, ilimit)`. -/
structure ReadVarLenArgs where
  bPtr : Block
  oPtr : Nat
  bIn : Block
  ip0 : Nat
  ilimit : Nat
  bs : List UInt8

/-- Specification of `read_variable_length(ipPtr, ilimit)` in `lib/lz4.c:2268-2295`.
    Supports any `ip0`, `ilimit` in the same input block `bIn` (including `ip0 ≥ ilimit`, in which
    case `bs = []` and `readVarLenSpec [] = none`). -/
def readVarLenSpecC : WP.Spec where
  X := ReadVarLenArgs
  Pre := fun m args x =>
    args = [.Vptr x.bPtr (Ptrofs.repr x.oPtr), .Vptr x.bIn (Ptrofs.repr x.ilimit)] ∧
    Mem.load .Mptr m x.bPtr x.oPtr = some (.Vptr x.bIn (Ptrofs.repr x.ip0)) ∧
    Mem.validAccess m .Mptr x.bPtr x.oPtr .Writable = true ∧
    x.bPtr ≠ x.bIn ∧
    x.bPtr ≠ rvl_error_blk ∧
    Mem.load .Mint64 m rvl_error_blk 0 = some (.Vlong (Wrd.repr 64 rvlErrorVal)) ∧
    BytesIn m x.bIn x.ip0 x.bs ∧
    x.bs.length = x.ilimit - x.ip0 ∧
    Mem.weakValidPointer m x.bIn x.ip0 = true ∧
    Mem.weakValidPointer m x.bIn x.ilimit = true ∧
    x.oPtr + 8 < 2 ^ 64 ∧
    x.ip0 < 2 ^ 64 ∧ x.ilimit < 2 ^ 64 ∧
    255 * x.bs.length < rvlErrorVal
  Post := fun x _ m t v m' =>
    t = E0 ∧
    Modif (rng x.bPtr x.oPtr (x.oPtr + 8)) m m' ∧
    match readVarLenSpec x.bs with
    | some (len, consumed) =>
      v = .Vlong (Wrd.repr 64 len) ∧
      Mem.load .Mptr m' x.bPtr x.oPtr = some (.Vptr x.bIn (Ptrofs.repr (x.ip0 + consumed)))
    | none =>
      v = .Vlong (Wrd.repr 64 rvlErrorVal) ∧
      Mem.load .Mptr m' x.bPtr x.oPtr = some (.Vptr x.bIn (Ptrofs.repr (max x.ip0 x.ilimit)))

/-- `Mem.load .Mint8unsigned` from `BytesIn` at index `k < bs.length`. -/
private theorem load_byte_of_bytesIn {m : Mem} {b : Block} {lo : Int} {bs : List UInt8}
    (hB : BytesIn m b lo bs) {k : Nat} (hk : k < bs.length) :
    Mem.load .Mint8unsigned m b (lo + k) = some (.Vint (Wrd.repr 32 (bs[k]'hk).toNat)) :=
  LibMem.load_byte_of_loadbytes hB hk

/-- `Mem.load .Mptr` after `Mem.store .Mptr` at the same address. -/
private theorem load_mptr_of_store {m m' : Mem} {b : Block} {o : Int} {b' : Block} {ofs' : Ptrofs}
    (hpos : 1 ≤ b) (hs : Mem.store .Mptr m b o (.Vptr b' ofs') = some m') :
    Mem.load .Mptr m' b o = some (.Vptr b' ofs') := by
  have h := load_of_store hpos hs
  simpa [Val.loadResult, MemoryChunk.Mptr, Archi.ptr64] using h

/-- `read_variable_length` body proof directly on `fn_read_variable_length` from `lib/lz4.c`. -/
theorem read_variable_length_body (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    BodyOK S hS fdC_read_variable_length readVarLenSpecC := by
  rintro m₀ args ⟨bPtr, oPtr, bIn, ip0, ilimit, bs⟩
    ⟨rfl, hPtr0, hPermPtr, hne_in, hne_rvl, hRvl0, hBytes0, hLen, hWip0, hWilim,
      hoMax, hipMax, hilimMax, hNoOvf⟩ hflat n
  dsimp only at hPtr0 hPermPtr hne_in hne_rvl hRvl0 hBytes0 hLen hWip0 hWilim hoMax hipMax hilimMax hNoOvf
  have hbPtr_pos : 1 ≤ bPtr := (block_of_load hflat.1 hPtr0).1
  have hoPtr_ur : UR 64 oPtr := ⟨by omega, by omega⟩
  step_entry read_variable_length
  -- `Rvl_t s, length = 0;`
  csp_steps
  step_set
  -- Three `(void)0;` from disabled `assert(...)`
  csp_steps; csp_simple; csp_steps; csp_simple; csp_steps; csp_simple; csp_steps
  -- First guard: `if (unlikely((*ipPtr) >= ilimit)) return rvl_error;`
  have hge0 := semGe_T3 ge.genvCenv (m := m) (b := bIn) (x := (ip0 : Int)) (y := (ilimit : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (weakValid_of_permsGe hK hWip0)
    (weakValid_of_permsGe hK hWilim)
  have hPtr_cur : Mem.load .Mptr m bPtr oPtr = some (.Vptr bIn (Ptrofs.repr ip0)) := by mem_fact
  have hPtr_cur_v : Mem.loadv .Mptr m (.Vptr bPtr (Ptrofs.repr oPtr)) =
      some (.Vptr bIn (Ptrofs.repr ip0)) := by
    simp only [Mem.loadv, ptrofs_unsigned_repr hoPtr_ur]; exact hPtr_cur
  have hRvl_cur : Mem.load .Mint64 m rvl_error_blk 0 = some (.Vlong (Wrd.repr 64 rvlErrorVal)) := by
    mem_fact
  csp_steps
  step_if hfirst
  · -- Branch `ilimit ≤ ip0`: `bs = []`, returns `rvl_error` immediately
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    csp_steps
    step_ret
    refine ⟨rfl, by step_frame, ?_⟩
    simp only [readVarLenSpec]
    refine ⟨trivial, ?_⟩
    have hmax : max (ip0 : Int) (ilimit : Int) = (ip0 : Int) := by omega
    rw [hmax]
    exact hPtr_cur
  · -- Branch `ip0 < ilimit`: read first byte `b0`
    have hip_lt : ip0 < ilimit := by omega
    have hbs_pos : 0 < bs.length := by omega
    have hBytes_cur : BytesIn m bIn ip0 bs := by mem_fact
    have hload0 : Mem.load .Mint8unsigned m bIn ip0 =
        some (.Vint (Wrd.repr 32 (bs[0]'hbs_pos).toNat)) := by
      simpa using load_byte_of_bytesIn hBytes_cur hbs_pos
    have hload0_v : Mem.loadv .Mint8unsigned m (.Vptr bIn (Ptrofs.repr ip0)) =
        some (.Vint (Wrd.repr 32 (bs[0]'hbs_pos).toNat)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ip0)]; exact hload0
    -- `s = **ipPtr;`
    csp_steps
    step_set
    -- `(*ipPtr)++;`
    csp_steps
    have hPerm_cur : Mem.validAccess m .Mptr bPtr oPtr .Writable = true := by mem_fact
    have hPtr_cur2 : Mem.load .Mptr m bPtr oPtr = some (.Vptr bIn (Ptrofs.repr ip0)) := by mem_fact
    refine wp_postincr_deref_T3 rfl (by csp_side) rfl hPtr_cur2 hPerm_cur hoPtr_ur fun m' hst => ?_
    have hlink' := link_store hbPtr_pos hst
    have hPtr_after1 : Mem.load .Mptr m' bPtr oPtr =
        some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + 1))) :=
      load_mptr_of_store hbPtr_pos hst
    step_link hlink'
    -- `length += s;`
    csp_steps
    step_assignop
    -- `if (likely(s != 255)) return length;`
    csp_steps
    step_if hne255
    · -- `b0 ≠ 255`: return `b0` immediately
      csp_steps
      step_ret
      have hspec : readVarLenSpec bs = some ((bs[0]'hbs_pos).toNat, 1) := by
        have hbne : (bs[0]'hbs_pos).toNat ≠ 255 := by
          have hb_lt := (bs[0]'hbs_pos).toNat_lt
          omega
        cases bs with
        | nil => simp at hbs_pos
        | cons hd tl => exact readVarLenSpec_cons_ne hbne
      refine ⟨rfl, by step_frame, ?_⟩
      rw [hspec]
      refine ⟨by step_val, ?_⟩
      exact hPtr_after1
    · -- `b0 = 255`: enter `do { ... } while (s == 255);`
      have hb0_eq : (bs[0]'hbs_pos).toNat = 255 := by
        have hb_lt := (bs[0]'hbs_pos).toNat_lt
        omega
      csp_steps
      let I : Trace → Mem → Prop := fun t m =>
        t = E0 ∧
        ∃ (k : Nat),
          1 ≤ k ∧ k ≤ bs.length ∧
          readVarLenSpec bs =
            (readVarLenSpec (bs.drop k)).map (fun p => (255 * k + p.1, k + p.2)) ∧
          Mem.load .Mptr m bPtr oPtr = some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + (k : Int)))) ∧
          Loc ge fn_read_variable_length e m₀ (rng bPtr oPtr (oPtr + 8)) m
            [some (.Vptr bPtr (Ptrofs.repr oPtr)),
             some (.Vptr bIn (Ptrofs.repr ilimit)),
             some (.Vlong (Wrd.repr 64 255)),
             some (.Vlong (Wrd.repr 64 ((255 * k : Nat) : Int)))] ∧
          PermsGe (fun _ _ => True) m₀ m ∧
          Mem.Wf m ∧
          m₀.nextblock + 3 < m.nextblock
      have hI0 : I E0 m := by
        refine ⟨rfl, 1, Nat.le_refl 1, hbs_pos, ?_, ?_, ?_, by pk_weaken, hwf, hnext⟩
        · cases hbs : bs with
          | nil => simp [hbs] at hbs_pos
          | cons hd tl =>
            have hhd : hd.toNat = 255 := by simpa [hbs] using hb0_eq
            rw [List.drop_succ_cons, List.drop_zero, readVarLenSpec_cons_255 hhd]
            congr 1
            funext p
            exact Prod.ext (by omega) (by omega)
        · exact hPtr_after1
        · rw [hb0_eq] at hL
          have hL2 := Loc.mono hL (W' := rng bPtr oPtr (oPtr + 8))
            (fun _ _ h => Or.elim h (fun hf => False.elim hf) id)
          exact hL2
      refine wp_dowhile_inv I hI0 ?_
      rintro N hN ih _ m ⟨rfl, k, hk1, hk_le, hSpecRel, hPtr_k, hL, hK, hwf, hnext⟩ j hj
      have hPtr_k_v : Mem.loadv .Mptr m (.Vptr bPtr (Ptrofs.repr oPtr)) =
          some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + (k : Int)))) := by
        simp only [Mem.loadv, ptrofs_unsigned_repr hoPtr_ur]; exact hPtr_k
      have hBytes_k : BytesIn m bIn ip0 bs := by mem_fact
      have hRvl_k : Mem.load .Mint64 m rvl_error_blk 0 =
          some (.Vlong (Wrd.repr 64 rvlErrorVal)) := by mem_fact
      have hPerm_k : Mem.validAccess m .Mptr bPtr oPtr .Writable = true := by mem_fact
      have hWip_k : Mem.weakValidPointer m bIn ((ip0 : Int) + (k : Int)) = true :=
        weakValid_of_bytesIn hBytes_k (by omega) (by omega) hbs_pos
      have hWilim_k : Mem.weakValidPointer m bIn ilimit = true :=
        weakValid_of_permsGe hK hWilim
      -- `if (unlikely((*ipPtr) >= ilimit)) return rvl_error;`
      have hge_k := semGe_T3 ge.genvCenv (m := m) (b := bIn)
        (x := (ip0 : Int) + (k : Int)) (y := (ilimit : Int))
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        hWip_k hWilim_k
      csp_steps
      step_if hge_done
      · -- `ip0 + k ≥ ilimit`: `k = bs.length`, input exhausted -> return `rvl_error`
        have hk_end : k = bs.length := by omega
        have hdrop_nil : bs.drop k = [] := List.drop_eq_nil_of_le (by omega)
        have hspec_none : readVarLenSpec bs = none := by
          rw [hSpecRel, hdrop_nil]; rfl
        csp_steps
        step_ret
        refine ⟨rfl, by step_frame, ?_⟩
        rw [hspec_none]
        refine ⟨rfl, ?_⟩
        have hmax : max (ip0 : Int) (ilimit : Int) = (ip0 : Int) + (k : Int) := by omega
        rw [hmax]
        exact hPtr_k
      · -- `ip0 + k < ilimit`: read next byte `bs[k]`
        have hk_lt : k < bs.length := by omega
        have hload_k : Mem.load .Mint8unsigned m bIn ((ip0 : Int) + (k : Int)) =
            some (.Vint (Wrd.repr 32 (bs[k]'hk_lt).toNat)) :=
          load_byte_of_bytesIn hBytes_k hk_lt
        have hload_k_v : Mem.loadv .Mint8unsigned m (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + (k : Int)))) =
            some (.Vint (Wrd.repr 32 (bs[k]'hk_lt).toNat)) := by
          simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((ip0 : Int) + (k : Int)))]
          exact hload_k
        -- `s = **ipPtr;`
        csp_steps
        step_set
        -- `(*ipPtr)++;`
        csp_steps
        refine wp_postincr_deref_T3 rfl (by csp_side) rfl hPtr_k hPerm_k hoPtr_ur fun m' hst => ?_
        have hlink' := link_store hbPtr_pos hst
        have hPtr_k1 : Mem.load .Mptr m' bPtr oPtr =
            some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + ((k + 1 : Nat) : Int)))) := by
          have h := load_mptr_of_store hbPtr_pos hst
          have hcast : (((ip0 : Int) + (k : Int)) + 1) = (ip0 : Int) + ((k + 1 : Nat) : Int) := by omega
          rwa [hcast] at h
        step_link hlink'
        -- `length += s;`
        csp_steps
        step_assignop
        -- `if ((sizeof(length) < 8) && unlikely(...)) return rvl_error;`
        -- On 64-bit, `sizeof(T8) = 8`, so `8 < 8` is false and `&&` short-circuits!
        csp_steps
        step_and hand
        · -- Dead branch (`8 < 8` is false!)
          omega
        · -- Short-circuit false: `Sskip`, then `while (s == 255)` test
          csp_steps
          step_if hwhile
          · -- `bs[k] = 255`: next iteration with `k + 1`
            have hbk_eq : (bs[k]'hk_lt).toNat = 255 := by
              have := (bs[k]'hk_lt).toNat_lt
              omega
            have hSpecRel' : readVarLenSpec bs =
                (readVarLenSpec (bs.drop (k + 1))).map
                  (fun p => (255 * (k + 1) + p.1, (k + 1) + p.2)) := by
              rw [hSpecRel, List.drop_eq_getElem_cons hk_lt,
                readVarLenSpec_cons_255 hbk_eq]
              cases readVarLenSpec (bs.drop (k + 1)) with
              | none => rfl
              | some p =>
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                omega
            csp_steps
            have hPtr_k1_cur : Mem.load .Mptr m bPtr oPtr =
                some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + ((k + 1 : Nat) : Int)))) := by mem_fact
            have hL_next :
                Loc ge fn_read_variable_length e m₀ (rng bPtr oPtr (oPtr + 8)) m
                  [some (.Vptr bPtr (Ptrofs.repr oPtr)),
                   some (.Vptr bIn (Ptrofs.repr ilimit)),
                   some (.Vlong (Wrd.repr 64 255)),
                   some (.Vlong (Wrd.repr 64 ((255 * (k + 1) : Nat) : Int)))] := by
              rw [hbk_eq] at hL
              have hL2 := Loc.mono hL (W' := rng bPtr oPtr (oPtr + 8)) (fun _ _ h => Or.elim h id id)
              have hmul : (255 * k + 255 : Nat) = 255 * (k + 1) := by omega
              rw [hmul] at hL2
              exact hL2
            exact ih _ _ ⟨rfl, k + 1, by omega, by omega, hSpecRel', hPtr_k1_cur,
              hL_next, by pk_weaken, hwf, hnext⟩ j hj
          · -- `bs[k] ≠ 255`: loop ends, `return length;`
            have hbk_ne : (bs[k]'hk_lt).toNat ≠ 255 := by
              have := (bs[k]'hk_lt).toNat_lt
              omega
            have hspec_done :
                readVarLenSpec bs = some (255 * k + (bs[k]'hk_lt).toNat, k + 1) := by
              rw [hSpecRel, List.drop_eq_getElem_cons hk_lt,
                readVarLenSpec_cons_ne hbk_ne]
              rfl
            csp_steps
            step_ret
            refine ⟨rfl, by step_frame, ?_⟩
            rw [hspec_done]
            refine ⟨by step_val, ?_⟩
            have hPtr_k1_cur : Mem.load .Mptr m bPtr oPtr =
                some (.Vptr bIn (Ptrofs.repr ((ip0 : Int) + ((k + 1 : Nat) : Int)))) := by mem_fact
            exact hPtr_k1_cur

/-- Final ProofCert theorem for `read_variable_length` in `lib/lz4.c`:
    every valid call has no undefined behavior in CompCert C and satisfies `readVarLenSpecC`. -/
theorem read_variable_length_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) :
    Transport.SpecOK S p fdC_read_variable_length
      (readVarLenSpecC.full ge fdC_read_variable_length) :=
  (read_variable_length_body S hS).ok

end Lz4Proof
