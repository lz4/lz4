import Lz4Proof.Program.Extern
import Lz4Proof.Lib.Perm
import Lz4Proof.Lib.PtrCmp

/-!
# ProofCert verification of `LZ4_copyMatchExact` in `lib/lz4.c` (lines 2299–2318)

Directly verifies the real C function `LZ4_copyMatchExact` from `lib/lz4.c` in the CompCert C
semantics (`SafeCompCert`):
- **No undefined behavior** (including C11 7.24.2.1 `memcpy` disjointness, read/write bounds,
  pointer arithmetic, and integer casts).
- **Functional correctness**: returns `op + length`, fills `[op, op + length)` with `0` when
  `match == op`, and otherwise writes the exact byte-by-byte overlapping LZ4 match copy of period
  `op - match`.
- **Memory framing**: leaves every byte outside `[op, op + length)` untouched.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open SafeCompCert.Compress.MemSpec (BytesIn byteMv)

set_option maxRecDepth 100000

/-! ## Pure specification of LZ4 overlapping match copy -/

/-- Canonical byte-by-byte LZ4 match copy: starting from `acc` (initial prefix of length `offset`),
    appends `n` bytes, each copied from `offset` bytes earlier. -/
def copyMatchAcc (acc : List UInt8) (offset : Nat) : Nat → List UInt8
  | 0 => acc
  | n + 1 =>
      let prev := copyMatchAcc acc offset n
      prev ++ [prev.getD (prev.length - offset) 0]

/-- The `n` output bytes produced by `LZ4_copyMatchExact` when `match < op` with initial bytes
    `pref` of length `op - match > 0`. -/
def copyMatchOut (pref : List UInt8) (n : Nat) : List UInt8 :=
  (copyMatchAcc pref pref.length n).drop pref.length

/-- Closed-form periodic byte list of length `total` repeating `pref` (of length `p > 0`). -/
def periodicList (pref : List UInt8) (total : Nat) : List UInt8 :=
  (List.range total).map (fun i => pref.getD (i % pref.length) 0)

theorem periodicList_length (pref : List UInt8) (total : Nat) :
    (periodicList pref total).length = total := by
  simp [periodicList]

theorem copyMatchAcc_length (acc : List UInt8) (offset n : Nat) :
    (copyMatchAcc acc offset n).length = acc.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copyMatchAcc, ih]; omega

theorem copyMatchAcc_eq_periodic (pref : List UInt8) (_hpos : 0 < pref.length) (n : Nat) :
    copyMatchAcc pref pref.length n = periodicList pref (pref.length + n) := by
  induction n with
  | zero =>
      apply List.ext_getElem
      · simp [copyMatchAcc, periodicList]
      · intro i hi _
        simp only [copyMatchAcc] at hi ⊢
        simp only [periodicList, List.getElem_map, List.getElem_range]
        rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
  | succ k ih =>
      show copyMatchAcc pref pref.length k ++
        [(copyMatchAcc pref pref.length k).getD
          ((copyMatchAcc pref pref.length k).length - pref.length) 0] =
        periodicList pref (pref.length + (k + 1))
      rw [ih, periodicList_length]
      have hrange : pref.length + (k + 1) = (pref.length + k) + 1 := by omega
      rw [hrange]
      simp only [periodicList, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      have hidx : pref.length + k - pref.length = k := by omega
      rw [hidx]
      have hk_lt : k < (List.range (pref.length + k)).length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_lt]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]
      congr 1
      have hmod : (pref.length + k) % pref.length = k % pref.length := by
        rw [Nat.add_comm, Nat.add_mod_right]
      rw [hmod]

theorem periodicList_slice_eq (pref : List UInt8)
    {total avail m : Nat} (hdvd : pref.length ∣ avail) (hge : avail ≤ total) (hm : m ≤ avail) :
    ((periodicList pref total).drop (total - avail)).take m =
      (periodicList pref (total + m)).drop total := by
  rcases hdvd with ⟨q, hq⟩
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, periodicList_length]
    omega
  · intro i hi1 _
    simp only [List.length_take, List.length_drop, periodicList_length] at hi1
    have hi : i < m := by omega
    simp only [List.getElem_take, List.getElem_drop, periodicList, List.getElem_map,
      List.getElem_range]
    congr 1
    have hadd : total + i = (total - avail + i) + pref.length * q := by omega
    rw [hadd, Nat.add_mul_mod_self_left]

theorem periodicList_append_slice (pref : List UInt8)
    {total avail m : Nat} (hdvd : pref.length ∣ avail) (hge : avail ≤ total) (hm : m ≤ avail) :
    periodicList pref total ++ ((periodicList pref total).drop (total - avail)).take m =
      periodicList pref (total + m) := by
  rw [periodicList_slice_eq pref hdvd hge hm]
  have htake : (periodicList pref (total + m)).take total = periodicList pref total := by
    apply List.ext_getElem
    · simp only [List.length_take, periodicList_length]; omega
    · intro i hi _
      simp [periodicList]
  rw [← htake, List.take_append_drop]

/-! ## Specification and ProofCert theorem for `LZ4_copyMatchExact` -/

/-- Arguments for `LZ4_copyMatchExact(op, match, length)`. -/
structure CopyMatchExactArgs where
  b : Block
  op : Nat
  match_ : Nat
  len : Nat
  pref : List UInt8

/-- Specification of `LZ4_copyMatchExact(op, match, length)` in `lib/lz4.c:2299-2318`. -/
def copyMatchExactSpec : WP.Spec where
  X := CopyMatchExactArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.op), .Vptr x.b (Ptrofs.repr x.match_),
      .Vlong (Wrd.repr 64 x.len)] ∧
    x.match_ ≤ x.op ∧
    x.pref.length = x.op - x.match_ ∧
    BytesIn m x.b x.match_ x.pref ∧
    Mem.rangePerm m x.b x.op (x.op + x.len) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.b x.op = true ∧
    Mem.weakValidPointer m x.b x.match_ = true ∧
    x.op + x.len < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vptr x.b (Ptrofs.repr (x.op + x.len)) ∧
    BytesIn m' x.b x.op
      (if x.match_ = x.op then List.replicate x.len 0 else copyMatchOut x.pref x.len) ∧
    Modif (rng x.b x.op (x.op + x.len)) m m'

/-- Body proof of `LZ4_copyMatchExact` directly against `fdC_LZ4_copyMatchExact` of `lib/lz4.c`. -/
theorem LZ4_copyMatchExact_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_copyMatchExact copyMatchExactSpec := by
  rintro m₀ args ⟨b, op0, match0, len0, pref⟩
    ⟨rfl, hle, hplen, hPref, hW, hwOp, hwMatch, hbound⟩ hflat n
  dsimp only at hle hplen hPref hW hwOp hwMatch hbound
  step_entry LZ4_copyMatchExact
  have hwMatch_m : Mem.weakValidPointer m b match0 = true := weakValid_of_permsGe hK hwMatch
  have hwOp_m : Mem.weakValidPointer m b op0 = true := weakValid_of_permsGe hK hwOp
  have hEq : semBinaryOperation ge.genvCenv .Oeq
      (.Vptr b (Ptrofs.repr match0)) T3 (.Vptr b (Ptrofs.repr op0)) T3 m =
      some (Val.ofBool (decide ((match0 : Int) = (op0 : Int)))) :=
    semEq_T3 ge.genvCenv ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hwMatch_m hwOp_m
  csp_steps
  step_if hbranch
  · -- Case 1: `match == op` (`MEM_INIT(op, 0, length); return op + length;`)
    have heq : match0 = op0 := by omega
    csp_steps
    csp_call (memset_ok S hC)
    refine ⟨⟨b, op0, 0, len0⟩, ?_, ?_⟩
    · spec_open
      exact ⟨by step_val, by mem_fact, hwOp_m, by omega⟩
    step_after ⟨rfl, -, hfill, hmod⟩
    step_link hmod
    csp_steps
    step_ret
    refine ⟨rfl, by step_val, ?_, by step_frame⟩
    simp only [heq, ite_true]
    exact hfill
  · -- Case 2: `match < op` (periodic doubling `while` loop + trailing `memcpy`)
    have hlt : match0 < op0 := by omega
    have hppos : 0 < pref.length := by omega
    have hinitBytes : BytesIn m b match0 (periodicList pref (op0 - match0)) := by
      have h0 : periodicList pref (op0 - match0) = pref := by
        rw [← hplen]
        have h := copyMatchAcc_eq_periodic pref hppos 0
        simp only [copyMatchAcc, Nat.add_zero] at h
        exact h.symm
      rw [h0]
      mem_fact
    csp_steps
    -- While loop invariant: `[match0, op)` holds `periodicList pref (op - match0)` and
    -- `pref.length ∣ (op - match_)`.
    refine wp_while_inv (fun t mi => t = E0 ∧
      ∃ op match_ len availOpt,
        match0 ≤ match_ ∧ match_ < op ∧ op0 ≤ op ∧ op + len = op0 + len0 ∧
        pref.length ∣ (op - match_) ∧
        BytesIn mi b match0 (periodicList pref (op - match0)) ∧
        Loc (ctx S hS).ge fn_LZ4_copyMatchExact e m₀ (rng b op0 (op0 + len0)) mi
          [some (.Vptr b (Ptrofs.repr op)), some (.Vptr b (Ptrofs.repr match_)),
           some (.Vlong (Wrd.repr 64 len)), availOpt] ∧
        PermsGe (fun _ _ => True) m₀ mi ∧ m₀.nextblock + 4 ≤ mi.nextblock)
      ⟨rfl, op0, match0, len0, none, Nat.le_refl _, hlt, Nat.le_refl _, rfl,
        by rw [hplen]; exact Nat.dvd_refl _, hinitBytes,
        by loc_weaken, by pk_weaken, hnext⟩ ?_
    mem_clear m
    rintro N hN ih t m ⟨rfl, op, match_, len, availOpt,
      hm0, hmo, hop0, hsum, hdvd, hBytes, hL, hK, hnext⟩ j hj
    refine wp_wf_expr fun hwf => ?_
    have hSub : semBinaryOperation ge.genvCenv .Osub
        (.Vptr b (Ptrofs.repr op)) T3 (.Vptr b (Ptrofs.repr match_)) T3 m =
        some (.Vlong (Wrd.repr 64 ((op : Int) - (match_ : Int)))) :=
      semSub_T3 ge.genvCenv m b op match_
    csp_steps
    step_if hgt
    · -- Loop body: `available = op - match; memcpy(op, match, available); op += available; len -= available; if (available >= 2048) match += available;`
      have hlen_gt : op - match_ < len := by omega
      let avail : Nat := op - match_
      have hSub2 : semBinaryOperation ge.genvCenv .Osub
          (.Vptr b (Ptrofs.repr op)) T3 (.Vptr b (Ptrofs.repr match_)) T3 m =
          some (.Vlong (Wrd.repr 64 ((op : Int) - (match_ : Int)))) :=
        semSub_T3 ge.genvCenv m b op match_
      csp_steps
      step_set
      csp_steps
      let slice := ((periodicList pref (op - match0)).drop ((op - match0) - avail)).take avail
      have hslice_len : slice.length = avail := by
        simp only [slice, avail, List.length_take, List.length_drop, periodicList_length]
        omega
      have hslice_in : BytesIn m b match_ slice := by
        have hw := bytesIn_window hBytes (match_ - match0) avail
          (by rw [periodicList_length]; omega)
        have hoff : ((match0 : Int) + ((match_ - match0 : Nat) : Int)) = (match_ : Int) := by omega
        have hdrop : (op - match0) - avail = match_ - match0 := by omega
        rw [hoff] at hw
        simpa [slice, hdrop] using hw
      have hW_step : Mem.rangePerm m b op (op + avail) .Cur .Writable = true := by
        have hW0 : Mem.rangePerm m b op0 (op0 + len0) .Cur .Writable = true := by mem_fact
        exact rangePerm_sub hW0 (by omega) (by omega)
      have hw_op : Mem.weakValidPointer m b op = true :=
        weakValid_of_rangePerm_le hW_step (by omega) (by omega) (by omega)
      have hw_match : Mem.weakValidPointer m b match_ = true :=
        weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
          (by rw [periodicList_length]; omega)
      csp_call (memcpy_ok S hC)
      refine ⟨⟨b, op, b, match_, slice⟩, ?_, ?_⟩
      · spec_open
        refine ⟨by rw [hslice_len]; step_val, hslice_in, by rw [hslice_len]; exact hW_step,
          hw_op, hw_match, Or.inr (Or.inl (by rw [hslice_len]; omega)),
          by rw [hslice_len]; omega, by rw [hslice_len]; omega⟩
      step_after ⟨rfl, -, hcopied, hmod⟩
      rw [hslice_len] at hmod
      have hprev : BytesIn _ b match0 (periodicList pref (op - match0)) :=
        hmod.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
          rw [periodicList_length] at h2; omega
      step_link hmod
      have hBytes' : BytesIn m b match0 (periodicList pref (op + avail - match0)) := by
        have happ := bytesIn_append hprev (by
          rw [periodicList_length]
          have : (match0 : Int) + (op - match0 : Nat) = (op : Int) := by omega
          rw [this]
          exact hcopied)
        have heq := periodicList_append_slice pref (total := op - match0) (avail := avail)
          (m := avail) hdvd (by omega) (Nat.le_refl avail)
        have hsum2 : (op - match0) + avail = op + avail - match0 := by omega
        rw [hsum2] at heq
        rw [← heq]
        exact happ
      csp_steps
      step_assignop
      csp_steps
      step_assignop
      csp_steps
      step_if h2048
      · -- `available >= 2048`: `match += available`
        csp_steps
        step_assignop
        csp_steps
        exact ih _ _ ⟨rfl, op + avail, match_ + avail, len - avail, some (.Vlong (Wrd.repr 64 avail)),
          by omega, by omega, by omega, by omega,
          by rw [Nat.add_sub_add_right]; exact hdvd,
          hBytes', by loc_weaken, by pk_weaken, hnext⟩ j hj
      · -- `available < 2048`: `match` stays unchanged, distance doubles
        csp_steps
        have hdvd2 : pref.length ∣ (op + avail - match_) := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨2 * q, ?_⟩
          have : op + avail - match_ = 2 * (op - match_) := by omega
          rw [this, hq, ← Nat.mul_assoc, Nat.mul_comm 2 pref.length, Nat.mul_assoc]
        exact ih _ _ ⟨rfl, op + avail, match_, len - avail, some (.Vlong (Wrd.repr 64 avail)),
          hm0, by omega, by omega, by omega, hdvd2,
          hBytes', by loc_weaken, by pk_weaken, hnext⟩ j hj
    · -- Loop exit: `len <= op - match`, trailing `LZ4_memcpy(op, match, len); return op + len;`
      have hlen_le : len ≤ op - match_ := by omega
      let avail : Nat := op - match_
      let slice := ((periodicList pref (op - match0)).drop ((op - match0) - avail)).take len
      have hslice_len : slice.length = len := by
        simp only [slice, avail, List.length_take, List.length_drop, periodicList_length]
        omega
      have hslice_in : BytesIn m b match_ slice := by
        have hw := bytesIn_window hBytes (match_ - match0) len
          (by rw [periodicList_length]; omega)
        have hoff : ((match0 : Int) + ((match_ - match0 : Nat) : Int)) = (match_ : Int) := by omega
        have hdrop : (op - match0) - avail = match_ - match0 := by omega
        rw [hoff] at hw
        simpa [slice, hdrop] using hw
      have hW_tail : Mem.rangePerm m b op (op + len) .Cur .Writable = true := by
        have hW0 : Mem.rangePerm m b op0 (op0 + len0) .Cur .Writable = true := by mem_fact
        exact rangePerm_sub hW0 (by omega) (by omega)
      have hw_op : Mem.weakValidPointer m b op = true :=
        weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
          (by rw [periodicList_length]; omega)
      have hw_match : Mem.weakValidPointer m b match_ = true :=
        weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
          (by rw [periodicList_length]; omega)
      csp_steps
      csp_call (memcpy_ok S hC)
      refine ⟨⟨b, op, b, match_, slice⟩, ?_, ?_⟩
      · spec_open
        refine ⟨by rw [hslice_len]; step_val, hslice_in, by rw [hslice_len]; exact hW_tail,
          hw_op, hw_match, Or.inr (Or.inl (by rw [hslice_len]; omega)),
          by rw [hslice_len]; omega, by rw [hslice_len]; omega⟩
      step_after ⟨rfl, -, hcopied, hmod⟩
      rw [hslice_len] at hmod
      have hprev : BytesIn _ b match0 (periodicList pref (op - match0)) :=
        hmod.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
          rw [periodicList_length] at h2; omega
      step_link hmod
      have hBytes_final : BytesIn m b match0 (periodicList pref (op0 + len0 - match0)) := by
        have happ := bytesIn_append hprev (by
          rw [periodicList_length]
          have : (match0 : Int) + (op - match0 : Nat) = (op : Int) := by omega
          rw [this]
          exact hcopied)
        have heq := periodicList_append_slice pref (total := op - match0) (avail := avail)
          (m := len) hdvd (by omega) hlen_le
        have hsum2 : (op - match0) + len = op0 + len0 - match0 := by omega
        rw [hsum2] at heq
        rw [← heq]
        exact happ
      csp_steps
      step_ret
      refine ⟨rfl, ?_, ?_, by step_frame⟩
      · have hret : (op : Int) + (len : Int) = (op0 : Int) + (len0 : Int) := by omega
        step_val
      · have hne : match0 ≠ op0 := by omega
        simp only [hne, ite_false]
        unfold copyMatchOut
        rw [copyMatchAcc_eq_periodic pref hppos len0]
        have hwin := bytesIn_window hBytes_final (op0 - match0) len0
          (by rw [periodicList_length]; omega)
        have hoff : ((match0 : Int) + ((op0 - match0 : Nat) : Int)) = (op0 : Int) := by omega
        rw [hoff] at hwin
        have htake_eq : ((periodicList pref (op0 + len0 - match0)).drop (op0 - match0)).take len0 =
            (periodicList pref (pref.length + len0)).drop pref.length := by
          have h1 : op0 + len0 - match0 = pref.length + len0 := by omega
          have h2 : op0 - match0 = pref.length := by omega
          rw [h1, h2]
          exact List.take_of_length_le (by simp [periodicList_length])
        rw [htake_eq] at hwin
        exact hwin

/-- Final ProofCert theorem for `LZ4_copyMatchExact` in `lib/lz4.c`:
    every valid call has no undefined behavior in CompCert C and satisfies `copyMatchExactSpec`. -/
theorem LZ4_copyMatchExact_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_copyMatchExact
      (copyMatchExactSpec.full ge fdC_LZ4_copyMatchExact) :=
  (LZ4_copyMatchExact_body S hS hC).ok

end Lz4Proof
