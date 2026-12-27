import Lz4Proof.CopyMatchExact

/-!
# Verification of `LZ4_copyExtDictMatch` (`lib/lz4.c`)

Proves absence of undefined behavior, exact unified LZ4 match-copy semantics across an external
dictionary and the current output block, and memory framing directly on `fn_LZ4_copyExtDictMatch`
from `lib/lz4.c:2328-2343`, composing `memmove_ok`, `memcpy_ok`, and `LZ4_copyMatchExact_ok`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Pure unified specification lemma -/

/-- `getD` on `a ++ b` when `i < a.length`. -/
private theorem getD_append_left (a b : List UInt8) {i : Nat} (h : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  have hlt : i < (a ++ b).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem h,
    List.getElem_append_left h]

/-- `getD` on `a ++ b` when `a.length ≤ i < (a ++ b).length`. -/
private theorem getD_append_right (a b : List UInt8) {i : Nat}
    (hle : a.length ≤ i) (hlt : i < (a ++ b).length) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  have hltb : i - a.length < b.length := by simp at hlt; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hltb,
    List.getElem_append_right hle]

/-- If `length ≤ dictTail.length`, then `copyMatchOut (dictTail ++ pref) length = dictTail.take length`. -/
theorem copyMatchOut_append_le (dictTail pref : List UInt8) {len : Nat}
    (hpos : 0 < dictTail.length) (hle : len ≤ dictTail.length) :
    copyMatchOut (dictTail ++ pref) len = dictTail.take len := by
  have hppos : 0 < (dictTail ++ pref).length := by simp; omega
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic (dictTail ++ pref) hppos len]
  apply List.ext_getElem
  · simp only [List.length_drop, periodicList_length, List.length_take]
    omega
  · intro i hi _
    have hi_len : i < len := by
      simp only [List.length_drop, periodicList_length] at hi; omega
    simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range,
      List.getElem_take]
    have hlt : i < (dictTail ++ pref).length := by simp only [List.length_append]; omega
    have hmod : ((dictTail ++ pref).length + i) % (dictTail ++ pref).length = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    rw [hmod, getD_append_left dictTail pref (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

/-- Key periodicity rotation identity: copying `dictTail` (length `c > 0`) from the external
    dictionary and then running `copyMatchOut (pref ++ dictTail) (len - c)` on the current block
    produces the exact same byte sequence as `copyMatchOut (dictTail ++ pref) len`. -/
theorem copyMatchOut_extDict_split (dictTail pref : List UInt8) {len : Nat}
    (hpos : 0 < dictTail.length) (hgt : dictTail.length < len) :
    dictTail ++ copyMatchOut (pref ++ dictTail) (len - dictTail.length) =
      copyMatchOut (dictTail ++ pref) len := by
  have hp1 : 0 < (pref ++ dictTail).length := by simp; omega
  have hp2 : 0 < (dictTail ++ pref).length := by simp; omega
  have hlen_eq : (pref ++ dictTail).length = (dictTail ++ pref).length := by
    simp [Nat.add_comm]
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic (pref ++ dictTail) hp1 (len - dictTail.length),
      copyMatchAcc_eq_periodic (dictTail ++ pref) hp2 len]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_drop, periodicList_length]
    omega
  · intro i hi _
    simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range]
    by_cases hlt : i < dictTail.length
    · rw [List.getElem_append_left hlt]
      have hmod : ((dictTail ++ pref).length + i) % (dictTail ++ pref).length = i := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [List.length_append]; omega)]
      rw [hmod, getD_append_left dictTail pref hlt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
      let P := (dictTail ++ pref).length
      let c := dictTail.length
      let p := pref.length
      have hP_eq : P = c + p := by simp [P, c, p]
      have hP_pos : 0 < P := hp2
      have hr1 : ((pref ++ dictTail).length + (i - c)) % (pref ++ dictTail).length =
          (i - c) % P := by
        rw [hlen_eq, Nat.add_mod_left]
      have hr2 : ((dictTail ++ pref).length + i) % (dictTail ++ pref).length = i % P :=
        Nat.add_mod_left _ i
      rw [hr1, hr2]
      let r := (i - c) % P
      have hr_lt : r < P := Nat.mod_lt _ hP_pos
      have hi_eq : i = (i - c) + c := by omega
      by_cases hrp : r < p
      · have himod : i % P = c + r := by
          have h1 : i % P = (r + c) % P := by
            rw [hi_eq, Nat.add_mod, Nat.add_mod r c P, show r % P = r from Nat.mod_eq_of_lt hr_lt]
          rw [h1, Nat.mod_eq_of_lt (by omega : r + c < P)]
          omega
        rw [himod, getD_append_left pref dictTail hrp,
          getD_append_right dictTail pref (by omega) (by omega)]
        congr 1
        omega
      · have himod : i % P = r - p := by
          have h1 : i % P = (r + c) % P := by
            rw [hi_eq, Nat.add_mod, Nat.add_mod r c P, show r % P = r from Nat.mod_eq_of_lt hr_lt]
          have hrc : r + c = P + (r - p) := by omega
          rw [h1, hrc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r - p < P)]
        have hrp_lt : r - p < dictTail.length := by
          have : r < dictTail.length + pref.length := by simpa [P] using hr_lt
          omega
        rw [himod, getD_append_right pref dictTail (Nat.not_lt.1 hrp) (by rw [hlen_eq]; exact hr_lt),
          getD_append_left dictTail pref hrp_lt]

/-! ## Specification and ProofCert theorem for `LZ4_copyExtDictMatch` -/

/-- Arguments for `LZ4_copyExtDictMatch(op, inDict, length, lowPrefix, dictEnd)`,
    where `inDict = dictTail.length > 0`. -/
structure CopyExtDictMatchArgs where
  bDst : Block
  op : Nat
  len : Nat
  lowPrefix : Nat
  bDict : Block
  dictEnd : Nat
  dictTail : List UInt8
  pref : List UInt8

/-- Specification of `LZ4_copyExtDictMatch(op, inDict, length, lowPrefix, dictEnd)` in
    `lib/lz4.c`.
    Both branches (`length ≤ inDict` and `length > inDict`) satisfy the same unified
    postcondition `BytesIn m' bDst op (copyMatchOut (dictTail ++ pref) len)`. -/
def copyExtDictMatchSpec : WP.Spec where
  X := CopyExtDictMatchArgs
  Pre := fun m args x =>
    args = [.Vptr x.bDst (Ptrofs.repr x.op), .Vlong (Wrd.repr 64 x.dictTail.length),
      .Vlong (Wrd.repr 64 x.len), .Vptr x.bDst (Ptrofs.repr x.lowPrefix),
      .Vptr x.bDict (Ptrofs.repr x.dictEnd)] ∧
    x.lowPrefix ≤ x.op ∧
    0 < x.dictTail.length ∧
    x.dictTail.length ≤ x.dictEnd ∧
    x.pref.length = x.op - x.lowPrefix ∧
    BytesIn m x.bDict ((x.dictEnd - x.dictTail.length : Nat) : Int) x.dictTail ∧
    BytesIn m x.bDst x.lowPrefix x.pref ∧
    Mem.rangePerm m x.bDst x.op (x.op + x.len) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.bDst x.op = true ∧
    (x.bDict ≠ x.bDst ∨ x.dictEnd ≤ x.op ∨ x.op + x.len ≤ x.dictEnd - x.dictTail.length) ∧
    x.op + x.len < 2 ^ 64 ∧
    x.dictEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vptr x.bDst (Ptrofs.repr (x.op + x.len)) ∧
    BytesIn m' x.bDst x.op (copyMatchOut (x.dictTail ++ x.pref) x.len) ∧
    Modif (rng x.bDst x.op (x.op + x.len)) m m'

/-- Body proof of `LZ4_copyExtDictMatch` directly against `fdC_LZ4_copyExtDictMatch` of
    `lib/lz4.c`, composing `memmove_ok`, `memcpy_ok`, and `LZ4_copyMatchExact_ok`. -/
theorem LZ4_copyExtDictMatch_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_copyExtDictMatch copyExtDictMatchSpec := by
  rintro m₀ args ⟨bDst, op, len, lowPrefix, bDict, dictEnd, dictTail, pref⟩
    ⟨rfl, hlow, hdt_pos, hdt_le, hpref_len, hDict0, hPref0, hW0, hwOp0, hDisj,
      hopBound, hdictBound⟩ hflat n
  dsimp only at hlow hdt_pos hdt_le hpref_len hDict0 hPref0 hW0 hwOp0 hDisj hopBound hdictBound
  let inDict : Nat := dictTail.length
  step_entry LZ4_copyExtDictMatch
  have hDict_m : BytesIn m bDict ((dictEnd - inDict : Nat) : Int) dictTail := by mem_fact
  have hW_m : Mem.rangePerm m bDst op (op + len) .Cur .Writable = true := by mem_fact
  have hwOp_m : Mem.weakValidPointer m bDst op = true := weakValid_of_permsGe hK hwOp0
  have hwDict_m : Mem.weakValidPointer m bDict ((dictEnd - inDict : Nat) : Int) = true :=
    weakValid_of_bytesIn hDict_m (by omega) (by omega) hdt_pos
  have hptr_sub : (Ptrofs.repr (dictEnd : Int)).sub
        ((Ptrofs.repr (sizeof (ctx S hS).ge.genvCenv T2)).mul
          (Ptrofs.ofInt64 (Wrd.repr 64 (inDict : Int)))) =
      Ptrofs.repr ((dictEnd - inDict : Nat) : Int) := by
    rw [show sizeof (ctx S hS).ge.genvCenv T2 = 1 from rfl]
    show Wrd.sub (Wrd.repr 64 (dictEnd : Int))
      (Wrd.mul (Wrd.repr 64 1) (Wrd.repr 64 (Wrd.unsigned (Wrd.repr 64 (inDict : Int))))) =
      Wrd.repr 64 ((dictEnd - inDict : Nat) : Int)
    rw [unsigned_len (by omega), mul_repr, sub_repr]
    congr 1
    omega
  -- Evaluate `if (length <= inDict)`
  csp_steps
  step_if hbranch
  · -- Branch 1: `length ≤ inDict` -> `LZ4_memmove(op, dictEnd - inDict, length); return op + length;`
    have hle : len ≤ inDict := by omega
    let slice := dictTail.take len
    have hslice_len : slice.length = len := by simp [slice, List.length_take]; omega
    have hslice_in : BytesIn m bDict ((dictEnd - inDict : Nat) : Int) slice := by
      have hw := bytesIn_window hDict_m 0 len (by omega)
      simpa [slice] using hw
    csp_steps
    csp_call (memmove_ok S hC)
    refine ⟨⟨bDst, op, bDict, dictEnd - inDict, slice⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hslice_len, hptr_sub], hslice_in,
        by rw [hslice_len]; exact hW_m, hwOp_m, hwDict_m,
        by rw [hslice_len]; omega, by rw [hslice_len]; omega⟩
    step_after ⟨rfl, -, hcopied, hmod⟩
    rw [hslice_len] at hmod
    step_link hmod
    csp_steps
    step_ret
    refine ⟨rfl, by step_val, ?_, by step_frame⟩
    rw [copyMatchOut_append_le dictTail pref hdt_pos hle]
    exact hcopied
  · -- Branch 2: `length > inDict` -> `LZ4_memcpy` dict part + `LZ4_copyMatchExact` current block
    have hgt : inDict < len := by omega
    csp_steps
    have hW_head : Mem.rangePerm m bDst op (op + inDict) .Cur .Writable = true :=
      rangePerm_sub hW_m (by omega) (by omega)
    -- `LZ4_memcpy(op, dictEnd - inDict, inDict);`
    csp_call (memcpy_ok S hC)
    refine ⟨⟨bDst, op, bDict, dictEnd - inDict, dictTail⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hptr_sub], hDict_m, hW_head, hwOp_m, hwDict_m, ?_,
        by omega, by omega⟩
      rcases hDisj with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    step_after ⟨rfl, -, hcopied1, hmod1⟩
    have hPref_m1 : BytesIn m' bDst lowPrefix pref := by
      have hPref_before : BytesIn m bDst lowPrefix pref := by mem_fact
      exact hmod1.bytesIn hwf hPref_before fun i h1 h2 ⟨_, hlo, _⟩ => by omega
    step_link hmod1
    -- Now `[lowPrefix, op + inDict)` holds `pref ++ dictTail`!
    have hPrefDict : BytesIn m bDst lowPrefix (pref ++ dictTail) := by
      have h := bytesIn_append hPref_m1 (by
        have hoff : (lowPrefix : Int) + (pref.length : Int) = (op : Int) := by omega
        rw [hoff]
        exact hcopied1)
      exact h
    have hW_tail : Mem.rangePerm m bDst ((op + inDict : Nat) : Int)
        (((op + inDict : Nat) : Int) + ((len - inDict : Nat) : Int))
        .Cur .Writable = true := by
      have hW_all : Mem.rangePerm m bDst op (op + len) .Cur .Writable = true := by mem_fact
      exact rangePerm_sub hW_all (by omega) (by omega)
    have hwOp2 : Mem.weakValidPointer m bDst (op + inDict) = true :=
      weakValid_of_bytesIn hPrefDict (by omega) (by simp only [List.length_append]; omega)
        (by simp; omega)
    have hwLow : Mem.weakValidPointer m bDst lowPrefix = true :=
      weakValid_of_bytesIn hPrefDict (by omega) (by simp only [List.length_append]; omega)
        (by simp; omega)
    -- `return LZ4_copyMatchExact(op + inDict, lowPrefix, length - inDict);`
    csp_steps
    csp_call (LZ4_copyMatchExact_ok S hS hC)
    refine ⟨⟨bDst, op + inDict, lowPrefix, len - inDict, pref ++ dictTail⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by step_val, by omega, by simp only [List.length_append]; omega,
        hPrefDict, hW_tail, hwOp2, hwLow, by omega⟩
    step_after ⟨rfl, rfl, hcopied2, hmod2⟩
    have hHead_m2 : BytesIn m' bDst op dictTail :=
      hmod2.bytesIn hwf hcopied1 fun i h1 h2 ⟨_, hlo, _⟩ => by omega
    step_link hmod2
    csp_steps
    step_ret
    refine ⟨rfl, ?_, ?_, by step_frame⟩
    · congr 2; omega
    · have hne : lowPrefix ≠ op + inDict := by omega
      simp only [hne, ite_false] at hcopied2
      have hfull := bytesIn_append hHead_m2 (by
        have hoff : (op : Int) + (dictTail.length : Int) = ((op + inDict : Nat) : Int) := by omega
        rw [hoff]
        exact hcopied2)
      rwa [copyMatchOut_extDict_split dictTail pref hdt_pos hgt] at hfull

/-- Final ProofCert theorem for `LZ4_copyExtDictMatch` in `lib/lz4.c`:
    every valid call has no undefined behavior in CompCert C and satisfies
    `copyExtDictMatchSpec`. -/
theorem LZ4_copyExtDictMatch_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_copyExtDictMatch
      (copyExtDictMatchSpec.full ge fdC_LZ4_copyExtDictMatch) :=
  (LZ4_copyExtDictMatch_body S hS hC).ok

end Lz4Proof
