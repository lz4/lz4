import Lz4Proof.CopyMatchExact

/-!
# Verification of `LZ4_wildCopy8`, `LZ4_wildCopy16`, `LZ4_wildCopy32`, and `LZ4_wildCopy64` (`lib/lz4.c`)

Proves absence of undefined behavior, exact byte semantics, and memory framing directly on
`fn_LZ4_wildCopy8`, `fn_LZ4_wildCopy16`, `fn_LZ4_wildCopy32`, and `fn_LZ4_wildCopy64` from
`lib/lz4.c` in **both** modes used by `LZ4_decompress_generic`:

1. **Disjoint mode** (`*Disjoint_ok`): used for literals and non-overlapping copies.
2. **Overlapping periodic mode** (`*Overlap_ok`): used for match copies in the fast loop
   (`op - match ≥ 8` for `wildCopy8`, `≥ 16` for `wildCopy16` and `wildCopy32`, `≥ 64` for
   `wildCopy64`), producing `copyMatchOut pref (wildCopyLen K op dstEnd)`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## Number of bytes written by `LZ4_wildCopyK` -/

/-- Exact number of bytes written by a `do { copy K; d += K; } while (d < dstEnd);` loop.
    Always a positive multiple of `K` (at least `K` bytes written). -/
def wildCopyLen (K dst dstEnd : Nat) : Nat :=
  K * (if dst < dstEnd then (dstEnd - dst + K - 1) / K else 1)

theorem wildCopyLen_ge {K dst dstEnd : Nat} (hK : 0 < K) :
    K ≤ wildCopyLen K dst dstEnd := by
  unfold wildCopyLen
  split
  · have hq : 1 ≤ (dstEnd - dst + K - 1) / K := by
      rw [Nat.le_div_iff_mul_le hK]; omega
    exact Nat.le_mul_of_pos_right K (by omega)
  · omega

theorem wildCopyLen_dvd (K dst dstEnd : Nat) :
    K ∣ wildCopyLen K dst dstEnd :=
  ⟨_, rfl⟩

/-- If `written` is a multiple of `K` and `dst + written < dstEnd`, then `written + K ≤ wildCopyLen K dst dstEnd`. -/
theorem wildCopyLen_step {K dst dstEnd written : Nat} (hK : 0 < K)
    (hdvd : K ∣ written) (hlt : dst + written < dstEnd) :
    written + K ≤ wildCopyLen K dst dstEnd := by
  rcases hdvd with ⟨q, rfl⟩
  unfold wildCopyLen
  have hlt0 : dst < dstEnd := by omega
  simp only [hlt0, ite_true]
  have hq : q + 1 ≤ (dstEnd - dst + K - 1) / K := by
    rw [Nat.le_div_iff_mul_le hK]
    have hmul : (q + 1) * K = K * q + K := by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    omega
  have : K * q + K = K * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
  rw [this]
  exact Nat.mul_le_mul_left K hq

/-- If `written` is a positive multiple of `K` (`written ≤ wildCopyLen K dst dstEnd`) and
    `dstEnd ≤ dst + written`, then `written = wildCopyLen K dst dstEnd`. -/
theorem wildCopyLen_stop {K dst dstEnd written : Nat} (hK : 0 < K)
    (hdvd : K ∣ written) (hpos : 0 < written)
    (hle : written ≤ wildCopyLen K dst dstEnd) (hdone : dstEnd ≤ dst + written) :
    written = wildCopyLen K dst dstEnd := by
  rcases hdvd with ⟨q, rfl⟩
  unfold wildCopyLen at hle ⊢
  by_cases hlt0 : dst < dstEnd
  · simp only [hlt0, ite_true] at hle ⊢
    have hq_ge : (dstEnd - dst + K - 1) / K ≤ q := by
      have : dstEnd - dst + K - 1 < (q + 1) * K := by
        have hmul : (q + 1) * K = K * q + K := by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
        omega
      have hlt_div : (dstEnd - dst + K - 1) / K < q + 1 := (Nat.div_lt_iff_lt_mul hK).2 this
      omega
    have hge : K * ((dstEnd - dst + K - 1) / K) ≤ K * q := Nat.mul_le_mul_left K hq_ge
    omega
  · simp only [hlt0, ite_false] at hle ⊢
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hpos
      | succ _ => omega
    have hge : K * 1 ≤ K * q := Nat.mul_le_mul_left K hq1
    omega

/-! ## Specifications for `LZ4_wildCopy{8,16,32,64}` -/

/-- Arguments for disjoint `LZ4_wildCopyK(dstPtr, srcPtr, dstEnd)`. -/
structure WildCopyDisjointArgs where
  bDst : Block
  dst : Nat
  bSrc : Block
  src : Nat
  dstEnd : Nat
  bytes : List UInt8

/-- Specification of `LZ4_wildCopyK` in non-overlapping mode (literals, disjoint copies). -/
def wildCopyDisjointSpec (K : Nat) : WP.Spec where
  X := WildCopyDisjointArgs
  Pre := fun m args x =>
    args = [.Vptr x.bDst (Ptrofs.repr x.dst), .Vptr x.bSrc (Ptrofs.repr x.src),
      .Vptr x.bDst (Ptrofs.repr x.dstEnd)] ∧
    x.bytes.length = wildCopyLen K x.dst x.dstEnd ∧
    BytesIn m x.bSrc x.src x.bytes ∧
    Mem.rangePerm m x.bDst x.dst (x.dst + x.bytes.length) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.bDst x.dstEnd = true ∧
    (x.bSrc ≠ x.bDst ∨ x.src + x.bytes.length ≤ x.dst ∨ x.dst + x.bytes.length ≤ x.src) ∧
    x.dst + x.bytes.length < 2 ^ 64 ∧
    x.src + x.bytes.length < 2 ^ 64 ∧
    x.dstEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.bDst x.dst x.bytes ∧
    Modif (rng x.bDst x.dst (x.dst + x.bytes.length)) m m'

/-- Arguments for overlapping periodic `LZ4_wildCopyK(dstPtr, srcPtr, dstEnd)` (fast-loop matches). -/
structure WildCopyOverlapArgs where
  b : Block
  op : Nat
  match_ : Nat
  dstEnd : Nat
  pref : List UInt8

/-- Specification of `LZ4_wildCopyK` in overlapping match-copy mode (`step ≤ op - match_`).
    Each chunk of `step` bytes copied by `memcpy` is disjoint (`src + step ≤ dst`), and the
    overall loop writes `copyMatchOut pref (wildCopyLen K op dstEnd)`. -/
def wildCopyOverlapSpec (K step : Nat) : WP.Spec where
  X := WildCopyOverlapArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.op), .Vptr x.b (Ptrofs.repr x.match_),
      .Vptr x.b (Ptrofs.repr x.dstEnd)] ∧
    x.match_ + step ≤ x.op ∧
    x.pref.length = x.op - x.match_ ∧
    BytesIn m x.b x.match_ x.pref ∧
    Mem.rangePerm m x.b x.op (x.op + wildCopyLen K x.op x.dstEnd) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.b x.dstEnd = true ∧
    x.op + wildCopyLen K x.op x.dstEnd < 2 ^ 64 ∧
    x.dstEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.op (copyMatchOut x.pref (wildCopyLen K x.op x.dstEnd)) ∧
    Modif (rng x.b x.op (x.op + wildCopyLen K x.op x.dstEnd)) m m'

/-! ## Shared helper for slicing `periodicList` in overlap mode -/

private theorem periodicList_self (pref : List UInt8) :
    periodicList pref pref.length = pref := by
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro i hi _
    simp only [periodicList, List.getElem_map, List.getElem_range]
    have hi' : i < pref.length := by simpa [periodicList_length] using hi
    rw [Nat.mod_eq_of_lt hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl

private theorem overlap_chunk_step {m : Mem} {b : Block} {match0 op0 written step : Nat}
    {pref : List UInt8}
    (hplen : pref.length = op0 - match0)
    (hstep : step ≤ op0 - match0)
    (hBytes : BytesIn m b match0 (periodicList pref ((op0 - match0) + written))) :
    let chunk := ((periodicList pref ((op0 - match0) + written)).drop written).take step
    chunk.length = step ∧
    BytesIn m b ((match0 + written : Nat) : Int) chunk ∧
    periodicList pref ((op0 - match0) + written) ++ chunk =
      periodicList pref ((op0 - match0) + (written + step)) := by
  intro chunk
  have hclen : chunk.length = step := by
    simp only [chunk, List.length_take, List.length_drop, periodicList_length]
    omega
  have hcin : BytesIn m b ((match0 + written : Nat) : Int) chunk := by
    have hw := bytesIn_window hBytes written step (by rw [periodicList_length]; omega)
    have hoff : (match0 : Int) + (written : Int) = ((match0 + written : Nat) : Int) := by omega
    rw [hoff] at hw
    exact hw
  have happ : periodicList pref ((op0 - match0) + written) ++ chunk =
      periodicList pref ((op0 - match0) + (written + step)) := by
    have hdvd : pref.length ∣ (op0 - match0) := ⟨1, by omega⟩
    have heq := periodicList_append_slice pref (total := (op0 - match0) + written)
      (avail := op0 - match0) (m := step) hdvd (by omega) hstep
    have hdrop : (op0 - match0) + written - (op0 - match0) = written := by omega
    have hsum : (op0 - match0) + written + step = (op0 - match0) + (written + step) := by omega
    rw [hdrop, hsum] at heq
    exact heq
  exact ⟨hclen, hcin, happ⟩

private theorem bytesIn_copyMatchOut_of_periodic {m : Mem} {b : Block} {match0 op0 n : Nat}
    {pref : List UInt8}
    (hplen : pref.length = op0 - match0) (hppos : 0 < pref.length)
    (hBytes : BytesIn m b match0 (periodicList pref ((op0 - match0) + n))) :
    BytesIn m b op0 (copyMatchOut pref n) := by
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic pref hppos n]
  have hwin := bytesIn_window hBytes (op0 - match0) n (by rw [periodicList_length]; omega)
  have hoff : (match0 : Int) + ((op0 - match0 : Nat) : Int) = (op0 : Int) := by omega
  rw [hoff] at hwin
  have htake : ((periodicList pref ((op0 - match0) + n)).drop (op0 - match0)).take n =
      (periodicList pref (pref.length + n)).drop pref.length := by
    rw [← hplen]
    exact List.take_of_length_le (by simp [periodicList_length])
  rwa [htake] at hwin

/-! ## `LZ4_wildCopy8` (K = 8, step = 8) -/

theorem LZ4_wildCopy8_disjoint_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy8 (wildCopyDisjointSpec 8) := by
  rintro m₀ args ⟨bDst, dst0, bSrc, src0, dstEnd, bytes⟩
    ⟨rfl, hlen, hSrc0, hW0, hwEnd0, hDisj, hdBound, hsBound, hendBound⟩ hflat n
  dsimp only at hlen hSrc0 hW0 hwEnd0 hDisj hdBound hsBound hendBound
  have hK8 : 0 < (8 : Nat) := by omega
  have hlen_ge : 8 ≤ bytes.length := hlen ▸ wildCopyLen_ge hK8
  step_entry LZ4_wildCopy8
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      8 ∣ w ∧ w + 8 ≤ bytes.length ∧
      BytesIn m bDst dst0 (bytes.take w) ∧
      Loc ge fn_LZ4_wildCopy8 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + w : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + w : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    refine ⟨rfl, 0, ⟨0, rfl⟩, by omega, by simpa using bytesIn_nil m bDst dst0,
      by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw8, hDone, hL, hK, hwf, hnext⟩ j hj
  have hSrc_m : BytesIn m bSrc src0 bytes := by mem_fact
  have hW_m : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  let chunk := (bytes.drop w).take 8
  have hclen : chunk.length = 8 := by simp [chunk, List.length_take, List.length_drop]; omega
  have hcin : BytesIn m bSrc ((src0 + w : Nat) : Int) chunk := by
    have hw := bytesIn_window hSrc_m w 8 (by omega)
    have hoff : (src0 : Int) + (w : Int) = ((src0 + w : Nat) : Int) := by omega
    rwa [hoff] at hw
  have hW_step : Mem.rangePerm m bDst ((dst0 + w : Nat) : Int)
      (((dst0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m bDst ((dst0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m bSrc ((src0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc_m (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0 + w, bSrc, src0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s, ?_,
      by rw [hclen]; omega, by rw [hclen]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hclen]; omega))
    · exact Or.inr (Or.inr (by rw [hclen]; omega))
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' bDst dst0 (bytes.take w) :=
    hmod.bytesIn hwf hDone fun i h1 h2 ⟨_, hlo, _⟩ => by
      simp only [List.length_take] at h2; omega
  step_link hmod
  have hDone' : BytesIn m bDst dst0 (bytes.take (w + 8)) := by
    have happ := bytesIn_append hprev (by
      simp only [List.length_take]
      have : (dst0 : Int) + ((min w bytes.length : Nat) : Int) = ((dst0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    have htake : bytes.take w ++ chunk = bytes.take (w + 8) := by
      apply List.ext_getElem
      · simp [chunk, List.length_take, List.length_drop]; omega
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [chunk, List.getElem_take, List.getElem_drop, List.length_take]
          congr 1; omega
    rwa [htake] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m bDst ((dst0 + (w + 8) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m bDst dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := bDst)
    (x := ((dst0 + (w + 8) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy8 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + (w + 8) : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + (w + 8) : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · -- `dst0 + (w + 8) < dstEnd`: continue loop
    have hdvd' : 8 ∣ (w + 8) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw8' : (w + 8) + 8 ≤ bytes.length := by
      rw [hlen]; exact wildCopyLen_step hK8 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 8, hdvd', hw8', hDone', hL, by pk_weaken, hwf, hnext⟩ j hj
  · -- `dstEnd ≤ dst0 + (w + 8)`: loop done, `w + 8 = bytes.length`
    have hdvd' : 8 ∣ (w + 8) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 8 = bytes.length := by
      rw [hlen] at hw8 ⊢
      exact wildCopyLen_stop hK8 hdvd' (by omega) hw8 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull, List.take_length] at hDone'
    exact hDone'

theorem LZ4_wildCopy8_disjoint_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy8
      ((wildCopyDisjointSpec 8).full ge fdC_LZ4_wildCopy8) :=
  (LZ4_wildCopy8_disjoint_body S hS hC).ok

theorem LZ4_wildCopy8_overlap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy8 (wildCopyOverlapSpec 8 8) := by
  rintro m₀ args ⟨b, op0, match0, dstEnd, pref⟩
    ⟨rfl, hstep, hplen, hPref0, hW0, hwEnd0, hopBound, hendBound⟩ hflat n
  dsimp only at hstep hplen hPref0 hW0 hwEnd0 hopBound hendBound
  have hK8 : 0 < (8 : Nat) := by omega
  let totalLen := wildCopyLen 8 op0 dstEnd
  have hlen_ge : 8 ≤ totalLen := wildCopyLen_ge hK8
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_wildCopy8
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      8 ∣ w ∧ w + 8 ≤ totalLen ∧
      BytesIn m b match0 (periodicList pref ((op0 - match0) + w)) ∧
      Loc ge fn_LZ4_wildCopy8 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    have hP : BytesIn m b match0 (periodicList pref ((op0 - match0) + 0)) := by
      have hm : BytesIn m b match0 pref := by mem_fact
      have heq : periodicList pref ((op0 - match0) + 0) = pref := by
        rw [Nat.add_zero, ← hplen]; exact periodicList_self pref
      rwa [heq]
    exact ⟨rfl, 0, ⟨0, rfl⟩, by omega, hP, by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw8, hBytes, hL, hK, hwf, hnext⟩ j hj
  have hW_m : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  obtain ⟨hclen, hcin, happ_eq⟩ := overlap_chunk_step hplen (by omega : 8 ≤ op0 - match0) hBytes
  let chunk := ((periodicList pref ((op0 - match0) + w)).drop w).take 8
  have hW_step : Mem.rangePerm m b ((op0 + w : Nat) : Int)
      (((op0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m b ((op0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m b ((match0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
      (by rw [periodicList_length]; omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op0 + w, b, match0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s,
      Or.inr (Or.inl (by rw [hclen]; omega)),
      by rw [hclen]; omega, by rw [hclen]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' b match0 (periodicList pref ((op0 - match0) + w)) :=
    hmod.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
      rw [periodicList_length] at h2; omega
  step_link hmod
  have hBytes' : BytesIn m b match0 (periodicList pref ((op0 - match0) + (w + 8))) := by
    have happ := bytesIn_append hprev (by
      rw [periodicList_length]
      have : (match0 : Int) + (((op0 - match0) + w : Nat) : Int) = ((op0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    rwa [happ_eq] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m b ((op0 + (w + 8) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := b)
    (x := ((op0 + (w + 8) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy8 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + (w + 8) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + (w + 8) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 8 ∣ (w + 8) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw8' : (w + 8) + 8 ≤ totalLen := wildCopyLen_step hK8 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 8, hdvd', hw8', hBytes', hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 8 ∣ (w + 8) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 8 = totalLen := wildCopyLen_stop hK8 hdvd' (by omega) hw8 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull] at hBytes'
    exact bytesIn_copyMatchOut_of_periodic hplen hppos hBytes'

theorem LZ4_wildCopy8_overlap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy8
      ((wildCopyOverlapSpec 8 8).full ge fdC_LZ4_wildCopy8) :=
  (LZ4_wildCopy8_overlap_body S hS hC).ok

/-! ## `LZ4_wildCopy16` (K = 16, step = 16) -/

theorem LZ4_wildCopy16_disjoint_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy16 (wildCopyDisjointSpec 16) := by
  rintro m₀ args ⟨bDst, dst0, bSrc, src0, dstEnd, bytes⟩
    ⟨rfl, hlen, hSrc0, hW0, hwEnd0, hDisj, hdBound, hsBound, hendBound⟩ hflat n
  dsimp only at hlen hSrc0 hW0 hwEnd0 hDisj hdBound hsBound hendBound
  have hK16 : 0 < (16 : Nat) := by omega
  have hlen_ge : 16 ≤ bytes.length := hlen ▸ wildCopyLen_ge hK16
  step_entry LZ4_wildCopy16
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      16 ∣ w ∧ w + 16 ≤ bytes.length ∧
      BytesIn m bDst dst0 (bytes.take w) ∧
      Loc ge fn_LZ4_wildCopy16 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + w : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + w : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    refine ⟨rfl, 0, ⟨0, rfl⟩, by omega, by simpa using bytesIn_nil m bDst dst0,
      by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw16, hDone, hL, hK, hwf, hnext⟩ j hj
  have hSrc_m : BytesIn m bSrc src0 bytes := by mem_fact
  have hW_m : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  let chunk := (bytes.drop w).take 16
  have hclen : chunk.length = 16 := by simp [chunk, List.length_take, List.length_drop]; omega
  have hcin : BytesIn m bSrc ((src0 + w : Nat) : Int) chunk := by
    have hw := bytesIn_window hSrc_m w 16 (by omega)
    have hoff : (src0 : Int) + (w : Int) = ((src0 + w : Nat) : Int) := by omega
    rwa [hoff] at hw
  have hW_step : Mem.rangePerm m bDst ((dst0 + w : Nat) : Int)
      (((dst0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m bDst ((dst0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m bSrc ((src0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc_m (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0 + w, bSrc, src0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s, ?_,
      by rw [hclen]; omega, by rw [hclen]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hclen]; omega))
    · exact Or.inr (Or.inr (by rw [hclen]; omega))
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' bDst dst0 (bytes.take w) :=
    hmod.bytesIn hwf hDone fun i h1 h2 ⟨_, hlo, _⟩ => by
      simp only [List.length_take] at h2; omega
  step_link hmod
  have hDone' : BytesIn m bDst dst0 (bytes.take (w + 16)) := by
    have happ := bytesIn_append hprev (by
      simp only [List.length_take]
      have : (dst0 : Int) + ((min w bytes.length : Nat) : Int) = ((dst0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    have htake : bytes.take w ++ chunk = bytes.take (w + 16) := by
      apply List.ext_getElem
      · simp [chunk, List.length_take, List.length_drop]; omega
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [chunk, List.getElem_take, List.getElem_drop, List.length_take]
          congr 1; omega
    rwa [htake] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m bDst ((dst0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m bDst dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := bDst)
    (x := ((dst0 + (w + 16) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy16 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + (w + 16) : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + (w + 16) : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 16 ∣ (w + 16) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw16' : (w + 16) + 16 ≤ bytes.length := by
      rw [hlen]; exact wildCopyLen_step hK16 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 16, hdvd', hw16', hDone', hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 16 ∣ (w + 16) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 16 = bytes.length := by
      rw [hlen] at hw16 ⊢
      exact wildCopyLen_stop hK16 hdvd' (by omega) hw16 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull, List.take_length] at hDone'
    exact hDone'

theorem LZ4_wildCopy16_disjoint_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy16
      ((wildCopyDisjointSpec 16).full ge fdC_LZ4_wildCopy16) :=
  (LZ4_wildCopy16_disjoint_body S hS hC).ok

theorem LZ4_wildCopy16_overlap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy16 (wildCopyOverlapSpec 16 16) := by
  rintro m₀ args ⟨b, op0, match0, dstEnd, pref⟩
    ⟨rfl, hstep, hplen, hPref0, hW0, hwEnd0, hopBound, hendBound⟩ hflat n
  dsimp only at hstep hplen hPref0 hW0 hwEnd0 hopBound hendBound
  have hK16 : 0 < (16 : Nat) := by omega
  let totalLen := wildCopyLen 16 op0 dstEnd
  have hlen_ge : 16 ≤ totalLen := wildCopyLen_ge hK16
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_wildCopy16
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      16 ∣ w ∧ w + 16 ≤ totalLen ∧
      BytesIn m b match0 (periodicList pref ((op0 - match0) + w)) ∧
      Loc ge fn_LZ4_wildCopy16 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    have hP : BytesIn m b match0 (periodicList pref ((op0 - match0) + 0)) := by
      have hm : BytesIn m b match0 pref := by mem_fact
      have heq : periodicList pref ((op0 - match0) + 0) = pref := by
        rw [Nat.add_zero, ← hplen]; exact periodicList_self pref
      rwa [heq]
    exact ⟨rfl, 0, ⟨0, rfl⟩, by omega, hP, by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw16, hBytes, hL, hK, hwf, hnext⟩ j hj
  have hW_m : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  obtain ⟨hclen, hcin, happ_eq⟩ := overlap_chunk_step hplen (by omega : 16 ≤ op0 - match0) hBytes
  let chunk := ((periodicList pref ((op0 - match0) + w)).drop w).take 16
  have hW_step : Mem.rangePerm m b ((op0 + w : Nat) : Int)
      (((op0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m b ((op0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m b ((match0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
      (by rw [periodicList_length]; omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op0 + w, b, match0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s,
      Or.inr (Or.inl (by rw [hclen]; omega)),
      by rw [hclen]; omega, by rw [hclen]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' b match0 (periodicList pref ((op0 - match0) + w)) :=
    hmod.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
      rw [periodicList_length] at h2; omega
  step_link hmod
  have hBytes' : BytesIn m b match0 (periodicList pref ((op0 - match0) + (w + 16))) := by
    have happ := bytesIn_append hprev (by
      rw [periodicList_length]
      have : (match0 : Int) + (((op0 - match0) + w : Nat) : Int) = ((op0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    rwa [happ_eq] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m b ((op0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := b)
    (x := ((op0 + (w + 16) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy16 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + (w + 16) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + (w + 16) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 16 ∣ (w + 16) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw16' : (w + 16) + 16 ≤ totalLen := wildCopyLen_step hK16 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 16, hdvd', hw16', hBytes', hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 16 ∣ (w + 16) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 16 = totalLen := wildCopyLen_stop hK16 hdvd' (by omega) hw16 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull] at hBytes'
    exact bytesIn_copyMatchOut_of_periodic hplen hppos hBytes'

theorem LZ4_wildCopy16_overlap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy16
      ((wildCopyOverlapSpec 16 16).full ge fdC_LZ4_wildCopy16) :=
  (LZ4_wildCopy16_overlap_body S hS hC).ok

/-! ## `LZ4_wildCopy32` (K = 32, implemented as two 16-byte `memcpy`s, so step = 16!) -/

theorem LZ4_wildCopy32_disjoint_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy32 (wildCopyDisjointSpec 32) := by
  rintro m₀ args ⟨bDst, dst0, bSrc, src0, dstEnd, bytes⟩
    ⟨rfl, hlen, hSrc0, hW0, hwEnd0, hDisj, hdBound, hsBound, hendBound⟩ hflat n
  dsimp only at hlen hSrc0 hW0 hwEnd0 hDisj hdBound hsBound hendBound
  have hK32 : 0 < (32 : Nat) := by omega
  have hlen_ge : 32 ≤ bytes.length := hlen ▸ wildCopyLen_ge hK32
  step_entry LZ4_wildCopy32
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      32 ∣ w ∧ w + 32 ≤ bytes.length ∧
      BytesIn m bDst dst0 (bytes.take w) ∧
      Loc ge fn_LZ4_wildCopy32 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + w : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + w : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    refine ⟨rfl, 0, ⟨0, rfl⟩, by omega, by simpa using bytesIn_nil m bDst dst0,
      by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw32, hDone, hL, hK, hwf, hnext⟩ j hj
  -- First 16-byte `memcpy(d, s, 16)`
  have hSrc_m : BytesIn m bSrc src0 bytes := by mem_fact
  have hW_m : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  let c1 := (bytes.drop w).take 16
  have hc1_len : c1.length = 16 := by simp [c1, List.length_take, List.length_drop]; omega
  have hc1_in : BytesIn m bSrc ((src0 + w : Nat) : Int) c1 := by
    have hw := bytesIn_window hSrc_m w 16 (by omega)
    have hoff : (src0 : Int) + (w : Int) = ((src0 + w : Nat) : Int) := by omega
    rwa [hoff] at hw
  have hW1 : Mem.rangePerm m bDst ((dst0 + w : Nat) : Int)
      (((dst0 + w : Nat) : Int) + c1.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hc1_len]; omega)
  have hw_d1 : Mem.weakValidPointer m bDst ((dst0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s1 : Mem.weakValidPointer m bSrc ((src0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc_m (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0 + w, bSrc, src0 + w, c1⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc1_len]; step_val, hc1_in, hW1, hw_d1, hw_s1, ?_,
      by rw [hc1_len]; omega, by rw [hc1_len]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hc1_len]; omega))
    · exact Or.inr (Or.inr (by rw [hc1_len]; omega))
  step_after ⟨rfl, -, hcopied1, hmod1⟩
  rw [hc1_len] at hmod1
  have hprev1 : BytesIn m' bDst dst0 (bytes.take w) :=
    hmod1.bytesIn hwf hDone fun i h1 h2 ⟨_, hlo, _⟩ => by
      simp only [List.length_take] at h2; omega
  step_link hmod1
  have hDone1 : BytesIn m bDst dst0 (bytes.take (w + 16)) := by
    have happ := bytesIn_append hprev1 (by
      simp only [List.length_take]
      have : (dst0 : Int) + ((min w bytes.length : Nat) : Int) = ((dst0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied1)
    have htake : bytes.take w ++ c1 = bytes.take (w + 16) := by
      apply List.ext_getElem
      · simp [c1, List.length_take, List.length_drop]; omega
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [c1, List.getElem_take, List.getElem_drop, List.length_take]
          congr 1; omega
    rwa [htake] at happ
  -- Second 16-byte `memcpy(d + 16, s + 16, 16)`
  have hSrc_m2 : BytesIn m bSrc src0 bytes := by mem_fact
  have hW_m2 : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  let c2 := (bytes.drop (w + 16)).take 16
  have hc2_len : c2.length = 16 := by simp [c2, List.length_take, List.length_drop]; omega
  have hc2_in : BytesIn m bSrc ((src0 + (w + 16) : Nat) : Int) c2 := by
    have hw := bytesIn_window hSrc_m2 (w + 16) 16 (by omega)
    have hoff : (src0 : Int) + ((w + 16 : Nat) : Int) = ((src0 + (w + 16) : Nat) : Int) := by omega
    rwa [hoff] at hw
  have hW2 : Mem.rangePerm m bDst ((dst0 + (w + 16) : Nat) : Int)
      (((dst0 + (w + 16) : Nat) : Int) + c2.length) .Cur .Writable = true :=
    rangePerm_sub hW_m2 (by omega) (by rw [hc2_len]; omega)
  have hw_d2 : Mem.weakValidPointer m bDst ((dst0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_s2 : Mem.weakValidPointer m bSrc ((src0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc_m2 (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0 + (w + 16), bSrc, src0 + (w + 16), c2⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc2_len]; step_val, hc2_in, hW2, hw_d2, hw_s2, ?_,
      by rw [hc2_len]; omega, by rw [hc2_len]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hc2_len]; omega))
    · exact Or.inr (Or.inr (by rw [hc2_len]; omega))
  step_after ⟨rfl, -, hcopied2, hmod2⟩
  rw [hc2_len] at hmod2
  have hprev2 : BytesIn m' bDst dst0 (bytes.take (w + 16)) :=
    hmod2.bytesIn hwf hDone1 fun i h1 h2 ⟨_, hlo, _⟩ => by
      simp only [List.length_take] at h2; omega
  step_link hmod2
  have hDone2 : BytesIn m bDst dst0 (bytes.take (w + 32)) := by
    have happ := bytesIn_append hprev2 (by
      simp only [List.length_take]
      have : (dst0 : Int) + ((min (w + 16) bytes.length : Nat) : Int) =
          ((dst0 + (w + 16) : Nat) : Int) := by omega
      rw [this]
      exact hcopied2)
    have htake : bytes.take (w + 16) ++ c2 = bytes.take (w + 32) := by
      apply List.ext_getElem
      · simp [c2, List.length_take, List.length_drop]; omega
      · intro i hi _
        by_cases hlt : i < w + 16
        · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [c2, List.getElem_take, List.getElem_drop, List.length_take]
          congr 1; omega
    rwa [htake] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m3 : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  have hw_d3 : Mem.weakValidPointer m bDst ((dst0 + (w + 32) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m3 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m bDst dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := bDst)
    (x := ((dst0 + (w + 32) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d3 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy32 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + (w + 32) : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + (w + 32) : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 32 ∣ (w + 32) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw32' : (w + 32) + 32 ≤ bytes.length := by
      rw [hlen]; exact wildCopyLen_step hK32 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 32, hdvd', hw32', hDone2, hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 32 ∣ (w + 32) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 32 = bytes.length := by
      rw [hlen] at hw32 ⊢
      exact wildCopyLen_stop hK32 hdvd' (by omega) hw32 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull, List.take_length] at hDone2
    exact hDone2

theorem LZ4_wildCopy32_disjoint_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy32
      ((wildCopyDisjointSpec 32).full ge fdC_LZ4_wildCopy32) :=
  (LZ4_wildCopy32_disjoint_body S hS hC).ok

theorem LZ4_wildCopy32_overlap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy32 (wildCopyOverlapSpec 32 16) := by
  rintro m₀ args ⟨b, op0, match0, dstEnd, pref⟩
    ⟨rfl, hstep, hplen, hPref0, hW0, hwEnd0, hopBound, hendBound⟩ hflat n
  dsimp only at hstep hplen hPref0 hW0 hwEnd0 hopBound hendBound
  have hK32 : 0 < (32 : Nat) := by omega
  let totalLen := wildCopyLen 32 op0 dstEnd
  have hlen_ge : 32 ≤ totalLen := wildCopyLen_ge hK32
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_wildCopy32
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      32 ∣ w ∧ w + 32 ≤ totalLen ∧
      BytesIn m b match0 (periodicList pref ((op0 - match0) + w)) ∧
      Loc ge fn_LZ4_wildCopy32 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    have hP : BytesIn m b match0 (periodicList pref ((op0 - match0) + 0)) := by
      have hm : BytesIn m b match0 pref := by mem_fact
      have heq : periodicList pref ((op0 - match0) + 0) = pref := by
        rw [Nat.add_zero, ← hplen]; exact periodicList_self pref
      rwa [heq]
    exact ⟨rfl, 0, ⟨0, rfl⟩, by omega, hP, by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw32, hBytes, hL, hK, hwf, hnext⟩ j hj
  -- First 16-byte `memcpy(d, s, 16)`
  have hW_m : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  obtain ⟨hc1_len, hc1_in, happ1⟩ := overlap_chunk_step hplen (by omega : 16 ≤ op0 - match0) hBytes
  let c1 := ((periodicList pref ((op0 - match0) + w)).drop w).take 16
  have hW1 : Mem.rangePerm m b ((op0 + w : Nat) : Int)
      (((op0 + w : Nat) : Int) + c1.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hc1_len]; omega)
  have hw_d1 : Mem.weakValidPointer m b ((op0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s1 : Mem.weakValidPointer m b ((match0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
      (by rw [periodicList_length]; omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op0 + w, b, match0 + w, c1⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc1_len]; step_val, hc1_in, hW1, hw_d1, hw_s1,
      Or.inr (Or.inl (by rw [hc1_len]; omega)),
      by rw [hc1_len]; omega, by rw [hc1_len]; omega⟩
  step_after ⟨rfl, -, hcopied1, hmod1⟩
  rw [hc1_len] at hmod1
  have hprev1 : BytesIn m' b match0 (periodicList pref ((op0 - match0) + w)) :=
    hmod1.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
      rw [periodicList_length] at h2; omega
  step_link hmod1
  have hBytes1 : BytesIn m b match0 (periodicList pref ((op0 - match0) + (w + 16))) := by
    have happ := bytesIn_append hprev1 (by
      rw [periodicList_length]
      have : (match0 : Int) + (((op0 - match0) + w : Nat) : Int) = ((op0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied1)
    rwa [happ1] at happ
  -- Second 16-byte `memcpy(d + 16, s + 16, 16)`
  have hW_m2 : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  obtain ⟨hc2_len, hc2_in, happ2⟩ := overlap_chunk_step hplen (by omega : 16 ≤ op0 - match0) hBytes1
  let c2 := ((periodicList pref ((op0 - match0) + (w + 16))).drop (w + 16)).take 16
  have hW2 : Mem.rangePerm m b ((op0 + (w + 16) : Nat) : Int)
      (((op0 + (w + 16) : Nat) : Int) + c2.length) .Cur .Writable = true :=
    rangePerm_sub hW_m2 (by omega) (by rw [hc2_len]; omega)
  have hw_d2 : Mem.weakValidPointer m b ((op0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_s2 : Mem.weakValidPointer m b ((match0 + (w + 16) : Nat) : Int) = true :=
    weakValid_of_bytesIn hBytes1 (by omega) (by rw [periodicList_length]; omega)
      (by rw [periodicList_length]; omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op0 + (w + 16), b, match0 + (w + 16), c2⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc2_len]; step_val, hc2_in, hW2, hw_d2, hw_s2,
      Or.inr (Or.inl (by rw [hc2_len]; omega)),
      by rw [hc2_len]; omega, by rw [hc2_len]; omega⟩
  step_after ⟨rfl, -, hcopied2, hmod2⟩
  rw [hc2_len] at hmod2
  have hprev2 : BytesIn m' b match0 (periodicList pref ((op0 - match0) + (w + 16))) :=
    hmod2.bytesIn hwf hBytes1 fun i h1 h2 ⟨_, hlo, _⟩ => by
      rw [periodicList_length] at h2; omega
  step_link hmod2
  have hBytes2 : BytesIn m b match0 (periodicList pref ((op0 - match0) + (w + 32))) := by
    have happ := bytesIn_append hprev2 (by
      rw [periodicList_length]
      have : (match0 : Int) + (((op0 - match0) + (w + 16) : Nat) : Int) =
          ((op0 + (w + 16) : Nat) : Int) := by omega
      rw [this]
      exact hcopied2)
    have hsum : (op0 - match0) + ((w + 16) + 16) = (op0 - match0) + (w + 32) := by omega
    rw [happ2, hsum] at happ
    exact happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m3 : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  have hw_d3 : Mem.weakValidPointer m b ((op0 + (w + 32) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m3 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := b)
    (x := ((op0 + (w + 32) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d3 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy32 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + (w + 32) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + (w + 32) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 32 ∣ (w + 32) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw32' : (w + 32) + 32 ≤ totalLen := wildCopyLen_step hK32 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 32, hdvd', hw32', hBytes2, hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 32 ∣ (w + 32) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 32 = totalLen := wildCopyLen_stop hK32 hdvd' (by omega) hw32 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull] at hBytes2
    exact bytesIn_copyMatchOut_of_periodic hplen hppos hBytes2

theorem LZ4_wildCopy32_overlap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy32
      ((wildCopyOverlapSpec 32 16).full ge fdC_LZ4_wildCopy32) :=
  (LZ4_wildCopy32_overlap_body S hS hC).ok

/-! ## `LZ4_wildCopy64` (K = 64, step = 64) -/

theorem LZ4_wildCopy64_disjoint_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy64 (wildCopyDisjointSpec 64) := by
  rintro m₀ args ⟨bDst, dst0, bSrc, src0, dstEnd, bytes⟩
    ⟨rfl, hlen, hSrc0, hW0, hwEnd0, hDisj, hdBound, hsBound, hendBound⟩ hflat n
  dsimp only at hlen hSrc0 hW0 hwEnd0 hDisj hdBound hsBound hendBound
  have hK64 : 0 < (64 : Nat) := by omega
  have hlen_ge : 64 ≤ bytes.length := hlen ▸ wildCopyLen_ge hK64
  step_entry LZ4_wildCopy64
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      64 ∣ w ∧ w + 64 ≤ bytes.length ∧
      BytesIn m bDst dst0 (bytes.take w) ∧
      Loc ge fn_LZ4_wildCopy64 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + w : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + w : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    refine ⟨rfl, 0, ⟨0, rfl⟩, by omega, by simpa using bytesIn_nil m bDst dst0,
      by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw64, hDone, hL, hK, hwf, hnext⟩ j hj
  have hSrc_m : BytesIn m bSrc src0 bytes := by mem_fact
  have hW_m : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  let chunk := (bytes.drop w).take 64
  have hclen : chunk.length = 64 := by simp [chunk, List.length_take, List.length_drop]; omega
  have hcin : BytesIn m bSrc ((src0 + w : Nat) : Int) chunk := by
    have hw := bytesIn_window hSrc_m w 64 (by omega)
    have hoff : (src0 : Int) + (w : Int) = ((src0 + w : Nat) : Int) := by omega
    rwa [hoff] at hw
  have hW_step : Mem.rangePerm m bDst ((dst0 + w : Nat) : Int)
      (((dst0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m bDst ((dst0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m bSrc ((src0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hSrc_m (by omega) (by omega) (by omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0 + w, bSrc, src0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s, ?_,
      by rw [hclen]; omega, by rw [hclen]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hclen]; omega))
    · exact Or.inr (Or.inr (by rw [hclen]; omega))
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' bDst dst0 (bytes.take w) :=
    hmod.bytesIn hwf hDone fun i h1 h2 ⟨_, hlo, _⟩ => by
      simp only [List.length_take] at h2; omega
  step_link hmod
  have hDone' : BytesIn m bDst dst0 (bytes.take (w + 64)) := by
    have happ := bytesIn_append hprev (by
      simp only [List.length_take]
      have : (dst0 : Int) + ((min w bytes.length : Nat) : Int) = ((dst0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    have htake : bytes.take w ++ chunk = bytes.take (w + 64) := by
      apply List.ext_getElem
      · simp [chunk, List.length_take, List.length_drop]; omega
      · intro i hi _
        by_cases hlt : i < w
        · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
          simp [List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
          simp only [chunk, List.getElem_take, List.getElem_drop, List.length_take]
          congr 1; omega
    rwa [htake] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m bDst dst0 (dst0 + bytes.length) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m bDst ((dst0 + (w + 64) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m bDst dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := bDst)
    (x := ((dst0 + (w + 64) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy64 e m₀ (rng bDst dst0 (dst0 + bytes.length)) m
        [some (.Vptr bDst (Ptrofs.repr dst0)),
         some (.Vptr bSrc (Ptrofs.repr src0)),
         some (.Vptr bDst (Ptrofs.repr dstEnd)),
         some (.Vptr bDst (Ptrofs.repr ((dst0 + (w + 64) : Nat) : Int))),
         some (.Vptr bSrc (Ptrofs.repr ((src0 + (w + 64) : Nat) : Int))),
         some (.Vptr bDst (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 64 ∣ (w + 64) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw64' : (w + 64) + 64 ≤ bytes.length := by
      rw [hlen]; exact wildCopyLen_step hK64 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 64, hdvd', hw64', hDone', hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 64 ∣ (w + 64) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 64 = bytes.length := by
      rw [hlen] at hw64 ⊢
      exact wildCopyLen_stop hK64 hdvd' (by omega) hw64 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull, List.take_length] at hDone'
    exact hDone'

theorem LZ4_wildCopy64_disjoint_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy64
      ((wildCopyDisjointSpec 64).full ge fdC_LZ4_wildCopy64) :=
  (LZ4_wildCopy64_disjoint_body S hS hC).ok

theorem LZ4_wildCopy64_overlap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_wildCopy64 (wildCopyOverlapSpec 64 64) := by
  rintro m₀ args ⟨b, op0, match0, dstEnd, pref⟩
    ⟨rfl, hstep, hplen, hPref0, hW0, hwEnd0, hopBound, hendBound⟩ hflat n
  dsimp only at hstep hplen hPref0 hW0 hwEnd0 hopBound hendBound
  have hK64 : 0 < (64 : Nat) := by omega
  let totalLen := wildCopyLen 64 op0 dstEnd
  have hlen_ge : 64 ≤ totalLen := wildCopyLen_ge hK64
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_wildCopy64
  csp_steps; step_set; csp_steps; step_set; csp_steps; step_set; csp_steps
  let I : Trace → Mem → Prop := fun t m =>
    t = E0 ∧
    ∃ (w : Nat),
      64 ∣ w ∧ w + 64 ≤ totalLen ∧
      BytesIn m b match0 (periodicList pref ((op0 - match0) + w)) ∧
      Loc ge fn_LZ4_wildCopy64 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + w : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 5 < m.nextblock
  have hI0 : I E0 m := by
    have hP : BytesIn m b match0 (periodicList pref ((op0 - match0) + 0)) := by
      have hm : BytesIn m b match0 pref := by mem_fact
      have heq : periodicList pref ((op0 - match0) + 0) = pref := by
        rw [Nat.add_zero, ← hplen]; exact periodicList_self pref
      rwa [heq]
    exact ⟨rfl, 0, ⟨0, rfl⟩, by omega, hP, by loc_weaken, by pk_weaken, hwf, hnext⟩
  refine wp_dowhile_inv I hI0 ?_
  rintro N hN ih _ m ⟨rfl, w, hdvd, hw64, hBytes, hL, hK, hwf, hnext⟩ j hj
  have hW_m : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  obtain ⟨hclen, hcin, happ_eq⟩ := overlap_chunk_step hplen (by omega : 64 ≤ op0 - match0) hBytes
  let chunk := ((periodicList pref ((op0 - match0) + w)).drop w).take 64
  have hW_step : Mem.rangePerm m b ((op0 + w : Nat) : Int)
      (((op0 + w : Nat) : Int) + chunk.length) .Cur .Writable = true :=
    rangePerm_sub hW_m (by omega) (by rw [hclen]; omega)
  have hw_d : Mem.weakValidPointer m b ((op0 + w : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m b ((match0 + w : Nat) : Int) = true :=
    weakValid_of_bytesIn hBytes (by omega) (by rw [periodicList_length]; omega)
      (by rw [periodicList_length]; omega)
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op0 + w, b, match0 + w, chunk⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hclen]; step_val, hcin, hW_step, hw_d, hw_s,
      Or.inr (Or.inl (by rw [hclen]; omega)),
      by rw [hclen]; omega, by rw [hclen]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hclen] at hmod
  have hprev : BytesIn m' b match0 (periodicList pref ((op0 - match0) + w)) :=
    hmod.bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by
      rw [periodicList_length] at h2; omega
  step_link hmod
  have hBytes' : BytesIn m b match0 (periodicList pref ((op0 - match0) + (w + 64))) := by
    have happ := bytesIn_append hprev (by
      rw [periodicList_length]
      have : (match0 : Int) + (((op0 - match0) + w : Nat) : Int) = ((op0 + w : Nat) : Int) := by omega
      rw [this]
      exact hcopied)
    rwa [happ_eq] at happ
  csp_steps; step_assignop; csp_steps; step_assignop; csp_steps
  have hW_m2 : Mem.rangePerm m b op0 (op0 + totalLen) .Cur .Writable = true := by mem_fact
  have hw_d2 : Mem.weakValidPointer m b ((op0 + (w + 64) : Nat) : Int) = true :=
    weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
  have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
  have hLt := semLt_T3 ge.genvCenv (m := m) (b := b)
    (x := ((op0 + (w + 64) : Nat) : Int)) (y := (dstEnd : Int))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_d2 hw_end
  have hL_norm :
      Loc ge fn_LZ4_wildCopy64 e m₀ (rng b op0 (op0 + totalLen)) m
        [some (.Vptr b (Ptrofs.repr op0)),
         some (.Vptr b (Ptrofs.repr match0)),
         some (.Vptr b (Ptrofs.repr dstEnd)),
         some (.Vptr b (Ptrofs.repr ((op0 + (w + 64) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr ((match0 + (w + 64) : Nat) : Int))),
         some (.Vptr b (Ptrofs.repr dstEnd))] := by
    loc_weaken
  replace hL := hL_norm
  step_if hcont
  · have hdvd' : 64 ∣ (w + 64) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hw64' : (w + 64) + 64 ≤ totalLen := wildCopyLen_step hK64 hdvd' (by omega)
    exact ih _ _ ⟨rfl, w + 64, hdvd', hw64', hBytes', hL, by pk_weaken, hwf, hnext⟩ j hj
  · have hdvd' : 64 ∣ (w + 64) := by rcases hdvd with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
    have hfull : w + 64 = totalLen := wildCopyLen_stop hK64 hdvd' (by omega) hw64 (by omega)
    csp_steps
    step_ret_void
    refine ⟨rfl, rfl, ?_, by step_frame⟩
    rw [hfull] at hBytes'
    exact bytesIn_copyMatchOut_of_periodic hplen hppos hBytes'

theorem LZ4_wildCopy64_overlap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_wildCopy64
      ((wildCopyOverlapSpec 64 64).full ge fdC_LZ4_wildCopy64) :=
  (LZ4_wildCopy64_overlap_body S hS hC).ok

/-! ## `LZ4_copy18` (disjoint and overlap-with-offset ≥ 8 modes) -/

/-- Disjoint arguments for `LZ4_copy18(dst, src)`. -/
structure Copy18DisjointArgs where
  bDst : Block
  dst : Nat
  bSrc : Block
  src : Nat
  bytes : List UInt8

/-- Disjoint specification for `LZ4_copy18(dst, src)` (`lib/lz4.c`):
    copies 18 bytes from `[src, src + 18)` to `[dst, dst + 18)` when non-overlapping. -/
def copy18DisjointSpec : WP.Spec where
  X := Copy18DisjointArgs
  Pre := fun m args x =>
    args = [.Vptr x.bDst (Ptrofs.repr x.dst), .Vptr x.bSrc (Ptrofs.repr x.src)] ∧
    x.bytes.length = 18 ∧
    BytesIn m x.bSrc x.src x.bytes ∧
    Mem.rangePerm m x.bDst x.dst (x.dst + 18) .Cur .Writable = true ∧
    (x.bDst ≠ x.bSrc ∨ x.dst + 18 ≤ x.src ∨ x.src + 18 ≤ x.dst) ∧
    x.dst + 18 < 2 ^ 64 ∧
    x.src + 18 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vundef ∧
    BytesIn m' x.bDst x.dst x.bytes ∧
    Modif (rng x.bDst x.dst (x.dst + 18)) m m'

/-- Overlap arguments for `LZ4_copy18(op, match)` with `op - match ≥ 8`. -/
structure Copy18OverlapArgs where
  b : Block
  op : Nat
  match_ : Nat
  pref : List UInt8

/-- Overlap specification for `LZ4_copy18(op, match)` (`lib/lz4.c`):
    when `op - match ≥ 8`, the three `LZ4_memcpy` calls (8, 8, 2 bytes) never overlap
    internally and produce `copyMatchOut pref 18` at `[op, op + 18)`. -/
def copy18OverlapSpec : WP.Spec where
  X := Copy18OverlapArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.op), .Vptr x.b (Ptrofs.repr x.match_)] ∧
    8 ≤ x.op - x.match_ ∧
    x.pref.length = x.op - x.match_ ∧
    BytesIn m x.b x.match_ x.pref ∧
    Mem.rangePerm m x.b x.op (x.op + 18) .Cur .Writable = true ∧
    x.op + 18 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧
    v = .Vundef ∧
    BytesIn m' x.b x.op (copyMatchOut x.pref 18) ∧
    Modif (rng x.b x.op (x.op + 18)) m m'

theorem LZ4_copy18_disjoint_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_copy18 copy18DisjointSpec := by
  rintro m₀ args ⟨bDst, dst, bSrc, src, bytes⟩
    ⟨rfl, hlen, hSrc0, hW0, hDisj, hdstBound, hsrcBound⟩ hflat n
  dsimp only at hlen hSrc0 hW0 hDisj hdstBound hsrcBound
  step_entry LZ4_copy18
  have hSrc_m : BytesIn m bSrc src bytes := by mem_fact
  have hW_m : Mem.rangePerm m bDst dst (dst + 18) .Cur .Writable = true := by mem_fact
  -- 1. `LZ4_memcpy(dst, src, 8)`
  let c0 := bytes.take 8
  have hc0_len : c0.length = 8 := by simp [c0, List.length_take]; omega
  have hc0_in : BytesIn m bSrc src c0 := by
    have h := bytesIn_window hSrc_m 0 8 (by omega)
    simpa [c0] using h
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst, bSrc, src, c0⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc0_len]; step_val, hc0_in,
      rangePerm_sub hW_m (by omega) (by rw [hc0_len]; omega),
      weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hSrc_m (by omega) (by omega) (by omega),
      ?_, by rw [hc0_len]; omega, by rw [hc0_len]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (by rw [hc0_len]; omega))
    · exact Or.inr (Or.inl (by rw [hc0_len]; omega))
  step_after ⟨rfl, -, hcop0, hmod0⟩
  rw [hc0_len] at hmod0
  have hSrc_m1 : BytesIn m' bSrc src bytes :=
    hmod0.bytesIn hwf hSrc_m fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
      rcases hDisj with h | h | h
      · exact h hb.symm
      · omega
      · omega
  step_link hmod0
  -- 2. `LZ4_memcpy(dst + 8, src + 8, 8)`
  let c1 := (bytes.drop 8).take 8
  have hc1_len : c1.length = 8 := by simp [c1, List.length_take, List.length_drop]; omega
  have hc1_in : BytesIn m bSrc ((src + 8 : Nat) : Int) c1 := by
    have h := bytesIn_window hSrc_m1 8 8 (by omega)
    have hoff : (src : Int) + ((8 : Nat) : Int) = ((src + 8 : Nat) : Int) := by omega
    rw [hoff] at h; simpa [c1] using h
  have hW_m1 : Mem.rangePerm m bDst dst (dst + 18) .Cur .Writable = true := by mem_fact
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst + 8, bSrc, src + 8, c1⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc1_len]; step_val, hc1_in,
      rangePerm_sub hW_m1 (by omega) (by rw [hc1_len]; omega),
      weakValid_of_rangePerm_le hW_m1 (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hSrc_m1 (by omega) (by omega) (by omega),
      ?_, by rw [hc1_len]; omega, by rw [hc1_len]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (by rw [hc1_len]; omega))
    · exact Or.inr (Or.inl (by rw [hc1_len]; omega))
  step_after ⟨rfl, -, hcop1, hmod1⟩
  rw [hc1_len] at hmod1
  have hSrc_m2 : BytesIn m' bSrc src bytes :=
    hmod1.bytesIn hwf hSrc_m1 fun i h1 h2 ⟨hb, hlo, hhi⟩ => by
      rcases hDisj with h | h | h
      · exact h hb.symm
      · omega
      · omega
  have hcop0_m2 : BytesIn m' bDst dst c0 :=
    hmod1.bytesIn hwf hcop0 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [hc0_len] at h2; omega
  step_link hmod1
  -- 3. `LZ4_memcpy(dst + 16, src + 16, 2)`
  let c2 := (bytes.drop 16).take 2
  have hc2_len : c2.length = 2 := by simp [c2, List.length_take, List.length_drop]; omega
  have hc2_in : BytesIn m bSrc ((src + 16 : Nat) : Int) c2 := by
    have h := bytesIn_window hSrc_m2 16 2 (by omega)
    have hoff : (src : Int) + ((16 : Nat) : Int) = ((src + 16 : Nat) : Int) := by omega
    rw [hoff] at h; simpa [c2] using h
  have hW_m2 : Mem.rangePerm m bDst dst (dst + 18) .Cur .Writable = true := by mem_fact
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst + 16, bSrc, src + 16, c2⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc2_len]; step_val, hc2_in,
      rangePerm_sub hW_m2 (by omega) (by rw [hc2_len]; omega),
      weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hSrc_m2 (by omega) (by omega) (by omega),
      ?_, by rw [hc2_len]; omega, by rw [hc2_len]; omega⟩
    rcases hDisj with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (by rw [hc2_len]; omega))
    · exact Or.inr (Or.inl (by rw [hc2_len]; omega))
  step_after ⟨rfl, -, hcop2, hmod2⟩
  rw [hc2_len] at hmod2
  have hcop0_m3 : BytesIn m' bDst dst c0 :=
    hmod2.bytesIn hwf hcop0_m2 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [hc0_len] at h2; omega
  have hcop1_m3 : BytesIn m' bDst ((dst + 8 : Nat) : Int) c1 :=
    hmod2.bytesIn hwf hcop1 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [hc1_len] at h2; omega
  step_link hmod2
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by step_frame⟩
  have h01 : BytesIn m bDst dst (c0 ++ c1) := by
    have h := bytesIn_append hcop0_m3 (by
      have hoff : (dst : Int) + (c0.length : Int) = ((dst + 8 : Nat) : Int) := by
        rw [hc0_len]; omega
      rw [hoff]; exact hcop1_m3)
    exact h
  have h012 : BytesIn m bDst dst ((c0 ++ c1) ++ c2) := by
    have h := bytesIn_append h01 (by
      have hoff : (dst : Int) + ((c0 ++ c1).length : Int) = ((dst + 16 : Nat) : Int) := by
        simp [hc0_len, hc1_len]
      rw [hoff]; exact hcop2)
    exact h
  have heq : (c0 ++ c1) ++ c2 = bytes := by
    apply List.ext_getElem
    · simp [hc0_len, hc1_len, hc2_len, hlen]
    · intro i hi _
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by simp [hc0_len, hc1_len]; omega),
          List.getElem_append_left (by rw [hc0_len]; omega)]
        simp [c0]
      · by_cases h16 : i < 16
        · rw [List.getElem_append_left (by simp [hc0_len, hc1_len]; omega),
            List.getElem_append_right (by rw [hc0_len]; omega)]
          simp [c1, hc0_len]
          congr 1; omega
        · rw [List.getElem_append_right (by simp [hc0_len, hc1_len]; omega)]
          simp [c2, hc0_len, hc1_len]
          congr 1; omega
  rwa [heq] at h012

theorem LZ4_copy18_disjoint_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_copy18
      (copy18DisjointSpec.full ge fdC_LZ4_copy18) :=
  (LZ4_copy18_disjoint_body S hS hC).ok

theorem LZ4_copy18_overlap_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_copy18 copy18OverlapSpec := by
  rintro m₀ args ⟨b, op, match_, pref⟩
    ⟨rfl, hstep, hplen, hPref0, hW0, hopBound⟩ hflat n
  dsimp only at hstep hplen hPref0 hW0 hopBound
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_copy18
  have hBytes0 : BytesIn m b match_ (periodicList pref ((op - match_) + 0)) := by
    have hm : BytesIn m b match_ pref := by mem_fact
    have heq : periodicList pref ((op - match_) + 0) = pref := by
      rw [Nat.add_zero, ← hplen]; exact periodicList_self pref
    rwa [heq]
  have hW_m : Mem.rangePerm m b op (op + 18) .Cur .Writable = true := by mem_fact
  -- 1. `LZ4_memcpy(op, match_, 8)`
  obtain ⟨hc0_len, hc0_in, happ0⟩ := overlap_chunk_step hplen (by omega : 8 ≤ op - match_) hBytes0
  let c0 := ((periodicList pref ((op - match_) + 0)).drop 0).take 8
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op, b, match_, c0⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc0_len]; step_val, by simpa [c0] using hc0_in,
      rangePerm_sub hW_m (by omega) (by rw [hc0_len]; omega),
      weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hBytes0 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega),
      Or.inr (Or.inl (by rw [hc0_len]; omega)),
      by rw [hc0_len]; omega, by rw [hc0_len]; omega⟩
  step_after ⟨rfl, -, hcop0, hmod0⟩
  rw [hc0_len] at hmod0
  have hprev0 : BytesIn m' b match_ (periodicList pref ((op - match_) + 0)) :=
    hmod0.bytesIn hwf hBytes0 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [periodicList_length] at h2; omega
  step_link hmod0
  have hBytes1 : BytesIn m b match_ (periodicList pref ((op - match_) + 8)) := by
    have happ := bytesIn_append hprev0 (by
      rw [periodicList_length]
      have : (match_ : Int) + (((op - match_) + 0 : Nat) : Int) = (op : Int) := by omega
      rw [this]; exact hcop0)
    rwa [happ0] at happ
  -- 2. `LZ4_memcpy(op + 8, match_ + 8, 8)`
  obtain ⟨hc1_len, hc1_in, happ1⟩ := overlap_chunk_step hplen (by omega : 8 ≤ op - match_) hBytes1
  let c1 := ((periodicList pref ((op - match_) + 8)).drop 8).take 8
  have hW_m1 : Mem.rangePerm m b op (op + 18) .Cur .Writable = true := by mem_fact
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op + 8, b, match_ + 8, c1⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc1_len]; step_val, by simpa [c1] using hc1_in,
      rangePerm_sub hW_m1 (by omega) (by rw [hc1_len]; omega),
      weakValid_of_rangePerm_le hW_m1 (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hBytes1 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega),
      Or.inr (Or.inl (by rw [hc1_len]; omega)),
      by rw [hc1_len]; omega, by rw [hc1_len]; omega⟩
  step_after ⟨rfl, -, hcop1, hmod1⟩
  rw [hc1_len] at hmod1
  have hprev1 : BytesIn m' b match_ (periodicList pref ((op - match_) + 8)) :=
    hmod1.bytesIn hwf hBytes1 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [periodicList_length] at h2; omega
  step_link hmod1
  have hBytes2 : BytesIn m b match_ (periodicList pref ((op - match_) + 16)) := by
    have happ := bytesIn_append hprev1 (by
      rw [periodicList_length]
      have : (match_ : Int) + (((op - match_) + 8 : Nat) : Int) = ((op + 8 : Nat) : Int) := by omega
      rw [this]; exact hcop1)
    rwa [happ1] at happ
  -- 3. `LZ4_memcpy(op + 16, match_ + 16, 2)`
  obtain ⟨hc2_len, hc2_in, happ2⟩ := overlap_chunk_step hplen (by omega : 2 ≤ op - match_) hBytes2
  let c2 := ((periodicList pref ((op - match_) + 16)).drop 16).take 2
  have hW_m2 : Mem.rangePerm m b op (op + 18) .Cur .Writable = true := by mem_fact
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, op + 16, b, match_ + 16, c2⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hc2_len]; step_val, by simpa [c2] using hc2_in,
      rangePerm_sub hW_m2 (by omega) (by rw [hc2_len]; omega),
      weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega),
      weakValid_of_bytesIn hBytes2 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega),
      Or.inr (Or.inl (by rw [hc2_len]; omega)),
      by rw [hc2_len]; omega, by rw [hc2_len]; omega⟩
  step_after ⟨rfl, -, hcop2, hmod2⟩
  rw [hc2_len] at hmod2
  have hprev2 : BytesIn m' b match_ (periodicList pref ((op - match_) + 16)) :=
    hmod2.bytesIn hwf hBytes2 fun i h1 h2 ⟨_, hlo, _⟩ => by rw [periodicList_length] at h2; omega
  step_link hmod2
  have hBytes3 : BytesIn m b match_ (periodicList pref ((op - match_) + 18)) := by
    have happ := bytesIn_append hprev2 (by
      rw [periodicList_length]
      have : (match_ : Int) + (((op - match_) + 16 : Nat) : Int) = ((op + 16 : Nat) : Int) := by omega
      rw [this]; exact hcop2)
    rwa [happ2] at happ
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by step_frame⟩
  exact bytesIn_copyMatchOut_of_periodic hplen hppos hBytes3

theorem LZ4_copy18_overlap_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_copy18
      (copy18OverlapSpec.full ge fdC_LZ4_copy18) :=
  (LZ4_copy18_overlap_body S hS hC).ok

end Lz4Proof
