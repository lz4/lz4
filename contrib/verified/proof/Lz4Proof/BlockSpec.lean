import Lz4Proof.CopyMatchExact
import Lz4Proof.ReadVarLen

/-!
# Pure LZ4 Block Format Specification (with 64 KB prefix)

Defines the sequence-level semantics of LZ4 block decompression with a 64 KB prefix:
- `applyMatch hist offset ml`: appends `ml` match bytes at distance `offset` (or zeros if `offset = 0`,
  matching `LZ4_copyMatchExact` / `doc/lz4_Block_format.md`).
- `Lz4LitStep src ip ll ip' lits`: decodes a token's literal length and extracts `lits`.
- `Lz4SeqStep prefix src ip out ip' out'`: one full LZ4 sequence (literals + match).
- `Lz4LastLit src ip out out'`: final literal-only sequence consuming the rest of `src`.
- `Lz4Decodes prefix src ip out finalOut`: multi-step decoding relation from `(ip, out)` to end of block.
- `Lz4DecodesBlock prefix src out`: top-level block relation from `(0, [])` to `out`.

Both the fast decode loop and the safe decode loop in `LZ4_decompress_generic` preserve the
exact same step invariant `Lz4Steps prefix src 0 [] ip out`, so soundness of any non-negative
return value follows directly by transitivity of `Lz4Steps`.
-/

namespace Lz4Proof

/-! ## Helpers on `readVarLenSpec` and `List.take` -/

/-- If `readVarLenSpec (bs.take k) = some (len, n)`, then `readVarLenSpec bs = some (len, n)`:
    reading stops at the first byte `< 255`, which lies strictly within the first `k` bytes. -/
theorem readVarLenSpec_of_take {bs : List UInt8} {k len n : Nat}
    (h : readVarLenSpec (bs.take k) = some (len, n)) :
    readVarLenSpec bs = some (len, n) := by
  induction bs generalizing k len n with
  | nil => simp [readVarLenSpec] at h
  | cons b rest ih =>
    cases k with
    | zero => simp [readVarLenSpec] at h
    | succ k' =>
      simp only [List.take_succ_cons] at h
      unfold readVarLenSpec at h ⊢
      split at h
      · rename_i hb
        simp only [hb, ite_true]
        cases hr : readVarLenSpec (rest.take k') with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          cases h
          rw [ih hr]
      · rename_i hb
        simp only [hb, ite_false]
        exact h

/-- If `readVarLenSpec bs = some (len, n)` and `n ≤ k`, then `readVarLenSpec (bs.take k) = some (len, n)`. -/
theorem readVarLenSpec_take_of_le {bs : List UInt8} {k len n : Nat}
    (h : readVarLenSpec bs = some (len, n)) (hle : n ≤ k) :
    readVarLenSpec (bs.take k) = some (len, n) := by
  induction bs generalizing k len n with
  | nil => simp [readVarLenSpec] at h
  | cons b rest ih =>
    cases k with
    | zero =>
      have h1 := (readVarLenSpec_bounds h).1
      omega
    | succ k' =>
      simp only [List.take_succ_cons]
      unfold readVarLenSpec at h ⊢
      split at h
      · rename_i hb
        simp only [hb, ite_true]
        cases hr : readVarLenSpec rest with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          cases h
          rw [ih hr (by omega)]
      · rename_i hb
        simp only [hb, ite_false]
        exact h

/-! ## Little-endian 16-bit offset and match byte generation -/

/-- Little-endian 16-bit unsigned integer from two bytes. -/
def readLE16Nat (b0 b1 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat

/-- Match bytes produced from history `hist` at backward distance `offset` and length `ml`:
    - `offset = 0`: `ml` zero bytes (per `LZ4_copyMatchExact` / `doc/lz4_Block_format.md`),
    - `0 < offset ≤ hist.length`: periodic copy `copyMatchOut (hist.drop (hist.length - offset)) ml`. -/
def applyMatch (hist : List UInt8) (offset ml : Nat) : List UInt8 :=
  if offset = 0 then
    List.replicate ml 0
  else
    copyMatchOut (hist.drop (hist.length - offset)) ml

theorem applyMatch_length {hist : List UInt8} {offset ml : Nat}
    (hle : offset ≤ hist.length) :
    (applyMatch hist offset ml).length = ml := by
  unfold applyMatch
  split
  · simp
  · rename_i hne
    have hpos : 0 < (hist.drop (hist.length - offset)).length := by
      simp only [List.length_drop]; omega
    unfold copyMatchOut
    rw [copyMatchAcc_eq_periodic _ hpos ml]
    simp [periodicList_length]

theorem applyMatch_take {hist : List UInt8} {offset ml k : Nat}
    (hle : offset ≤ hist.length) (hk : ml ≤ k) :
    (applyMatch hist offset k).take ml = applyMatch hist offset ml := by
  unfold applyMatch
  split
  · simp [List.take_replicate, Nat.min_eq_left hk]
  · rename_i hne
    have hpos : 0 < (hist.drop (hist.length - offset)).length := by
      simp only [List.length_drop]; omega
    unfold copyMatchOut
    rw [copyMatchAcc_eq_periodic _ hpos k, copyMatchAcc_eq_periodic _ hpos ml]
    apply List.ext_getElem
    · simp [periodicList_length]; omega
    · intro i hi _
      simp only [List.getElem_take, List.getElem_drop, periodicList, List.getElem_map,
        List.getElem_range]

/-! ## Sequence-level LZ4 block decoding relation -/

/-- Decode a literal length from token nibble `ll0 = token >>> 4` starting at `ipAfterToken`. -/
def DecodeLen (src : List UInt8) (nibble : Nat) (ipAfterToken : Nat)
    (len : Nat) (ipAfterLen : Nat) : Prop :=
  if nibble < 15 then
    len = nibble ∧ ipAfterLen = ipAfterToken
  else
    ∃ addl consumed,
      readVarLenSpec (src.drop ipAfterToken) = some (addl, consumed) ∧
      len = 15 + addl ∧
      ipAfterLen = ipAfterToken + consumed

/-- One full LZ4 sequence: token, literal length, literals, 16-bit offset, match length, match bytes. -/
def Lz4SeqStep (prefix_ src : List UInt8) (ip : Nat) (out : List UInt8)
    (ip' : Nat) (out' : List UInt8) : Prop :=
  ∃ (token : UInt8) (ll ipAfterLL : Nat) (b0 b1 : UInt8) (ml ipAfterML : Nat),
    ip < src.length ∧
    src[ip]? = some token ∧
    DecodeLen src (token.toNat / 16) (ip + 1) ll ipAfterLL ∧
    ipAfterLL + ll + 2 < src.length ∧
    src[ipAfterLL + ll]? = some b0 ∧
    src[ipAfterLL + ll + 1]? = some b1 ∧
    DecodeLen src (token.toNat % 16) (ipAfterLL + ll + 2) (ml - 4) ipAfterML ∧
    4 ≤ ml ∧
    ipAfterML ≤ src.length ∧
    let lits := (src.drop ipAfterLL).take ll
    let offset := readLE16Nat b0 b1
    offset ≤ (prefix_ ++ out ++ lits).length ∧
    ip' = ipAfterML ∧
    out' = out ++ lits ++ applyMatch (prefix_ ++ out ++ lits) offset ml

/-- Final literal-only sequence at the end of an LZ4 block (consumes `src` to `src.length`). -/
def Lz4LastLit (src : List UInt8) (ip : Nat) (out : List UInt8) (out' : List UInt8) : Prop :=
  ∃ (token : UInt8) (ll ipAfterLL : Nat),
    ip < src.length ∧
    src[ip]? = some token ∧
    DecodeLen src (token.toNat / 16) (ip + 1) ll ipAfterLL ∧
    ipAfterLL + ll = src.length ∧
    out' = out ++ (src.drop ipAfterLL).take ll

/-- Zero or more LZ4 full sequences from `(ip, out)` to `(ip', out')`. -/
inductive Lz4Steps (prefix_ src : List UInt8) : Nat → List UInt8 → Nat → List UInt8 → Prop where
  | refl (ip : Nat) (out : List UInt8) : Lz4Steps prefix_ src ip out ip out
  | step {ip₁ out₁ ip₂ out₂ ip₃ out₃} :
      Lz4Steps prefix_ src ip₁ out₁ ip₂ out₂ →
      Lz4SeqStep prefix_ src ip₂ out₂ ip₃ out₃ →
      Lz4Steps prefix_ src ip₁ out₁ ip₃ out₃

/-- Complete LZ4 block decoding from `(0, [])` to `out`:
    either the 1-byte empty-output block (`src = [token]` with `ll = 0`, `out = []`),
    or zero or more full sequences followed by a final literal-only sequence ending at `src.length`. -/
def Lz4DecodesBlock (prefix_ src out : List UInt8) : Prop :=
  ∃ ip mid,
    Lz4Steps prefix_ src 0 [] ip mid ∧
    Lz4LastLit src ip mid out

/-- The empty-block case (`src.length = 1` and `token / 16 = 0`) is already covered by
    `Lz4DecodesBlock` with zero full sequences and `ll = 0`. -/
theorem lz4DecodesBlock_empty {prefix_ src : List UInt8} {tok : UInt8}
    (hlen : src.length = 1) (htok : src[0]? = some tok) (hll : tok.toNat / 16 = 0) :
    Lz4DecodesBlock prefix_ src [] := by
  refine ⟨0, [], .refl 0 [], tok, 0, 1, by omega, htok, ?_, by omega, by simp⟩
  simp [DecodeLen, hll]

/-- Partial LZ4 block decoding with effective output limit `maxOut = min(targetOutputSize, dstCapacity)`:
    - `maxOut = 0` and `out = []`, or
    - zero or more full sequences followed by:
      1. literals (clamped to remaining input and remaining output) stopping when output reaches
         `maxOut` or at most 2 input bytes remain, or
      2. a full valid sequence whose output is truncated to its prefix of length `maxOut`. -/
def Lz4DecodesPartialBlock (prefix_ src : List UInt8) (maxOut : Nat) (out : List UInt8) : Prop :=
  (maxOut = 0 ∧ out = []) ∨
  (∃ ip mid,
    Lz4Steps prefix_ src 0 [] ip mid ∧
    ((∃ (tok : UInt8) (ll ipAfterLL : Nat),
        ip < src.length ∧
        src[ip]? = some tok ∧
        DecodeLen src (tok.toNat / 16) (ip + 1) ll ipAfterLL ∧
        ipAfterLL ≤ src.length ∧
        let ll' := min (min ll (src.length - ipAfterLL)) (maxOut - mid.length)
        out = mid ++ (src.drop ipAfterLL).take ll' ∧
        (mid.length + ll' = maxOut ∨ src.length - (ipAfterLL + ll') ≤ 2)) ∨
     (∃ ip' fullOut,
        Lz4SeqStep prefix_ src ip mid ip' fullOut ∧
        maxOut ≤ fullOut.length ∧
        out = fullOut.take maxOut)))

/-- Every full block decoding fitting within `maxOut` is also a valid partial block decoding. -/
theorem lz4DecodesBlock_implies_partial {prefix_ src out : List UInt8} {maxOut : Nat}
    (h : Lz4DecodesBlock prefix_ src out) (hle : out.length ≤ maxOut) :
    Lz4DecodesPartialBlock prefix_ src maxOut out := by
  obtain ⟨ip, mid, hsteps, tok, ll, ipAfterLL, hip, htok, hdec, hend, hout⟩ := h
  refine Or.inr ⟨ip, mid, hsteps, Or.inl ⟨tok, ll, ipAfterLL, hip, htok, hdec, by omega, ?_, ?_⟩⟩
  · have hlen_out : out.length = mid.length + ll := by
      rw [hout, List.length_append, List.length_take, List.length_drop]; omega
    have hmin : min (min ll (src.length - ipAfterLL)) (maxOut - mid.length) = ll := by omega
    rw [hmin]; exact hout
  · have hlen_out : out.length = mid.length + ll := by
      rw [hout, List.length_append, List.length_take, List.length_drop]; omega
    have hmin : min (min ll (src.length - ipAfterLL)) (maxOut - mid.length) = ll := by omega
    rw [hmin]; right; omega

/-! ## Handoff from arbitrary prefix to 64 KB prefix (`noDict` → `withPrefix64k`) -/

/-- Dropping an arbitrary prefix of `hist` beyond `offset` bytes from the end does not change `applyMatch`. -/
theorem applyMatch_drop_prefix {hist : List UInt8} {k offset ml : Nat}
    (hk : k + offset ≤ hist.length) :
    applyMatch (hist.drop k) offset ml = applyMatch hist offset ml := by
  unfold applyMatch
  split
  · rfl
  · rw [List.length_drop, List.drop_drop]
    have heq : k + (hist.length - k - offset) = hist.length - offset := by omega
    rw [heq]

/-- `DecodeLen` on `src.drop base` shifts directly to `src` at offset `base + i`. -/
theorem decodeLen_of_drop {src : List UInt8} {base nib i len i' : Nat}
    (h : DecodeLen (src.drop base) nib i len i') :
    DecodeLen src nib (base + i) len (base + i') := by
  unfold DecodeLen at h ⊢
  by_cases hlt : nib < 15
  · simp only [hlt, ite_true] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · simp only [hlt, ite_false] at h ⊢
    rcases h with ⟨addl, consumed, hrvl, hlen, hi'⟩
    rw [List.drop_drop] at hrvl
    exact ⟨addl, consumed, hrvl, hlen, by omega⟩

/-- One `Lz4SeqStep` over the trailing 65535-byte window of `prefix_ ++ mid` and `src.drop base`
    lifts directly to a `Lz4SeqStep` over `prefix_` and `src`. -/
theorem lz4SeqStep_handoff64k {prefix_ src mid out out' : List UInt8} {base i i' : Nat}
    (h64 : 65535 ≤ (prefix_ ++ mid).length)
    (hstep : Lz4SeqStep ((prefix_ ++ mid).drop ((prefix_ ++ mid).length - 65535))
      (src.drop base) i out i' out') :
    Lz4SeqStep prefix_ src (base + i) (mid ++ out) (base + i') (mid ++ out') := by
  rcases hstep with ⟨tok, ll, ipAfterLL, b0, b1, ml, ipAfterML,
    hi, htok, hdecLL, hbo, hb0, hb1, hdecML, hml4, hipML, hoff, rfl, hout'⟩
  have hdrop_len : (src.drop base).length = src.length - base := List.length_drop
  have hbase_le : base ≤ src.length := by omega
  have htok' : src[base + i]? = some tok := by simpa [List.getElem?_drop] using htok
  have hb0' : src[base + ipAfterLL + ll]? = some b0 := by
    simpa [List.getElem?_drop, Nat.add_assoc] using hb0
  have hb1' : src[base + ipAfterLL + ll + 1]? = some b1 := by
    simpa [List.getElem?_drop, Nat.add_assoc] using hb1
  have hdecLL' : DecodeLen src (tok.toNat / 16) (base + i + 1) ll (base + ipAfterLL) := by
    simpa [Nat.add_assoc] using decodeLen_of_drop hdecLL
  have hdecML' : DecodeLen src (tok.toNat % 16) (base + ipAfterLL + ll + 2) (ml - 4) (base + i') := by
    simpa [Nat.add_assoc] using decodeLen_of_drop hdecML
  have hlits_eq : ((src.drop base).drop ipAfterLL).take ll = (src.drop (base + ipAfterLL)).take ll := by
    rw [List.drop_drop]
  let k := (prefix_ ++ mid).length - 65535
  have hhist_eq : (prefix_ ++ mid).drop k ++ out ++ (src.drop (base + ipAfterLL)).take ll =
      (prefix_ ++ (mid ++ out) ++ (src.drop (base + ipAfterLL)).take ll).drop k := by
    have hk_le : k ≤ (prefix_ ++ mid).length := Nat.sub_le _ _
    have h1 : (prefix_ ++ (mid ++ out) ++ (src.drop (base + ipAfterLL)).take ll) =
        (prefix_ ++ mid) ++ (out ++ (src.drop (base + ipAfterLL)).take ll) := by
      simp only [List.append_assoc]
    rw [h1, List.drop_append_of_le_length hk_le, List.append_assoc]
  have hoff_lt : readLE16Nat b0 b1 ≤ 65535 := by
    unfold readLE16Nat
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    omega
  have hk_off : k + readLE16Nat b0 b1 ≤
      (prefix_ ++ (mid ++ out) ++ (src.drop (base + ipAfterLL)).take ll).length := by
    dsimp only [k]
    simp only [List.length_append] at h64 ⊢
    omega
  have ham : applyMatch ((prefix_ ++ mid).drop k ++ out ++ ((src.drop base).drop ipAfterLL).take ll)
      (readLE16Nat b0 b1) ml =
      applyMatch (prefix_ ++ (mid ++ out) ++ (src.drop (base + ipAfterLL)).take ll)
        (readLE16Nat b0 b1) ml := by
    rw [hlits_eq, hhist_eq]
    exact applyMatch_drop_prefix hk_off
  refine ⟨tok, ll, base + ipAfterLL, b0, b1, ml, base + i',
    by omega, htok', hdecLL', by omega, hb0', hb1', hdecML', hml4, by omega, ?_, rfl, ?_⟩
  · simp only [List.length_append] at h64 ⊢; omega
  · rw [hout', ham, hlits_eq]
    simp only [List.append_assoc]

/-- Lift a sequence of `Lz4Steps` after a 64 KB handoff at `(base, mid)`. -/
theorem lz4Steps_handoff64k {prefix_ src mid remOut : List UInt8} {base remIp : Nat}
    (hpref : Lz4Steps prefix_ src 0 [] base mid)
    (h64 : 65535 ≤ (prefix_ ++ mid).length)
    (hrem : Lz4Steps ((prefix_ ++ mid).drop ((prefix_ ++ mid).length - 65535))
      (src.drop base) 0 [] remIp remOut) :
    Lz4Steps prefix_ src 0 [] (base + remIp) (mid ++ remOut) := by
  induction hrem with
  | refl => simpa using hpref
  | @step ip₂ out₂ ip₃ out₃ _ hstep ih =>
    exact .step ih (lz4SeqStep_handoff64k h64 hstep)

/-- Lift a complete `Lz4DecodesBlock` after a 64 KB handoff at `(base, mid)`. -/
theorem lz4DecodesBlock_handoff64k {prefix_ src mid remOut : List UInt8} {base : Nat}
    (hpref : Lz4Steps prefix_ src 0 [] base mid)
    (h64 : 65535 ≤ (prefix_ ++ mid).length)
    (hrem : Lz4DecodesBlock ((prefix_ ++ mid).drop ((prefix_ ++ mid).length - 65535))
      (src.drop base) remOut) :
    Lz4DecodesBlock prefix_ src (mid ++ remOut) := by
  rcases hrem with ⟨remIp, remMid, hsteps, tok, ll, ipAfterLL, hi, htok, hdecLL, hend, hout⟩
  have hdrop_len : (src.drop base).length = src.length - base := List.length_drop
  have hbase_le : base ≤ src.length := by omega
  refine ⟨base + remIp, mid ++ remMid, lz4Steps_handoff64k hpref h64 hsteps,
    tok, ll, base + ipAfterLL, by omega,
    by simpa [List.getElem?_drop] using htok,
    by simpa [Nat.add_assoc] using decodeLen_of_drop hdecLL,
    by omega, ?_⟩
  rw [hout, List.drop_drop, List.append_assoc]

/-- Lift a partial `Lz4DecodesPartialBlock` after a 64 KB handoff at `(base, mid)` with remaining
    capacity `maxOut - mid.length` (where `mid.length < maxOut`). -/
theorem lz4DecodesPartialBlock_handoff64k {prefix_ src mid remOut : List UInt8}
    {base maxOut : Nat}
    (hpref : Lz4Steps prefix_ src 0 [] base mid)
    (h64 : 65535 ≤ (prefix_ ++ mid).length)
    (hcap : mid.length < maxOut)
    (hrem : Lz4DecodesPartialBlock ((prefix_ ++ mid).drop ((prefix_ ++ mid).length - 65535))
      (src.drop base) (maxOut - mid.length) remOut) :
    Lz4DecodesPartialBlock prefix_ src maxOut (mid ++ remOut) := by
  rcases hrem with ⟨hzero, _⟩ | ⟨remIp, remMid, hsteps, hlast⟩
  · omega
  · refine Or.inr ⟨base + remIp, mid ++ remMid, lz4Steps_handoff64k hpref h64 hsteps, ?_⟩
    rcases hlast with ⟨tok, ll, ipAfterLL, hi, htok, hdecLL, hipLe, hout, hstop⟩ |
      ⟨ip', fullOut, hstep, hge, hout⟩
    · left
      have hdrop_len : (src.drop base).length = src.length - base := List.length_drop
      have hbase_le : base ≤ src.length := by omega
      refine ⟨tok, ll, base + ipAfterLL, by omega,
        by simpa [List.getElem?_drop] using htok,
        by simpa [Nat.add_assoc] using decodeLen_of_drop hdecLL,
        by omega, ?_, ?_⟩
      · have hmin : min (min ll (src.length - (base + ipAfterLL))) (maxOut - (mid ++ remMid).length) =
            min (min ll ((src.drop base).length - ipAfterLL)) (maxOut - mid.length - remMid.length) := by
          simp only [List.length_append, hdrop_len]; omega
        rw [hmin, hout, List.drop_drop, List.append_assoc]
      · have hmin : min (min ll (src.length - (base + ipAfterLL))) (maxOut - (mid ++ remMid).length) =
            min (min ll ((src.drop base).length - ipAfterLL)) (maxOut - mid.length - remMid.length) := by
          simp only [List.length_append, hdrop_len]; omega
        rw [hmin]
        simp only [List.length_append, hdrop_len] at hstop ⊢
        omega
    · right
      refine ⟨base + ip', mid ++ fullOut, lz4SeqStep_handoff64k h64 hstep, ?_, ?_⟩
      · simp only [List.length_append]; omega
      · rw [hout, List.take_append]
        have hlen : maxOut - mid.length = maxOut - mid.length := rfl
        have hmid_take : mid.take maxOut = mid := List.take_of_length_le (by omega)
        rw [hmid_take]

end Lz4Proof
