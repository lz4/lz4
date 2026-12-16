/-
# Structural and quantitative properties of `decodeBlock`

Proves:
- `decodeBlock_bounded_iff`: bounded decoding at `some cap` agrees with
  unbounded decoding `none` iff the decoded size fits within `cap`.
- `decodeBlock_expansion_bound`: every accepted block satisfies
  `out.size ≤ 255 * input.size`.
- `decodeBlock_dict_window`: bytes of `dict` more than 65535 bytes before
  its end never affect `decodeBlock`.
- `decodeBlock_empty_input` and `decodeBlock_empty_block`: boundary cases.
-/

import Lz4.Block
import Lz4.Proofs.Monotonicity

namespace Lz4.Proofs

/-! ## Exact Output Sizes of Copy Primitives -/

theorem copyLiterals_go_size (input : ByteArray) (ip ll : Nat) (hIn : ip + ll ≤ input.size)
    (i : Nat) (acc : Array UInt8) :
    (copyLiterals.go input ip ll hIn i acc).size = acc.size + (ll - i) := by
  unfold copyLiterals.go
  split
  · rw [copyLiterals_go_size input ip ll hIn (i + 1) (acc.push _)]
    simp [Array.size_push]
    omega
  · omega
termination_by ll - i

theorem copyLiterals_size (input : ByteArray) (ip ll : Nat) (out : Array UInt8)
    (hIn : ip + ll ≤ input.size) :
    (copyLiterals input ip ll out hIn).size = out.size + ll := by
  unfold copyLiterals
  rw [copyLiterals_go_size]
  omega

theorem copyZeros_go_size (n i : Nat) (acc : Array UInt8) :
    (copyZeros.go n i acc).size = acc.size + (n - i) := by
  unfold copyZeros.go
  split
  · rw [copyZeros_go_size n (i + 1) (acc.push 0)]
    simp [Array.size_push]
    omega
  · omega
termination_by n - i

theorem copyZeros_size (n : Nat) (out : Array UInt8) :
    (copyZeros n out).size = out.size + n := by
  unfold copyZeros
  rw [copyZeros_go_size]
  omega

theorem copyMatchBytesGo_size (dict : ByteArray) (offset ml : Nat) (hOffPos : 0 < offset)
    (i : Nat) (acc : Array UInt8) (hB : offset ≤ dict.size + acc.size) :
    (copyMatchBytesGo dict offset ml hOffPos i acc hB).size = acc.size + (ml - i) := by
  unfold copyMatchBytesGo
  split
  · rw [copyMatchBytesGo_size dict offset ml hOffPos (i + 1) (acc.push _) _]
    simp [Array.size_push]
    omega
  · omega
termination_by ml - i

theorem copyMatchBytes_size (dict : ByteArray) (offset ml : Nat) (out : Array UInt8)
    (hOffPos : 0 < offset) (hOffBound : offset ≤ dict.size + out.size) :
    (copyMatchBytes dict offset ml out hOffPos hOffBound).size = out.size + ml := by
  unfold copyMatchBytes
  rw [copyMatchBytesGo_size]
  omega

theorem execMatch_size {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {offset ml : Nat} {out out' : Array UInt8}
    (h : execMatch cfg dict maxOut offset ml out = .ok out') :
    out'.size = out.size + ml := by
  unfold execMatch at h
  split at h
  · split at h
    · split at h
      · cases h; exact copyZeros_size ml out
      · cases h
    · split at h
      · cases h; exact copyMatchBytes_size dict offset ml out _ _
      · cases h
  · cases h

/-! ## Bounded vs. Unbounded Equivalence -/

theorem decodeSequences_size_le_res {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict maxOut input ip out hadMatch lastMatchStart = .ok res) :
    out.size ≤ res.size := by
  unfold decodeSequences at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        split at h
        · split at h
          · split at h
            · cases h
            · cases h
              rw [copyLiterals_size]
              omega
          · split at h
            · split at h
              · cases h
              · rename_i ml ip5 hML
                split at h
                · cases h
                · rename_i out2 hEx
                  have _ := decodeFieldLen_ip_le hLL
                  have _ := decodeFieldLen_ip_le hML
                  have h1 := copyLiterals_size input ip2 ll out hLitIn
                  have h2 := execMatch_size hEx
                  have ih := decodeSequences_size_le_res h
                  omega
            · cases h
        · cases h
      · cases h
  · cases h
termination_by input.size - ip

theorem decodeSequences_size_le_cap {cfg : DecoderConfig} {dict : ByteArray}
    {cap : Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict (some cap) input ip out hadMatch lastMatchStart = .ok res) :
    res.size ≤ cap := by
  unfold decodeSequences at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        split at h
        · rename_i hLitOut
          split at h
          · split at h
            · cases h
            · cases h
              rw [copyLiterals_size]
              simp [withinLimit] at hLitOut
              exact hLitOut
          · split at h
            · split at h
              · cases h
              · rename_i ml ip5 hML
                split at h
                · cases h
                · have _ := decodeFieldLen_ip_le hLL
                  have _ := decodeFieldLen_ip_le hML
                  exact decodeSequences_size_le_cap h
            · cases h
        · cases h
      · cases h
  · cases h
termination_by input.size - ip

theorem decodeSequences_of_unbounded {cfg : DecoderConfig} {dict : ByteArray}
    {cap : Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict none input ip out hadMatch lastMatchStart = .ok res)
    (hcap : res.size ≤ cap) :
    decodeSequences cfg dict (some cap) input ip out hadMatch lastMatchStart = .ok res := by
  unfold decodeSequences at h ⊢
  split at h
  · rename_i hTok
    rw [dite_eq_left hTok]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        rw [dite_eq_left hLitIn]
        simp only [withinLimit, ite_true] at h
        split at h
        · rename_i hEnd
          split at h
          · cases h
          · rename_i hChk
            cases h
            have hSz := copyLiterals_size input ip2 ll out hLitIn
            have hLim : withinLimit (out.size + ll) (some cap) = true := by
              simp [withinLimit]; omega
            rw [ite_eq_left hLim, ite_eq_left hEnd]
        · rename_i hNotEnd
          split at h
          · rename_i hOffIn
            split at h
            · cases h
            · rename_i ml ip5 hML
              split at h
              · cases h
              · rename_i out2 hEx
                have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                have hSz1 := copyLiterals_size input ip2 ll out hLitIn
                have hSz2 := execMatch_size hEx
                have hLeRes := decodeSequences_size_le_res h
                have hLim1 : withinLimit (out.size + ll) (some cap) = true := by
                  simp [withinLimit]; omega
                have hLim2 : withinLimit ((copyLiterals input ip2 ll out hLitIn).size + ml) (some cap) = true := by
                  simp [withinLimit]; omega
                rw [ite_eq_left hLim1, ite_eq_right hNotEnd, dite_eq_left hOffIn]
                have hExCap : execMatch cfg dict (some cap) (readLE16 input (ip2 + ll) hOffIn) ml
                    (copyLiterals input ip2 ll out hLitIn) = .ok out2 := by
                  unfold execMatch at hEx ⊢
                  simp only [withinLimit, ite_true] at hEx
                  rw [ite_eq_left hLim2]
                  exact hEx
                rw [hExCap]
                exact decodeSequences_of_unbounded h hcap
          · cases h
      · cases h
  · cases h
termination_by input.size - ip

theorem decodeBlock_bounded_iff (cfg : DecoderConfig) (dict : ByteArray)
    (cap : Nat) (input : ByteArray) (out : Array UInt8) :
    decodeBlock cfg dict (some cap) input = .ok out ↔
    (decodeBlock cfg dict none input = .ok out ∧ out.size ≤ cap) := by
  constructor
  · intro h
    refine ⟨decodeBlock_mono (configLe_refl cfg) (maxOutLe_none (some cap)) h, ?_⟩
    unfold decodeBlock at h
    split at h
    · cases h
    · exact decodeSequences_size_le_cap h
  · rintro ⟨h, hcap⟩
    unfold decodeBlock at h ⊢
    split at h
    · cases h
    · rename_i hne
      rw [ite_eq_right hne]
      exact decodeSequences_of_unbounded h hcap

/-! ## Maximum Expansion Bound (`out.size ≤ 255 * input.size`) -/

theorem readVarLen_bound {input : ByteArray} {ip acc total ip' : Nat}
    (h : readVarLen input ip acc = .ok (total, ip')) :
    total ≤ acc + 255 * (ip' - ip) ∧ ip < ip' ∧ ip' ≤ input.size := by
  unfold readVarLen at h
  split at h
  · rename_i hlt
    dsimp only at h
    have hb : (input[ip]'hlt).toNat ≤ 255 := by
      have := (input[ip]'hlt).toNat_lt
      omega
    split at h
    · have ih := readVarLen_bound h
      omega
    · cases h
      omega
  · cases h
termination_by input.size - ip

theorem decodeFieldLen_bound {input : ByteArray} {ip nibble base total ip' : Nat}
    (hip : ip ≤ input.size)
    (h : decodeFieldLen input ip nibble base = .ok (total, ip')) :
    total ≤ nibble + base + 255 * (ip' - ip) ∧ ip ≤ ip' ∧ ip' ≤ input.size := by
  unfold decodeFieldLen at h
  split at h
  · have hb := readVarLen_bound h; omega
  · cases h; omega

theorem decodeSequences_expansion_bound {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict maxOut input ip out hadMatch lastMatchStart = .ok res) :
    res.size ≤ out.size + 255 * (input.size - ip) := by
  unfold decodeSequences at h
  split at h
  · rename_i hTok
    dsimp only at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        split at h
        · split at h
          · split at h
            · cases h
            · cases h
              have hsz := copyLiterals_size input ip2 ll out hLitIn
              have hll := decodeFieldLen_bound (by omega) hLL
              omega
          · split at h
            · rename_i hOffIn
              split at h
              · cases h
              · rename_i ml ip5 hML
                split at h
                · cases h
                · rename_i out2 hEx
                  have hll := decodeFieldLen_bound (by omega) hLL
                  have hml := decodeFieldLen_bound hOffIn hML
                  have hSz1 := copyLiterals_size input ip2 ll out hLitIn
                  have hSz2 := execMatch_size hEx
                  have ih := decodeSequences_expansion_bound h
                  have hNib : ((input[ip]'hTok).toNat &&& mlMask) ≤ 15 := by
                    simp only [mlMask]
                    exact Nat.and_le_right
                  have hMin : minMatch = 4 := rfl
                  omega
            · cases h
        · cases h
      · cases h
  · cases h
termination_by input.size - ip

theorem decodeBlock_expansion_bound {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {input : ByteArray} {out : Array UInt8}
    (h : decodeBlock cfg dict maxOut input = .ok out) :
    out.size ≤ 255 * input.size := by
  unfold decodeBlock at h
  split at h
  · cases h
  · have hbound := decodeSequences_expansion_bound h
    simp at hbound
    exact hbound

/-! ## Dictionary 65535-Byte Window Invariance -/

theorem readLE16_le_maxOffset (input : ByteArray) (ip : Nat) (h : ip + 2 ≤ input.size) :
    readLE16 input ip h ≤ maxOffset := by
  unfold readLE16 maxOffset
  dsimp only
  have hlo := (input[ip]'(by omega)).toNat_lt
  have hhi := (input[ip + 1]'(by omega)).toNat_lt
  omega

theorem trimDict_size (dict : ByteArray) :
    (trimDict dict).size = min dict.size maxOffset := by
  unfold trimDict
  split
  · omega
  · simp [ByteArray.size_extract]; omega

theorem trimDict_getElem (dict : ByteArray) (i : Nat) (hi : i < (trimDict dict).size) :
    (trimDict dict)[i]'hi = dict[dict.size - (trimDict dict).size + i]'(by
      have := trimDict_size dict; omega) := by
  unfold trimDict at hi ⊢
  split
  · rename_i hle
    have hidx : dict.size - dict.size + i = i := by omega
    simp only [hidx]
  · rename_i hgt
    have hsize : (dict.extract (dict.size - maxOffset) dict.size).size = maxOffset := by
      simp [ByteArray.size_extract]; omega
    rw [ByteArray.getElem_extract]
    have hidx : dict.size - (dict.extract (dict.size - maxOffset) dict.size).size + i =
        dict.size - maxOffset + i := by omega
    simp only [hidx]

theorem copyMatchBytesGo_trimDict (dict : ByteArray) (offset ml : Nat)
    (hOffPos : 0 < offset) (hOffMax : offset ≤ maxOffset)
    (i : Nat) (acc : Array UInt8)
    (hB1 : offset ≤ dict.size + acc.size)
    (hB2 : offset ≤ (trimDict dict).size + acc.size) :
    copyMatchBytesGo dict offset ml hOffPos i acc hB1 =
    copyMatchBytesGo (trimDict dict) offset ml hOffPos i acc hB2 := by
  unfold copyMatchBytesGo
  split
  · rename_i hlt
    have hTrimSz := trimDict_size dict
    have hbEq :
        (if hDict : dict.size + acc.size - offset < dict.size then
          dict[dict.size + acc.size - offset]'hDict
        else acc[dict.size + acc.size - offset - dict.size]'(by omega))
      = (if hDict2 : (trimDict dict).size + acc.size - offset < (trimDict dict).size then
          (trimDict dict)[(trimDict dict).size + acc.size - offset]'hDict2
        else acc[(trimDict dict).size + acc.size - offset - (trimDict dict).size]'(by omega)) := by
      by_cases hInDict : acc.size < offset
      · have h1 : dict.size + acc.size - offset < dict.size := by omega
        have h2 : (trimDict dict).size + acc.size - offset < (trimDict dict).size := by omega
        rw [dite_eq_left h1, dite_eq_left h2, trimDict_getElem]
        congr 1
        omega
      · have h1 : ¬(dict.size + acc.size - offset < dict.size) := by omega
        have h2 : ¬((trimDict dict).size + acc.size - offset < (trimDict dict).size) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        congr 1
        omega
    dsimp only
    simp only [hbEq]
    exact copyMatchBytesGo_trimDict dict offset ml hOffPos hOffMax (i + 1) _ _ _
  · rfl
termination_by ml - i

theorem execMatch_trimDict (cfg : DecoderConfig) (dict : ByteArray)
    (maxOut : Option Nat) (offset ml : Nat) (hOffMax : offset ≤ maxOffset)
    (out : Array UInt8) :
    execMatch cfg dict maxOut offset ml out =
    execMatch cfg (trimDict dict) maxOut offset ml out := by
  unfold execMatch
  split
  · split
    · rfl
    · have hTrimSz := trimDict_size dict
      by_cases hB : offset ≤ dict.size + out.size
      · have hB2 : offset ≤ (trimDict dict).size + out.size := by omega
        rw [dite_eq_left hB, dite_eq_left hB2]
        congr 1
        exact copyMatchBytesGo_trimDict dict offset ml (by omega) hOffMax 0 out hB hB2
      · have hB2 : ¬(offset ≤ (trimDict dict).size + out.size) := by omega
        rw [dite_eq_right hB, dite_eq_right hB2]
  · rfl

theorem decodeSequences_trimDict (cfg : DecoderConfig) (dict : ByteArray)
    (maxOut : Option Nat) (input : ByteArray) (ip : Nat) (out : Array UInt8)
    (hadMatch : Bool) (lastMatchStart : Nat) :
    decodeSequences cfg dict maxOut input ip out hadMatch lastMatchStart =
    decodeSequences cfg (trimDict dict) maxOut input ip out hadMatch lastMatchStart := by
  unfold decodeSequences
  split
  · rename_i hTok
    dsimp only
    split
    · rfl
    · rename_i ll ip2 hLL
      split
      · rename_i hLitIn
        split
        · split
          · rfl
          · split
            · rename_i hOffIn
              split
              · rfl
              · rename_i ml ip5 hML
                have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                have hOffMax := readLE16_le_maxOffset input (ip2 + ll) hOffIn
                rw [execMatch_trimDict cfg dict maxOut _ ml hOffMax]
                split
                · rfl
                · exact decodeSequences_trimDict cfg dict maxOut input ip5 _ true _
            · rfl
        · rfl
      · rfl
  · rfl
termination_by input.size - ip

theorem decodeBlock_dict_window (cfg : DecoderConfig) (dict : ByteArray)
    (maxOut : Option Nat) (input : ByteArray) :
    decodeBlock cfg dict maxOut input =
    decodeBlock cfg (trimDict dict) maxOut input := by
  unfold decodeBlock
  split
  · rfl
  · exact decodeSequences_trimDict cfg dict maxOut input 0 #[] false 0

/-! ## Boundary Cases -/

theorem decodeBlock_empty_input (cfg : DecoderConfig) (dict : ByteArray)
    (maxOut : Option Nat) (input : ByteArray) (h : input.size = 0) :
    decodeBlock cfg dict maxOut input = .error .emptyInput := by
  unfold decodeBlock
  simp [h]

theorem decodeBlock_empty_block (cfg : DecoderConfig) (dict : ByteArray) (maxOut : Option Nat) :
    decodeBlock cfg dict maxOut (ByteArray.mk #[0]) = .ok #[] := by
  unfold decodeBlock
  have hne : ¬(((ByteArray.mk #[0]).size == 0) = true) := by decide
  rw [ite_eq_right hne]
  unfold decodeSequences
  have hTok : (0 : Nat) < (ByteArray.mk #[0]).size := by decide
  rw [dite_eq_left hTok]
  dsimp only
  have h0 : ((ByteArray.mk #[0])[0]'hTok).toNat = 0 := rfl
  split
  · rename_i e he
    have : decodeFieldLen (ByteArray.mk #[0]) (0 + 1)
        (((ByteArray.mk #[0])[0]'hTok).toNat >>> mlBits) 0 = .ok (0, 1) := by
      simp [decodeFieldLen, mlBits, h0]
    rw [this] at he; cases he
  · rename_i ll ip2 hLL
    have hLL0 : decodeFieldLen (ByteArray.mk #[0]) (0 + 1)
        (((ByteArray.mk #[0])[0]'hTok).toNat >>> mlBits) 0 = .ok (0, 1) := by
      simp [decodeFieldLen, mlBits, h0]
    rw [hLL0] at hLL; cases hLL
    have hLitIn : 1 + 0 ≤ (ByteArray.mk #[0]).size := by decide
    have hLitOut : withinLimit ((#[] : Array UInt8).size + 0) maxOut = true := by
      cases maxOut <;> simp [withinLimit]
    rw [dite_eq_left hLitIn, ite_eq_left hLitOut]
    have hEnd : (1 + 0 == (ByteArray.mk #[0]).size) = true := by decide
    rw [ite_eq_left hEnd]
    have hCopy : copyLiterals (ByteArray.mk #[0]) 1 0 #[] hLitIn = #[] := by
      unfold copyLiterals copyLiterals.go
      rfl
    simp [hCopy, checkEndOfBlock]

end Lz4.Proofs
