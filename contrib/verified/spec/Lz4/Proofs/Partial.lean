/-
# Machine-checked proofs for `decodeBlockPartial`

Proves:
- Output size bound (`out.size ≤ target`)
- Prefix preservation for `copyLiterals`, `copyZeros`, `copyMatchBytes`,
  and `decodeSequences`
- Exact agreement between full `decodeSequences` and permissive
  `decodeSequencesPartial` on any full-accepted block
- Monotonicity of `decodeBlockPartial` in `DecoderConfigLe`
- Output uniqueness across any two accepting partial configurations
- 65535-byte dictionary window invariance (`trimDict`)
-/

import Lz4.Block
import Lz4.Proofs.Monotonicity
import Lz4.Proofs.Properties

namespace Lz4.Proofs

/-! ## Basic Array Prefix Lemmas -/

private theorem array_extract_eq_self {a : Array UInt8} {n : Nat} (hn : a.size ≤ n) :
    a.extract 0 n = a := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h1 h2
    simp [Array.getElem_extract]

private theorem array_extract_push_le {a : Array UInt8} {x : UInt8} {n : Nat}
    (hn : n ≤ a.size) :
    (a.push x).extract 0 n = a.extract 0 n := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_push]; omega
  · intro i h1 h2
    have hlt : i < a.size := by simp [Array.size_extract] at h2; omega
    simp [Array.getElem_extract, Array.getElem_push, hlt]

private theorem array_extract_extract_min {a : Array UInt8} {m n : Nat} (hmn : m ≤ n) :
    (a.extract 0 n).extract 0 m = a.extract 0 m := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h1 h2
    simp [Array.getElem_extract]

/-! ## Copy Helpers Preserve Prefixes -/

private theorem copyLiterals_go_extract_prefix (input : ByteArray) (ip ll : Nat)
    (hIn : ip + ll ≤ input.size) (i : Nat) (acc : Array UInt8) :
    (copyLiterals.go input ip ll hIn i acc).extract 0 acc.size = acc := by
  unfold copyLiterals.go
  split
  · rename_i hlt
    have ih := copyLiterals_go_extract_prefix input ip ll hIn (i + 1) (acc.push (input[ip + i]'(by omega)))
    have hstep : ((copyLiterals.go input ip ll hIn (i + 1) (acc.push (input[ip + i]'(by omega)))).extract 0 (acc.push (input[ip + i]'(by omega))).size).extract 0 acc.size
        = (acc.push (input[ip + i]'(by omega))).extract 0 acc.size := by
      rw [ih]
    rw [array_extract_extract_min (by simp [Array.size_push])] at hstep
    rw [array_extract_push_le (Nat.le_refl _), array_extract_eq_self (Nat.le_refl _)] at hstep
    exact hstep
  · exact array_extract_eq_self (Nat.le_refl _)
termination_by ll - i

theorem copyLiterals_extract_prefix (input : ByteArray) (ip ll : Nat) (out : Array UInt8)
    (hIn : ip + ll ≤ input.size) :
    (copyLiterals input ip ll out hIn).extract 0 out.size = out :=
  copyLiterals_go_extract_prefix input ip ll hIn 0 out

private theorem copyLiterals_go_take (input : ByteArray) (ip ll1 ll2 : Nat)
    (h1 : ip + ll1 ≤ input.size) (h2 : ip + ll2 ≤ input.size) (hle : ll1 ≤ ll2)
    (i : Nat) (hi : i ≤ ll1) (acc : Array UInt8) :
    (copyLiterals.go input ip ll2 h2 i acc).extract 0 (acc.size + (ll1 - i)) =
    copyLiterals.go input ip ll1 h1 i acc := by
  by_cases hlt1 : i < ll1
  · have hlt2 : i < ll2 := by omega
    conv => lhs; unfold copyLiterals.go
    conv => rhs; unfold copyLiterals.go
    rw [dite_eq_left hlt2, dite_eq_left hlt1]
    have ih := copyLiterals_go_take input ip ll1 ll2 h1 h2 hle (i + 1) (by omega)
      (acc.push (input[ip + i]'(by omega)))
    have hsz : (acc.push (input[ip + i]'(by omega))).size + (ll1 - (i + 1)) = acc.size + (ll1 - i) := by
      simp [Array.size_push]; omega
    rw [hsz] at ih
    exact ih
  · conv => rhs; unfold copyLiterals.go
    rw [dite_eq_right hlt1]
    have heq : ll1 - i = 0 := by omega
    rw [heq, Nat.add_zero]
    exact copyLiterals_go_extract_prefix input ip ll2 h2 i acc
termination_by ll1 - i

theorem copyLiterals_take (input : ByteArray) (ip ll1 ll2 : Nat) (out : Array UInt8)
    (h1 : ip + ll1 ≤ input.size) (h2 : ip + ll2 ≤ input.size) (hle : ll1 ≤ ll2) :
    (copyLiterals input ip ll2 out h2).extract 0 (out.size + ll1) =
    copyLiterals input ip ll1 out h1 := by
  have h := copyLiterals_go_take input ip ll1 ll2 h1 h2 hle 0 (Nat.zero_le _) out
  simpa [copyLiterals] using h

private theorem copyZeros_go_extract_prefix (n i : Nat) (acc : Array UInt8) :
    (copyZeros.go n i acc).extract 0 acc.size = acc := by
  unfold copyZeros.go
  split
  · have ih := copyZeros_go_extract_prefix n (i + 1) (acc.push 0)
    have hstep : ((copyZeros.go n (i + 1) (acc.push 0)).extract 0 (acc.push 0).size).extract 0 acc.size
        = (acc.push 0).extract 0 acc.size := by
      rw [ih]
    rw [array_extract_extract_min (by simp [Array.size_push])] at hstep
    rw [array_extract_push_le (Nat.le_refl _), array_extract_eq_self (Nat.le_refl _)] at hstep
    exact hstep
  · exact array_extract_eq_self (Nat.le_refl _)
termination_by n - i

private theorem copyZeros_go_take (n1 n2 : Nat) (hle : n1 ≤ n2)
    (i : Nat) (hi : i ≤ n1) (acc : Array UInt8) :
    (copyZeros.go n2 i acc).extract 0 (acc.size + (n1 - i)) =
    copyZeros.go n1 i acc := by
  by_cases hlt1 : i < n1
  · have hlt2 : i < n2 := by omega
    conv => lhs; unfold copyZeros.go
    conv => rhs; unfold copyZeros.go
    rw [ite_eq_left hlt2, ite_eq_left hlt1]
    have ih := copyZeros_go_take n1 n2 hle (i + 1) (by omega) (acc.push 0)
    have hsz : (acc.push 0).size + (n1 - (i + 1)) = acc.size + (n1 - i) := by
      simp [Array.size_push]; omega
    rw [hsz] at ih
    exact ih
  · conv => rhs; unfold copyZeros.go
    rw [ite_eq_right hlt1]
    have heq : n1 - i = 0 := by omega
    rw [heq, Nat.add_zero]
    exact copyZeros_go_extract_prefix n2 i acc
termination_by n1 - i

theorem copyZeros_take (n1 n2 : Nat) (out : Array UInt8) (hle : n1 ≤ n2) :
    (copyZeros n2 out).extract 0 (out.size + n1) = copyZeros n1 out := by
  have h := copyZeros_go_take n1 n2 hle 0 (Nat.zero_le _) out
  simpa [copyZeros] using h

private theorem copyMatchBytesGo_extract_prefix (dict : ByteArray) (offset ml : Nat)
    (hOffPos : 0 < offset) (i : Nat) (acc : Array UInt8) (hB : offset ≤ dict.size + acc.size) :
    (copyMatchBytesGo dict offset ml hOffPos i acc hB).extract 0 acc.size = acc := by
  unfold copyMatchBytesGo
  split
  · dsimp only
    let b : UInt8 :=
      if hDict : dict.size + acc.size - offset < dict.size then
        dict[dict.size + acc.size - offset]'hDict
      else
        acc[dict.size + acc.size - offset - dict.size]'(by omega)
    have hB' : offset ≤ dict.size + (acc.push b).size := by simp [Array.size_push]; omega
    have ih := copyMatchBytesGo_extract_prefix dict offset ml hOffPos (i + 1) (acc.push b) hB'
    have hstep : ((copyMatchBytesGo dict offset ml hOffPos (i + 1) (acc.push b) hB').extract 0 (acc.push b).size).extract 0 acc.size
        = (acc.push b).extract 0 acc.size := by
      rw [ih]
    rw [array_extract_extract_min (by simp [Array.size_push])] at hstep
    rw [array_extract_push_le (Nat.le_refl _), array_extract_eq_self (Nat.le_refl _)] at hstep
    exact hstep
  · exact array_extract_eq_self (Nat.le_refl _)
termination_by ml - i

private theorem copyMatchBytesGo_take (dict : ByteArray) (offset ml1 ml2 : Nat)
    (hOffPos : 0 < offset) (hle : ml1 ≤ ml2) (i : Nat) (hi : i ≤ ml1)
    (acc : Array UInt8) (hB : offset ≤ dict.size + acc.size) :
    (copyMatchBytesGo dict offset ml2 hOffPos i acc hB).extract 0 (acc.size + (ml1 - i)) =
    copyMatchBytesGo dict offset ml1 hOffPos i acc hB := by
  by_cases hlt1 : i < ml1
  · have hlt2 : i < ml2 := by omega
    conv => lhs; unfold copyMatchBytesGo
    conv => rhs; unfold copyMatchBytesGo
    rw [dite_eq_left hlt2, dite_eq_left hlt1]
    dsimp only
    let b : UInt8 :=
      if hDict : dict.size + acc.size - offset < dict.size then
        dict[dict.size + acc.size - offset]'hDict
      else
        acc[dict.size + acc.size - offset - dict.size]'(by omega)
    have hB' : offset ≤ dict.size + (acc.push b).size := by simp [Array.size_push]; omega
    have ih := copyMatchBytesGo_take dict offset ml1 ml2 hOffPos hle (i + 1) (by omega) (acc.push b) hB'
    have hsz : (acc.push b).size + (ml1 - (i + 1)) = acc.size + (ml1 - i) := by
      simp [Array.size_push]; omega
    rw [hsz] at ih
    exact ih
  · conv => rhs; unfold copyMatchBytesGo
    rw [dite_eq_right hlt1]
    have heq : ml1 - i = 0 := by omega
    rw [heq, Nat.add_zero]
    exact copyMatchBytesGo_extract_prefix dict offset ml2 hOffPos i acc hB
termination_by ml1 - i

theorem copyMatchBytes_take (dict : ByteArray) (offset ml1 ml2 : Nat) (out : Array UInt8)
    (hOffPos : 0 < offset) (hB : offset ≤ dict.size + out.size) (hle : ml1 ≤ ml2) :
    (copyMatchBytes dict offset ml2 out hOffPos hB).extract 0 (out.size + ml1) =
    copyMatchBytes dict offset ml1 out hOffPos hB := by
  have h := copyMatchBytesGo_take dict offset ml1 ml2 hOffPos hle 0 (Nat.zero_le _) out hB
  simpa [copyMatchBytes] using h

theorem execMatch_extract_prefix {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {offset ml : Nat} {out out' : Array UInt8}
    (h : execMatch cfg dict maxOut offset ml out = .ok out') :
    out'.extract 0 out.size = out := by
  unfold execMatch at h
  split at h
  · split at h
    · split at h
      · cases h
        exact copyZeros_go_extract_prefix ml 0 out
      · cases h
    · split at h
      · cases h
        exact copyMatchBytesGo_extract_prefix dict offset ml (by omega) 0 out (by assumption)
      · cases h
  · cases h

theorem decodeSequences_extract_prefix {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict maxOut input ip out hadMatch lastMatchStart = .ok res) :
    res.extract 0 out.size = out := by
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
              exact copyLiterals_extract_prefix input ip2 ll out hLitIn
          · split at h
            · split at h
              · cases h
              · rename_i ml ip5 hML
                split at h
                · cases h
                · rename_i out2 hEx
                  have _ := decodeFieldLen_ip_le hLL
                  have _ := decodeFieldLen_ip_le hML
                  have h1 : res.extract 0 out2.size = out2 := decodeSequences_extract_prefix h
                  have h2 : out2.extract 0 (copyLiterals input ip2 ll out hLitIn).size =
                      copyLiterals input ip2 ll out hLitIn := execMatch_extract_prefix hEx
                  have h3 : (copyLiterals input ip2 ll out hLitIn).extract 0 out.size = out :=
                    copyLiterals_extract_prefix input ip2 ll out hLitIn
                  have hsz1 : (copyLiterals input ip2 ll out hLitIn).size ≤ out2.size := by
                    rw [execMatch_size hEx]; omega
                  have hsz0 : out.size ≤ (copyLiterals input ip2 ll out hLitIn).size := by
                    rw [copyLiterals_size]; omega
                  calc res.extract 0 out.size
                      = (res.extract 0 out2.size).extract 0 out.size :=
                        (array_extract_extract_min (by omega)).symm
                    _ = out2.extract 0 out.size := by rw [h1]
                    _ = (out2.extract 0 (copyLiterals input ip2 ll out hLitIn).size).extract 0 out.size :=
                        (array_extract_extract_min hsz0).symm
                    _ = (copyLiterals input ip2 ll out hLitIn).extract 0 out.size := by rw [h2]
                    _ = out := h3
            · cases h
        · cases h
      · cases h
  · cases h
termination_by input.size - ip

/-! ## Output Size Bound for `decodeBlockPartial` -/

theorem execMatchPartial_size {cfg : DecoderConfig} {dict : ByteArray}
    {offset copyML : Nat} {out out' : Array UInt8}
    (h : execMatchPartial cfg dict offset copyML out = .ok out') :
    out'.size = out.size + copyML := by
  unfold execMatchPartial at h
  split at h
  · split at h
    · cases h; exact copyZeros_size copyML out
    · cases h
  · split at h
    · cases h; exact copyMatchBytes_size dict offset copyML out (by omega) (by assumption)
    · cases h

theorem decodeSequencesPartial_size_le {cfg : DecoderConfig} {dict : ByteArray}
    {target : Nat} {input : ByteArray} {ip : Nat} {out res : Array UInt8}
    (hout : out.size ≤ target)
    (h : decodeSequencesPartial cfg dict target input ip out = .ok res) :
    res.size ≤ target := by
  unfold decodeSequencesPartial at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      have hLitIn' : ip2 + min ll (min (input.size - ip2) (target - out.size)) ≤ input.size := by
        have h1 : ip + 1 ≤ ip2 := decodeFieldLen_ip_le hLL
        have h2 : ip2 ≤ input.size := by
          unfold decodeFieldLen at hLL
          split at hLL
          · exact (readVarLen_ip_bounds hLL).2
          · cases hLL; omega
        omega
      have hsz1 : (copyLiterals input ip2 (min ll (min (input.size - ip2) (target - out.size))) out hLitIn').size ≤ target := by
        rw [copyLiterals_size]; omega
      split at h
      · cases h; exact hsz1
      · split at h
        · cases h; exact hsz1
        · split at h
          · cases h
          · rename_i ml ip5 hML
            split at h
            · cases h
            · rename_i out2 hEx
              have hsz2 : out2.size ≤ target := by
                rw [execMatchPartial_size hEx]; omega
              split at h
              · cases h; exact hsz2
              · have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                exact decodeSequencesPartial_size_le hsz2 h
  · cases h
termination_by input.size - ip

theorem decodeBlockPartial_size_le (cfg : DecoderConfig) (dict : ByteArray)
    (target : Nat) (input : ByteArray) (out : Array UInt8)
    (h : decodeBlockPartial cfg dict target input = .ok out) :
    out.size ≤ target := by
  unfold decodeBlockPartial at h
  split at h
  · split at h
    · cases h
    · cases h
      simp [Array.size_extract]
      omega
  · split at h
    · cases h; simp
    · split at h
      · cases h
      · exact decodeSequencesPartial_size_le (by simp) h

/-! ## Monotonicity and Agreement with Full `decodeSequences` -/

theorem execMatchPartial_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {offset copyML : Nat} {out out' : Array UInt8}
    (h : execMatchPartial cfg1 dict offset copyML out = .ok out') :
    execMatchPartial cfg2 dict offset copyML out = .ok out' := by
  unfold execMatchPartial at h ⊢
  split at h
  · rename_i hZero
    rw [dite_eq_left hZero]
    split at h
    · rename_i hAllow
      rw [ite_eq_left (hle.1 hAllow)]
      exact h
    · cases h
  · rename_i hNeZero
    rw [dite_eq_right hNeZero]
    exact h

theorem decodeSequencesPartial_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {target : Nat} {input : ByteArray} {ip : Nat}
    {out res : Array UInt8}
    (h : decodeSequencesPartial cfg1 dict target input ip out = .ok res) :
    decodeSequencesPartial cfg2 dict target input ip out = .ok res := by
  unfold decodeSequencesPartial at h ⊢
  split at h
  · rename_i hTok
    rw [dite_eq_left hTok]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hEq
        rw [ite_eq_left hEq]; exact h
      · rename_i hNe
        rw [ite_eq_right hNe]
        split at h
        · rename_i hTail
          rw [dite_eq_left hTail]; exact h
        · rename_i hNotTail
          rw [dite_eq_right hNotTail]
          split at h
          · cases h
          · rename_i ml ip5 hML
            split at h
            · cases h
            · rename_i out2 hEx
              rw [execMatchPartial_mono hle hEx]
              dsimp only
              split at h
              · rename_i hEq2
                rw [ite_eq_left hEq2]; exact h
              · rename_i hNe2
                rw [ite_eq_right hNe2]
                have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                exact decodeSequencesPartial_mono hle h
  · cases h
termination_by input.size - ip

private theorem decodeSequences_ip_lt_of_ok {cfg : DecoderConfig} {dict : ByteArray}
    {maxOut : Option Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg dict maxOut input ip out hadMatch lastMatchStart = .ok res) :
    ip < input.size := by
  unfold decodeSequences at h
  split at h
  · assumption
  · cases h

private theorem execMatch_to_partial_take {cfg : DecoderConfig} {dict : ByteArray}
    {offset ml copyML : Nat} {out outFull : Array UInt8}
    (hle : copyML ≤ ml)
    (h : execMatch cfg dict none offset ml out = .ok outFull) :
    execMatchPartial cfg dict offset copyML out = .ok (outFull.extract 0 (out.size + copyML)) := by
  unfold execMatch at h
  simp only [withinLimit, ite_true] at h
  unfold execMatchPartial
  split at h
  · rename_i hZero
    rw [dite_eq_left hZero]
    split at h
    · rename_i hAllow
      rw [ite_eq_left hAllow]
      cases h
      rw [copyZeros_take copyML ml out hle]
    · cases h
  · rename_i hNeZero
    rw [dite_eq_right hNeZero]
    split at h
    · rename_i hBound
      rw [dite_eq_left hBound]
      cases h
      rw [copyMatchBytes_take dict offset copyML ml out (by omega) hBound hle]
    · cases h

theorem decodeSequences_implies_partial {cfg : DecoderConfig} {dict : ByteArray}
    {target : Nat} {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {fullOut : Array UInt8}
    (hout : out.size < target)
    (h : decodeSequences cfg dict none input ip out hadMatch lastMatchStart = .ok fullOut) :
    decodeSequencesPartial cfg dict target input ip out =
      .ok (fullOut.extract 0 (min target fullOut.size)) := by
  unfold decodeSequences at h
  unfold decodeSequencesPartial
  split at h
  · rename_i hTok
    rw [dite_eq_left hTok]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        simp only [withinLimit, ite_true] at h
        let out1Full := copyLiterals input ip2 ll out hLitIn
        have hOut1FullSize : out1Full.size = out.size + ll := copyLiterals_size input ip2 ll out hLitIn
        let copyLen := min ll (min (input.size - ip2) (target - out.size))
        have hLitInP : ip2 + copyLen ≤ input.size := by omega
        by_cases hReachLit : target ≤ out.size + ll
        · -- Literals reach or exceed `target`: partial stops right here
          have hCL : copyLen = target - out.size := by
            show min ll (min (input.size - ip2) (target - out.size)) = target - out.size
            omega
          have hCL_le : copyLen ≤ ll := by omega
          have hOut1Eq : copyLiterals input ip2 copyLen out hLitInP =
              out1Full.extract 0 target := by
            have ht := copyLiterals_take input ip2 copyLen ll out hLitInP hLitIn hCL_le
            have hsum : out.size + copyLen = target := by omega
            rw [hsum] at ht
            exact ht.symm
          have hFullSz : out1Full.size ≤ fullOut.size := by
            split at h
            · split at h
              · cases h
              · cases h; exact Nat.le_refl _
            · split at h
              · split at h
                · cases h
                · rename_i ml ip5 hML
                  split at h
                  · cases h
                  · rename_i out2 hEx
                    have hs1 := decodeSequences_size_le_res h
                    have hs2 := execMatch_size hEx
                    dsimp only [out1Full]
                    omega
              · cases h
          have hFullPrefix : fullOut.extract 0 out1Full.size = out1Full := by
            split at h
            · split at h
              · cases h
              · cases h; exact array_extract_eq_self (Nat.le_refl _)
            · split at h
              · split at h
                · cases h
                · rename_i ml ip5 hML
                  split at h
                  · cases h
                  · rename_i out2 hEx
                    have hp1 := decodeSequences_extract_prefix h
                    have hp2 := execMatch_extract_prefix hEx
                    have hs2 : out1Full.size ≤ out2.size := by
                      have := execMatch_size hEx; dsimp only [out1Full]; omega
                    calc fullOut.extract 0 out1Full.size
                        = (fullOut.extract 0 out2.size).extract 0 out1Full.size :=
                          (array_extract_extract_min hs2).symm
                      _ = out2.extract 0 out1Full.size := by rw [hp1]
                      _ = out1Full := hp2
              · cases h
          have hSzEq : ((copyLiterals input ip2 copyLen out hLitInP).size == target) = true := by
            rw [copyLiterals_size]; simp; omega
          rw [ite_eq_left hSzEq]
          congr 1
          have hMin : min target fullOut.size = target := by omega
          rw [hMin, hOut1Eq, ← hFullPrefix, array_extract_extract_min (by omega)]
        · -- Literals stay strictly below `target`
          have hCL : copyLen = ll := by
            show min ll (min (input.size - ip2) (target - out.size)) = ll
            omega
          have hOut1Same : copyLiterals input ip2 copyLen out hLitInP = out1Full := by
            have ht := copyLiterals_take input ip2 copyLen ll out hLitInP hLitIn (by omega)
            have hsum : out.size + copyLen = out1Full.size := by omega
            rw [hsum, array_extract_eq_self (Nat.le_refl _)] at ht
            exact ht.symm
          have hSzNe : ¬(((copyLiterals input ip2 copyLen out hLitInP).size == target) = true) := by
            rw [copyLiterals_size]; simp; omega
          rw [ite_eq_right hSzNe]
          split at h
          · -- Last sequence in full decoder: `ip2 + ll == input.size`
            rename_i hEnd
            have hip3End : ip2 + copyLen = input.size := by
              have : ip2 + ll = input.size := by simpa using hEnd
              omega
            have hTail : input.size - (ip2 + copyLen) ≤ 2 := by omega
            rw [dite_eq_left hTail]
            split at h
            · cases h
            · cases h
              rw [hOut1Same]
              have hMin : min target out1Full.size = out1Full.size := by omega
              rw [hMin, array_extract_eq_self (Nat.le_refl _)]
          · -- Non-final sequence in full decoder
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
                  have hip5Lt : ip5 < input.size := decodeSequences_ip_lt_of_ok h
                  have hNotTail : ¬(input.size - (ip2 + copyLen) ≤ 2) := by omega
                  rw [dite_eq_right hNotTail]
                  have hIp3Eq : ip2 + copyLen = ip2 + ll := by omega
                  have hOffEq : readLE16 input (ip2 + copyLen) (by omega) = readLE16 input (ip2 + ll) hOffIn := by
                    simp [readLE16, hIp3Eq]
                  have hMLEq : decodeFieldLen input (ip2 + copyLen + 2) (input[ip].toNat &&& mlMask) minMatch = .ok (ml, ip5) := by
                    simpa [hIp3Eq] using hML
                  rw [hMLEq]
                  dsimp only
                  rw [hOut1Same, hOffEq]
                  let copyML := min ml (target - out1Full.size)
                  have hCopyMLLe : copyML ≤ ml := Nat.min_le_left _ _
                  have hExP := execMatch_to_partial_take hCopyMLLe hEx
                  rw [hExP]
                  dsimp only
                  by_cases hReachMatch : target ≤ out1Full.size + ml
                  · -- Match reaches or exceeds `target`
                    have hSum : out1Full.size + copyML = target := by
                      show out1Full.size + min ml (target - out1Full.size) = target
                      omega
                    have hOut2Sz : out2.size = out1Full.size + ml := execMatch_size hEx
                    have hFullSz : out2.size ≤ fullOut.size := decodeSequences_size_le_res h
                    have hFullPref : fullOut.extract 0 out2.size = out2 := decodeSequences_extract_prefix h
                    have hEq2 : ((out2.extract 0 (out1Full.size + copyML)).size == target) = true := by
                      simp [Array.size_extract]; omega
                    rw [ite_eq_left hEq2]
                    congr 1
                    have hMin : min target fullOut.size = target := by omega
                    rw [hMin, hSum, ← hFullPref, array_extract_extract_min (by omega)]
                  · -- Match stays strictly below `target`: recurse
                    have hCopyMLFull : copyML = ml := by
                      show min ml (target - out1Full.size) = ml
                      omega
                    have hOut2Sz : out2.size = out1Full.size + ml := execMatch_size hEx
                    have hExtractOut2 : out2.extract 0 (out1Full.size + copyML) = out2 := by
                      rw [hCopyMLFull, ← hOut2Sz]
                      exact array_extract_eq_self (Nat.le_refl _)
                    rw [hExtractOut2]
                    have hNe2 : ¬((out2.size == target) = true) := by simp; omega
                    rw [ite_eq_right hNe2]
                    exact decodeSequences_implies_partial (by omega) h
            · cases h
      · cases h
  · cases h
termination_by input.size - ip

/-! ## Top-Level Theorems for `decodeBlockPartial` -/

theorem decodeBlockPartial_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {target : Nat} {input : ByteArray} {out : Array UInt8}
    (h : decodeBlockPartial cfg1 dict target input = .ok out) :
    decodeBlockPartial cfg2 dict target input = .ok out := by
  unfold decodeBlockPartial at h ⊢
  by_cases hc2 : cfg2.requireEndConditions = true
  · have hc1 : cfg1.requireEndConditions = true := hle.2 hc2
    rw [ite_eq_left hc1] at h
    rw [ite_eq_left hc2]
    split at h
    · cases h
    · rename_i fullOut hFull
      rw [decodeBlock_mono hle (maxOutLe_refl none) hFull]
      exact h
  · rw [ite_eq_right hc2]
    by_cases hc1 : cfg1.requireEndConditions = true
    · rw [ite_eq_left hc1] at h
      split at h
      · cases h
      · rename_i fullOut hFull
        cases h
        have hFull2 := decodeBlock_mono hle (maxOutLe_refl none) hFull
        unfold decodeBlock at hFull2
        split at hFull2
        · cases hFull2
        · rename_i hne
          by_cases ht0 : target = 0
          · subst ht0
            simp [Array.extract_empty_of_stop_le_start]
          · rw [ite_eq_right (by simp [ht0]), ite_eq_right hne]
            exact decodeSequences_implies_partial (by simp; omega) hFull2
    · rw [ite_eq_right hc1] at h
      split at h
      · rename_i ht0
        rw [ite_eq_left ht0]; exact h
      · rename_i htn0
        rw [ite_eq_right htn0]
        split at h
        · cases h
        · rename_i hne
          rw [ite_eq_right hne]
          exact decodeSequencesPartial_mono hle h

theorem decodeBlockPartial_accepting_agree
    (dict : ByteArray) (target : Nat) (input : ByteArray)
    (cfg1 cfg2 : DecoderConfig) (out1 out2 : Array UInt8)
    (h1 : decodeBlockPartial cfg1 dict target input = .ok out1)
    (h2 : decodeBlockPartial cfg2 dict target input = .ok out2) :
    out1 = out2 := by
  have hl1 := decodeBlockPartial_mono (le_loosest cfg1) h1
  have hl2 := decodeBlockPartial_mono (le_loosest cfg2) h2
  rw [hl1] at hl2
  cases hl2
  rfl

/-! ## 65535-Byte Dictionary Window Invariance for Partial Decoding -/

theorem execMatchPartial_trimDict (cfg : DecoderConfig) (dict : ByteArray)
    (offset copyML : Nat) (out : Array UInt8) (hoff : offset ≤ maxOffset) :
    execMatchPartial cfg dict offset copyML out =
    execMatchPartial cfg (trimDict dict) offset copyML out := by
  unfold execMatchPartial
  split
  · rfl
  · rename_i hne
    have hpos : 0 < offset := by omega
    have htd := trimDict_size dict
    have hiff : offset ≤ dict.size + out.size ↔ offset ≤ (trimDict dict).size + out.size := by
      rw [htd]; omega
    by_cases hB : offset ≤ dict.size + out.size
    · have hB' : offset ≤ (trimDict dict).size + out.size := hiff.mp hB
      rw [dite_eq_left hB, dite_eq_left hB']
      congr 1
      exact copyMatchBytesGo_trimDict dict offset copyML hpos hoff 0 out hB hB'
    · have hB' : ¬(offset ≤ (trimDict dict).size + out.size) := fun h => hB (hiff.mpr h)
      rw [dite_eq_right hB, dite_eq_right hB']

theorem decodeSequencesPartial_trimDict (cfg : DecoderConfig) (dict : ByteArray)
    (target : Nat) (input : ByteArray) (ip : Nat) (out : Array UInt8) :
    decodeSequencesPartial cfg dict target input ip out =
    decodeSequencesPartial cfg (trimDict dict) target input ip out := by
  unfold decodeSequencesPartial
  split
  · dsimp only
    split
    · rfl
    · rename_i ll ip2 hLL
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rename_i ml ip5 hML
            have hoff := readLE16_le_maxOffset input (ip2 + min ll (min (input.size - ip2) (target - out.size))) (by omega)
            rw [execMatchPartial_trimDict cfg dict _ _ _ hoff]
            cases execMatchPartial cfg (trimDict dict)
                (readLE16 input (ip2 + min ll (min (input.size - ip2) (target - out.size))) (by omega))
                (min ml (target - (copyLiterals input ip2 (min ll (min (input.size - ip2) (target - out.size))) out _).size))
                (copyLiterals input ip2 (min ll (min (input.size - ip2) (target - out.size))) out _) with
            | error e => rfl
            | ok out2 =>
              dsimp only
              split
              · rfl
              · have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                exact decodeSequencesPartial_trimDict cfg dict target input ip5 out2
  · rfl
termination_by input.size - ip

theorem decodeBlockPartial_dict_window (cfg : DecoderConfig) (dict : ByteArray)
    (target : Nat) (input : ByteArray) :
    decodeBlockPartial cfg dict target input =
    decodeBlockPartial cfg (trimDict dict) target input := by
  unfold decodeBlockPartial
  split
  · rw [decodeBlock_dict_window cfg dict none input]
  · split
    · rfl
    · split
      · rfl
      · exact decodeSequencesPartial_trimDict cfg dict target input 0 #[]

end Lz4.Proofs
