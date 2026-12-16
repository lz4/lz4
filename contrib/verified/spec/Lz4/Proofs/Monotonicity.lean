/-
# Monotonicity and output-agreement proofs for `decodeBlock`

Proves that `decodeBlock` is monotone with respect to `DecoderConfigLe`
and `MaxOutLe`, and that any two configurations accepting the same input
produce identical output bytes.
-/

import Lz4.Block

namespace Lz4.Proofs

theorem configLe_refl (cfg : DecoderConfig) : DecoderConfigLe cfg cfg :=
  ⟨id, id⟩

theorem strictest_le (cfg : DecoderConfig) : DecoderConfigLe strictestConfig cfg :=
  ⟨fun h => by simp [strictestConfig] at h, fun _ => rfl⟩

theorem le_loosest (cfg : DecoderConfig) : DecoderConfigLe cfg loosestConfig :=
  ⟨fun _ => rfl, fun h => by simp [loosestConfig] at h⟩

theorem maxOutLe_refl (m : Option Nat) : MaxOutLe m m := by
  cases m <;> simp [MaxOutLe]

theorem maxOutLe_none (m : Option Nat) : MaxOutLe m none := by
  cases m <;> simp [MaxOutLe]

theorem withinLimit_mono {n : Nat} {m1 m2 : Option Nat}
    (hle : MaxOutLe m1 m2) (h : withinLimit n m1 = true) :
    withinLimit n m2 = true := by
  cases m1 <;> cases m2 <;> simp [withinLimit, MaxOutLe] at hle h ⊢
  omega

theorem execMatch_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {maxOut1 maxOut2 : Option Nat}
    (hmax : MaxOutLe maxOut1 maxOut2)
    {offset ml : Nat} {out out' : Array UInt8}
    (h : execMatch cfg1 dict maxOut1 offset ml out = .ok out') :
    execMatch cfg2 dict maxOut2 offset ml out = .ok out' := by
  unfold execMatch at h ⊢
  split at h
  · rename_i hOut1
    rw [ite_eq_left (withinLimit_mono hmax hOut1)]
    split at h
    · rename_i hZero
      rw [dite_eq_left hZero]
      split at h
      · rename_i hAllow1
        rw [ite_eq_left (hle.1 hAllow1)]
        exact h
      · cases h
    · rename_i hNeZero
      rw [dite_eq_right hNeZero]
      exact h
  · cases h

theorem checkEndOfBlock_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {hadMatch : Bool} {lastMatchStart lastLitLen finalSize : Nat}
    (h : checkEndOfBlock cfg1 hadMatch lastMatchStart lastLitLen finalSize = .ok ()) :
    checkEndOfBlock cfg2 hadMatch lastMatchStart lastLitLen finalSize = .ok () := by
  unfold checkEndOfBlock at h ⊢
  by_cases hc2 : cfg2.requireEndConditions = true
  · have hc1 : cfg1.requireEndConditions = true := hle.2 hc2
    simp only [hc1, hc2, Bool.true_and] at h ⊢
    exact h
  · have hc2f : cfg2.requireEndConditions = false := Bool.eq_false_iff.mpr hc2
    simp [hc2f]

theorem decodeSequences_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {maxOut1 maxOut2 : Option Nat} (hmax : MaxOutLe maxOut1 maxOut2)
    {input : ByteArray} {ip : Nat} {out : Array UInt8}
    {hadMatch : Bool} {lastMatchStart : Nat} {res : Array UInt8}
    (h : decodeSequences cfg1 dict maxOut1 input ip out hadMatch lastMatchStart = .ok res) :
    decodeSequences cfg2 dict maxOut2 input ip out hadMatch lastMatchStart = .ok res := by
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
        split at h
        · rename_i hLitOut1
          rw [ite_eq_left (withinLimit_mono hmax hLitOut1)]
          split at h
          · rename_i hEnd
            rw [ite_eq_left hEnd]
            split at h
            · cases h
            · rename_i hChk
              rw [checkEndOfBlock_mono hle hChk]
              exact h
          · rename_i hNotEnd
            rw [ite_eq_right hNotEnd]
            split at h
            · rename_i hOffIn
              rw [dite_eq_left hOffIn]
              split at h
              · cases h
              · rename_i ml ip5 hML
                split at h
                · cases h
                · rename_i out2 hEx
                  rw [execMatch_mono hle hmax hEx]
                  have _ := decodeFieldLen_ip_le hLL
                  have _ := decodeFieldLen_ip_le hML
                  exact decodeSequences_mono hle hmax h
            · cases h
        · cases h
      · cases h
  · cases h
termination_by input.size - ip

theorem decodeBlock_mono {cfg1 cfg2 : DecoderConfig}
    (hle : DecoderConfigLe cfg1 cfg2)
    {dict : ByteArray} {maxOut1 maxOut2 : Option Nat} (hmax : MaxOutLe maxOut1 maxOut2)
    {input : ByteArray} {out : Array UInt8}
    (h : decodeBlock cfg1 dict maxOut1 input = .ok out) :
    decodeBlock cfg2 dict maxOut2 input = .ok out := by
  unfold decodeBlock at h ⊢
  split at h
  · cases h
  · rename_i hne
    rw [ite_eq_right hne]
    exact decodeSequences_mono hle hmax h

/-- Any two configurations that both accept the same input (at the same `dict`
and any `maxOut1`, `maxOut2`) produce identical output bytes. -/
theorem decodeBlock_accepting_agree
    (dict : ByteArray) (maxOut1 maxOut2 : Option Nat) (input : ByteArray)
    (cfg1 cfg2 : DecoderConfig) (out1 out2 : Array UInt8)
    (h1 : decodeBlock cfg1 dict maxOut1 input = .ok out1)
    (h2 : decodeBlock cfg2 dict maxOut2 input = .ok out2) :
    out1 = out2 := by
  have hl1 := decodeBlock_mono (le_loosest cfg1) (maxOutLe_none maxOut1) h1
  have hl2 := decodeBlock_mono (le_loosest cfg2) (maxOutLe_none maxOut2) h2
  rw [hl1] at hl2
  cases hl2
  rfl

end Lz4.Proofs
