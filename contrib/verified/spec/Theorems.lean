/-
# Top-level theorems about the LZ4 Block Format specification

This module states, in one place, the human-reviewed contract for
`Lz4.decodeBlock`:
- Monotonicity in `DecoderConfig` and output uniqueness across configs
- Exact equivalence between bounded (`some cap`) and unbounded (`none`) decoding
- Maximum decompression expansion bound (`out.size ≤ 255 * input.size`)
- 65535-byte dictionary window invariance (`trimDict`)
- Boundary behavior on empty input and empty block `[0x00]`

All proofs live under `Lz4/Proofs/` and are checked by Lean's kernel;
the axiom gate (`scripts/check_axioms.sh`) automatically audits every
theorem declared in this module.
-/

import Lz4.Basic
import Lz4.Block
import Lz4.Proofs.Monotonicity
import Lz4.Proofs.Properties

namespace Lz4

/-- Acceptance of a compressed block: decoding succeeds and produces `out`. -/
def Accepts (cfg : DecoderConfig) (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) (out : Array UInt8) : Prop :=
  decodeBlock cfg dict maxOutputSize input = .ok out

/-- Rejection of a compressed block: decoding stops with some error. -/
def Rejects (cfg : DecoderConfig) (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) : Prop :=
  ∃ e, decodeBlock cfg dict maxOutputSize input = .error e

/-- If the normative strict decoder accepts a block, every decoder at or above
it in `DecoderConfigLe` accepts the same block with the exact same output bytes. -/
theorem strictest_accepts_all (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) (out : Array UInt8) (cfg : DecoderConfig) :
    DecoderConfigLe strictestConfig cfg →
    Accepts strictestConfig dict maxOutputSize input out →
    Accepts cfg dict maxOutputSize input out :=
  fun hle h => Proofs.decodeBlock_mono hle (Proofs.maxOutLe_refl _) h

/-- If the loosest decoder rejects a block, every decoder at or below it in
`DecoderConfigLe` rejects it too. -/
theorem loosest_rejects_all (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) (cfg : DecoderConfig) :
    DecoderConfigLe cfg loosestConfig →
    Rejects loosestConfig dict maxOutputSize input →
    Rejects cfg dict maxOutputSize input := by
  intro hle ⟨e, he⟩
  cases h : decodeBlock cfg dict maxOutputSize input with
  | error e' => exact ⟨e', h⟩
  | ok out =>
    have hl := Proofs.decodeBlock_mono hle (Proofs.maxOutLe_refl _) h
    rw [hl] at he
    cases he

/-- If any decoder rejects a block, the normative strict decoder rejects it too. -/
theorem rejects_match_strictest (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) (cfg : DecoderConfig) :
    DecoderConfigLe strictestConfig cfg →
    Rejects cfg dict maxOutputSize input →
    Rejects strictestConfig dict maxOutputSize input := by
  intro hle ⟨e, he⟩
  cases h : decodeBlock strictestConfig dict maxOutputSize input with
  | error e' => exact ⟨e', h⟩
  | ok out =>
    have hc := Proofs.decodeBlock_mono hle (Proofs.maxOutLe_refl _) h
    rw [hc] at he
    cases he

/-- Any two decoder configurations that both accept an input (even with
different `maxOutputSize` bounds) produce identical decoded bytes. -/
theorem accepting_configs_same_output
    (dict : ByteArray) (maxOut1 maxOut2 : Option Nat) (input : ByteArray)
    (cfg1 cfg2 : DecoderConfig) (out1 out2 : Array UInt8) :
    Accepts cfg1 dict maxOut1 input out1 →
    Accepts cfg2 dict maxOut2 input out2 →
    out1 = out2 :=
  Proofs.decodeBlock_accepting_agree dict maxOut1 maxOut2 input cfg1 cfg2 out1 out2

/-- Bounded decoding (`some cap`) accepts `out` if and only if unbounded format
decoding (`none`) accepts `out` and `out.size ≤ cap`. -/
theorem decodeBlock_bounded_iff (cfg : DecoderConfig) (dict : ByteArray)
    (cap : Nat) (input : ByteArray) (out : Array UInt8) :
    Accepts cfg dict (some cap) input out ↔
    (Accepts cfg dict none input out ∧ out.size ≤ cap) :=
  Proofs.decodeBlock_bounded_iff cfg dict cap input out

/-- Universal expansion bound of the LZ4 Block Format: even without an explicit
`maxOutputSize`, every accepted block expands by at most `255×`. -/
theorem decodeBlock_expansion_bound (cfg : DecoderConfig) (dict : ByteArray)
    (maxOutputSize : Option Nat) (input : ByteArray) (out : Array UInt8) :
    Accepts cfg dict maxOutputSize input out →
    out.size ≤ 255 * input.size :=
  Proofs.decodeBlock_expansion_bound

/-- Dictionary window invariance: bytes of `dict` more than 65535 bytes before
its end never affect decoding (neither output bytes nor error result). -/
theorem decodeBlock_dict_window (cfg : DecoderConfig) (dict : ByteArray)
    (maxOutputSize : Option Nat) (input : ByteArray) :
    decodeBlock cfg dict maxOutputSize input =
    decodeBlock cfg (trimDict dict) maxOutputSize input :=
  Proofs.decodeBlock_dict_window cfg dict maxOutputSize input

/-- An empty input (0 bytes) is always rejected with `DecodeError.emptyInput`. -/
theorem decodeBlock_empty_input_rejects (cfg : DecoderConfig) (dict : ByteArray)
    (maxOutputSize : Option Nat) (input : ByteArray) :
    input.size = 0 →
    decodeBlock cfg dict maxOutputSize input = .error .emptyInput :=
  Proofs.decodeBlock_empty_input cfg dict maxOutputSize input

/-- The 1-byte block `[0x00]` always decodes to the empty output `#[]`
(`doc/lz4_Block_format.md` § End of block conditions, rule 2). -/
theorem decodeBlock_empty_block_ok (cfg : DecoderConfig) (dict : ByteArray)
    (maxOutputSize : Option Nat) :
    Accepts cfg dict maxOutputSize (ByteArray.mk #[0]) #[] :=
  Proofs.decodeBlock_empty_block cfg dict maxOutputSize

end Lz4
