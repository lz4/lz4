/-
# Basic types, constants, and configuration for the LZ4 Block Format specification

This module defines the normative constants from `doc/lz4_Block_format.md`,
the error type `DecodeError`, the permissiveness-ordered `DecoderConfig`,
and helper utilities (`readLE16`, `trimDict`, `withinLimit`).
-/

namespace Lz4

/-! ## Normative Block Format Constants (`doc/lz4_Block_format.md`) -/

/-- Minimum match length (`minmatch`, `doc/lz4_Block_format.md` § Compressed block format). -/
def minMatch : Nat := 4

/-- Minimum number of literal bytes at the end of a block containing a match
(`doc/lz4_Block_format.md` § End of block conditions, rule 2). -/
def lastLiterals : Nat := 5

/-- Minimum distance from the start of the last match to the end of the block
(`doc/lz4_Block_format.md` § End of block conditions, rule 3). -/
def mfLimit : Nat := 12

/-- Maximum encodable match offset (16-bit unsigned little-endian: `1..65535`). -/
def maxOffset : Nat := 65535

/-- Mask for the 4-bit literal length field in a sequence token (high nibble). -/
def runMask : Nat := 15

/-- Mask for the 4-bit match length field in a sequence token (low nibble). -/
def mlMask : Nat := 15

/-- Bit shift for the literal length field in a sequence token. -/
def mlBits : Nat := 4

/-! ## Errors and Results -/

/-- Errors returned by the LZ4 block decoder.
Array indexing in `Lz4.Block` is statically bounds-checked by Lean's type
checker, so no panic or internal-error variant is needed. -/
inductive DecodeError where
  /-- Input block is empty (0 bytes); an empty decoded block is encoded as `[0x00]`. -/
  | emptyInput
  /-- Unexpected end of input while reading a token, variable length, literals, or offset. -/
  | truncatedInput
  /-- Match offset is 0, which is invalid under the strict block format specification. -/
  | zeroOffset
  /-- Match offset reaches before the start of the available history (`dict ++ output`). -/
  | offsetOutOfRange
  /-- Decoded output would exceed the caller-supplied `maxOutputSize` bound. -/
  | outputLimitExceeded
  /-- Violation of `doc/lz4_Block_format.md` § End of block conditions (rules 2–3). -/
  | invalidEndOfBlock
  deriving Repr, DecidableEq, BEq

abbrev DecodeResult (α : Type) := Except DecodeError α

instance : ToString DecodeError where
  toString
    | .emptyInput => "empty input"
    | .truncatedInput => "truncated input"
    | .zeroOffset => "zero match offset"
    | .offsetOutOfRange => "match offset out of range"
    | .outputLimitExceeded => "output limit exceeded"
    | .invalidEndOfBlock => "invalid end-of-block conditions"

/-! ## Decoder Configuration and Permissiveness Order -/

/-- Parameterizes the decoder to separate the normative LZ4 Block Format
(`strictestConfig`) from known historical tolerances of reference decoders
such as `LZ4_decompress_safe` in `lib/lz4.c` (bounded above by `loosestConfig`).

`strictestConfig` **is** the normative block format (`doc/lz4_Block_format.md`):
`offset = 0` is invalid, and the end-of-block rules (rules 2–3) are strict.
`loosestConfig` does not define a format variant; it only bounds what
permissive C decoders accept in practice (zero-filling on `offset = 0` and
checking `MFLIMIT`/`LASTLITERALS` against `dstCapacity` rather than the final
decoded size). -/
structure DecoderConfig where
  allowZeroOffset : Bool := false
  requireEndConditions : Bool := true
  deriving Repr, DecidableEq, BEq

/-- Normative LZ4 Block Format (`doc/lz4_Block_format.md`): rejects `offset = 0`
and enforces all end-of-block conditions. -/
def strictestConfig : DecoderConfig :=
  { allowZeroOffset := false
    requireEndConditions := true }

/-- Upper bound on permissive decoders such as `LZ4_decompress_safe` in `lib/lz4.c`. -/
def loosestConfig : DecoderConfig :=
  { allowZeroOffset := true
    requireEndConditions := false }

/-- Permissiveness ordering on `DecoderConfig`: `DecoderConfigLe c1 c2` means
`c2` accepts at least every input accepted by `c1`. -/
def DecoderConfigLe (c1 c2 : DecoderConfig) : Prop :=
  (c1.allowZeroOffset = true → c2.allowZeroOffset = true) ∧
  (c2.requireEndConditions = true → c1.requireEndConditions = true)

/-! ## Output Limit and Dictionary Window Helpers -/

/-- Check whether `n` fits within an optional output capacity bound
(`none` = unbounded pure format specification; `some cap` = bounded decoder). -/
@[inline]
def withinLimit (n : Nat) (maxOut : Option Nat) : Bool :=
  match maxOut with
  | none => true
  | some cap => decide (n ≤ cap)

/-- Ordering on optional output bounds: `some a ≤ some b` when `a ≤ b`,
and every `some a` is below `none` (unbounded). -/
def MaxOutLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Keep at most the last `maxOffset` (65535) bytes of `dict`, which is the
maximum history reachable by a 16-bit LZ4 match offset. -/
def trimDict (dict : ByteArray) : ByteArray :=
  if dict.size ≤ maxOffset then
    dict
  else
    dict.extract (dict.size - maxOffset) dict.size

/-! ## Little-Endian Reading -/

/-- Read a 16-bit unsigned little-endian integer at `ip` in `input`. -/
@[inline]
def readLE16 (input : ByteArray) (ip : Nat) (h : ip + 2 ≤ input.size) : Nat :=
  let lo := (input[ip]'(by omega)).toNat
  let hi := (input[ip + 1]'(by omega)).toNat
  lo + hi * 256

end Lz4
