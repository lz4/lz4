/-
# Executable Lean 4 specification of the LZ4 Block Format

Implements `doc/lz4_Block_format.md` directly as a total, terminating,
executable decoder `decodeBlock`.

Every array access is statically bounds-checked using proofs erased at
compilation, so no unchecked indexing or panic is possible.
-/

import Lz4.Basic

namespace Lz4

/-! ## Variable-Length Integer Decoding -/

/-- Decode the variable-length extension bytes following a nibble of `15`
(`doc/lz4_Block_format.md` § Compressed block format).

Reads bytes starting at `ip`, adding each byte (`0..255`) to `acc`,
stopping after the first byte `< 255`. Returns `(total, nextIp)`. -/
def readVarLen (input : ByteArray) (ip : Nat) (acc : Nat) : DecodeResult (Nat × Nat) :=
  if h : ip < input.size then
    let b := (input[ip]'h).toNat
    let acc' := acc + b
    let ip' := ip + 1
    if b == 255 then
      readVarLen input ip' acc'
    else
      .ok (acc', ip')
  else
    .error .truncatedInput
termination_by input.size - ip

/-- Decode a 4-bit token length field (`nibble`) with optional `readVarLen`
extension bytes when `nibble = 15`, adding `base` (`0` for literals,
`minMatch` for matches). -/
def decodeFieldLen (input : ByteArray) (ip : Nat) (nibble : Nat) (base : Nat) :
    DecodeResult (Nat × Nat) :=
  if nibble == 15 then
    readVarLen input ip (nibble + base)
  else
    .ok (nibble + base, ip)

/-- Auxiliary lemma: `readVarLen` advances `ip` strictly and stays within `input.size`. -/
theorem readVarLen_ip_bounds {input : ByteArray} {ip acc total ip' : Nat}
    (h : readVarLen input ip acc = .ok (total, ip')) :
    ip < ip' ∧ ip' ≤ input.size := by
  unfold readVarLen at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · have ih := readVarLen_ip_bounds h
      omega
    · cases h
      omega
  · cases h
termination_by input.size - ip

/-- Auxiliary lemma: `decodeFieldLen` never moves `ip` backwards. -/
theorem decodeFieldLen_ip_le {input : ByteArray} {ip nibble base total ip' : Nat}
    (h : decodeFieldLen input ip nibble base = .ok (total, ip')) :
    ip ≤ ip' := by
  unfold decodeFieldLen at h
  split at h
  · have hb := readVarLen_ip_bounds h; omega
  · cases h; omega

/-! ## Literal and Match Copying -/

/-- Append `ll` literal bytes from `input[ip .. ip + ll)` to `out`. -/
def copyLiterals (input : ByteArray) (ip : Nat) (ll : Nat) (out : Array UInt8)
    (hIn : ip + ll ≤ input.size) : Array UInt8 :=
  go 0 out
where
  go (i : Nat) (acc : Array UInt8) : Array UInt8 :=
    if h : i < ll then
      let b := input[ip + i]'(by omega)
      go (i + 1) (acc.push b)
    else
      acc
  termination_by ll - i

/-- Append `n` zero bytes to `out` (used when `cfg.allowZeroOffset = true` and `offset = 0`). -/
def copyZeros (n : Nat) (out : Array UInt8) : Array UInt8 :=
  go 0 out
where
  go (i : Nat) (acc : Array UInt8) : Array UInt8 :=
    if i < n then
      go (i + 1) (acc.push 0)
    else
      acc
  termination_by n - i

/-- Helper loop for `copyMatchBytes`. -/
def copyMatchBytesGo (dict : ByteArray) (offset : Nat) (ml : Nat) (hOffPos : 0 < offset)
    (i : Nat) (acc : Array UInt8) (hB : offset ≤ dict.size + acc.size) : Array UInt8 :=
  if _h : i < ml then
    let pos := dict.size + acc.size - offset
    let b : UInt8 :=
      if hDict : pos < dict.size then
        dict[pos]'hDict
      else
        acc[pos - dict.size]'(by omega)
    copyMatchBytesGo dict offset ml hOffPos (i + 1) (acc.push b) (by simp [Array.size_push]; omega)
  else
    acc
termination_by ml - i

/-- Copy `ml` match bytes one at a time in increasing order from `offset` bytes
before the current position in the virtual history `dict ++ out`
(`doc/lz4_Block_format.md` § Compressed block format).

Because bytes are pushed one at a time, overlapping matches (`ml > offset`)
naturally re-read bytes just written, and matches starting in `dict` seamlessly
cross into `out` when `offset` falls within `dict`. -/
def copyMatchBytes (dict : ByteArray) (offset : Nat) (ml : Nat) (out : Array UInt8)
    (hOffPos : 0 < offset) (hOffBound : offset ≤ dict.size + out.size) : Array UInt8 :=
  copyMatchBytesGo dict offset ml hOffPos 0 out hOffBound

/-- Execute one match copy operation according to `cfg`. -/
def execMatch (cfg : DecoderConfig) (dict : ByteArray) (maxOutputSize : Option Nat)
    (offset : Nat) (ml : Nat) (out : Array UInt8) : DecodeResult (Array UInt8) :=
  if withinLimit (out.size + ml) maxOutputSize then
    if _hZero : offset = 0 then
      if cfg.allowZeroOffset then
        .ok (copyZeros ml out)
      else
        .error .zeroOffset
    else
      if hBound : offset ≤ dict.size + out.size then
        .ok (copyMatchBytes dict offset ml out (by omega) hBound)
      else
        .error .offsetOutOfRange
  else
    .error .outputLimitExceeded

/-! ## Sequence Loop and Block Decoder -/

/-- Check end-of-block rules 2 and 3 (`doc/lz4_Block_format.md` § End of block conditions)
when the final literal-only sequence has been copied.

If at least one match was decoded (`hadMatch = true`) and `cfg.requireEndConditions = true`:
- rule 2: the final literal sequence must contain at least `lastLiterals` (5) bytes;
- rule 3: the last match must have started at least `mfLimit` (12) bytes before block end. -/
def checkEndOfBlock (cfg : DecoderConfig) (hadMatch : Bool)
    (lastMatchStart : Nat) (lastLitLen : Nat) (finalSize : Nat) : DecodeResult Unit :=
  if cfg.requireEndConditions && hadMatch then
    if lastLitLen < lastLiterals then
      .error .invalidEndOfBlock
    else if finalSize - lastMatchStart < mfLimit then
      .error .invalidEndOfBlock
    else
      .ok ()
  else
    .ok ()

/-- Decode the sequence stream starting at `ip` into `out`.

Terminates because every sequence consumes at least 1 byte (its `token`). -/
def decodeSequences (cfg : DecoderConfig) (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) (ip : Nat) (out : Array UInt8)
    (hadMatch : Bool) (lastMatchStart : Nat) : DecodeResult (Array UInt8) :=
  if hTok : ip < input.size then
    let token := (input[ip]'hTok).toNat
    let ip1 := ip + 1
    match hLL : decodeFieldLen input ip1 (token >>> mlBits) 0 with
    | .error e => .error e
    | .ok (ll, ip2) =>
      if hLitIn : ip2 + ll ≤ input.size then
        if withinLimit (out.size + ll) maxOutputSize then
          let out1 := copyLiterals input ip2 ll out hLitIn
          let ip3 := ip2 + ll
          if ip3 == input.size then
            -- Last sequence: literals only, no offset field, low nibble of token ignored
            -- (`doc/lz4_Block_format.md` § End of block conditions, rule 1).
            match checkEndOfBlock cfg hadMatch lastMatchStart ll out1.size with
            | .error e => .error e
            | .ok () => .ok out1
          else
            -- Non-final sequence: decode 16-bit LE offset and match length.
            if hOffIn : ip3 + 2 ≤ input.size then
              let offset := readLE16 input ip3 hOffIn
              let ip4 := ip3 + 2
              match hML : decodeFieldLen input ip4 (token &&& mlMask) minMatch with
              | .error e => .error e
              | .ok (ml, ip5) =>
                have _ := decodeFieldLen_ip_le hLL
                have _ := decodeFieldLen_ip_le hML
                -- Read `out1.size` before moving `out1` into `execMatch` so Lean keeps RC = 1.
                let matchStart := out1.size
                match execMatch cfg dict maxOutputSize offset ml out1 with
                | .error e => .error e
                | .ok out2 =>
                  decodeSequences cfg dict maxOutputSize input ip5 out2 true matchStart
            else
              .error .truncatedInput
        else
          .error .outputLimitExceeded
      else
        .error .truncatedInput
  else
    .error .truncatedInput
termination_by input.size - ip

/-- Top-level LZ4 block decoder (`doc/lz4_Block_format.md`).

Decodes compressed block `input` with optional history `dict` (at most the last
65535 bytes are reachable, as proven in `Theorems.decodeBlock_dict_window`).
`maxOutputSize = none` specifies the unbounded block format (still bounded by
`255 * input.size`); `maxOutputSize = some cap` models a bounded decoder with
destination capacity `cap` (e.g. `LZ4_decompress_safe`). -/
def decodeBlock (cfg : DecoderConfig) (dict : ByteArray) (maxOutputSize : Option Nat)
    (input : ByteArray) : DecodeResult (Array UInt8) :=
  if input.size == 0 then
    .error .emptyInput
  else
    decodeSequences cfg dict maxOutputSize input 0 #[] false 0

/-- Convenience wrapper for the normative strict block decoder with no dictionary. -/
def decodeBlockStrict (maxOutputSize : Option Nat) (input : ByteArray) : DecodeResult (Array UInt8) :=
  decodeBlock strictestConfig ByteArray.empty maxOutputSize input

/-- Convenience wrapper for the loosest block decoder with no dictionary. -/
def decodeBlockLoose (maxOutputSize : Option Nat) (input : ByteArray) : DecodeResult (Array UInt8) :=
  decodeBlock loosestConfig ByteArray.empty maxOutputSize input

/-! ## Partial Block Decoding (`LZ4_decompress_safe_partial`) -/

/-- Execute one match copy of `copyML` bytes for partial decoding (no capacity
check needed because the caller clamps `copyML ≤ target - out.size`). -/
def execMatchPartial (cfg : DecoderConfig) (dict : ByteArray)
    (offset : Nat) (copyML : Nat) (out : Array UInt8) : DecodeResult (Array UInt8) :=
  if _hZero : offset = 0 then
    if cfg.allowZeroOffset then
      .ok (copyZeros copyML out)
    else
      .error .zeroOffset
  else
    if hBound : offset ≤ dict.size + out.size then
      .ok (copyMatchBytes dict offset copyML out (by omega) hBound)
    else
      .error .offsetOutOfRange

/-- Permissive partial sequence loop: decodes sequences until either `target`
output bytes have been produced or the input ends (`≤ 2` bytes left after
literals, matching `LZ4_decompress_safe_partial` in `lib/lz4.c`).

Terminates because every recursive step advances `ip` by at least 3 bytes
(token + 2-byte offset). -/
def decodeSequencesPartial (cfg : DecoderConfig) (dict : ByteArray) (target : Nat)
    (input : ByteArray) (ip : Nat) (out : Array UInt8) : DecodeResult (Array UInt8) :=
  if hTok : ip < input.size then
    let token := (input[ip]'hTok).toNat
    let ip1 := ip + 1
    match hLL : decodeFieldLen input ip1 (token >>> mlBits) 0 with
    | .error e => .error e
    | .ok (ll, ip2) =>
      let copyLen := min ll (min (input.size - ip2) (target - out.size))
      have hLitIn : ip2 + copyLen ≤ input.size := by
        have h1 : ip1 ≤ ip2 := decodeFieldLen_ip_le hLL
        have h2 : ip2 ≤ input.size := by
          unfold decodeFieldLen at hLL
          split at hLL
          · exact (readVarLen_ip_bounds hLL).2
          · cases hLL; omega
        omega
      let out1 := copyLiterals input ip2 copyLen out hLitIn
      let ip3 := ip2 + copyLen
      if out1.size == target then
        .ok out1
      else if hTail : input.size - ip3 ≤ 2 then
        .ok out1
      else
        have hOffIn : ip3 + 2 ≤ input.size := by omega
        let offset := readLE16 input ip3 hOffIn
        let ip4 := ip3 + 2
        match hML : decodeFieldLen input ip4 (token &&& mlMask) minMatch with
        | .error e => .error e
        | .ok (ml, ip5) =>
          have _ := decodeFieldLen_ip_le hLL
          have _ := decodeFieldLen_ip_le hML
          let copyML := min ml (target - out1.size)
          match execMatchPartial cfg dict offset copyML out1 with
          | .error e => .error e
          | .ok out2 =>
            if out2.size == target then
              .ok out2
            else
              decodeSequencesPartial cfg dict target input ip5 out2
  else
    .error .truncatedInput
termination_by input.size - ip

/-- Top-level partial LZ4 block decoder (`LZ4_decompress_safe_partial`).

Produces at most `target` decoded bytes (`min targetOutputSize dstCapacity`).
- When `cfg.requireEndConditions = true` (normative, e.g. `strictestConfig`):
  validates the entire compressed block via `decodeBlock cfg dict none input`
  and returns its decoded prefix of length `min target fullOut.size`.
- When `cfg.requireEndConditions = false` (permissive upper bound, e.g.
  `loosestConfig`): stops as soon as `target` bytes are produced (including
  returning `#[]` immediately when `target = 0`) or input ends after literals,
  bounding what `LZ4_decompress_safe_partial` in `lib/lz4.c` may accept. -/
def decodeBlockPartial (cfg : DecoderConfig) (dict : ByteArray) (target : Nat)
    (input : ByteArray) : DecodeResult (Array UInt8) :=
  if cfg.requireEndConditions then
    match decodeBlock cfg dict none input with
    | .error e => .error e
    | .ok out => .ok (out.extract 0 (min target out.size))
  else if target == 0 then
    .ok #[]
  else if input.size == 0 then
    .error .emptyInput
  else
    decodeSequencesPartial cfg dict target input 0 #[]

end Lz4
