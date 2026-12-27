/-
# Unit tests for `Lz4.Block`

Covers normative examples from `doc/lz4_Block_format.md`, overlapping matches,
dictionary matches, zero-offset behavior, end-of-block rules, bounded vs.
unbounded decoding, and error cases.
-/

import Lz4.Block

open Lz4

private def eqResult [BEq α] : DecodeResult α → DecodeResult α → Bool
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

-- Empty input is rejected; `[0x00]` decodes to empty output.
#guard eqResult (decodeBlockStrict (some 0) (ByteArray.mk #[])) (.error .emptyInput)
#guard eqResult (decodeBlockStrict none (ByteArray.mk #[])) (.error .emptyInput)
#guard eqResult (decodeBlockStrict (some 0) (ByteArray.mk #[0x00])) (.ok #[])
#guard eqResult (decodeBlockStrict none (ByteArray.mk #[0x00])) (.ok #[])

-- Low nibble of the last token is ignored (`doc/lz4_Block_format.md` rule 1).
#guard eqResult (decodeBlockStrict none (ByteArray.mk #[0x0F])) (.ok #[])
#guard eqResult (decodeBlockStrict none (ByteArray.mk #[0x3F, 65, 66, 67])) (.ok #[65, 66, 67])

-- Blocks smaller than 5 bytes with a single literal-only sequence are valid (rule 2 special).
#guard eqResult (decodeBlockStrict (some 4) (ByteArray.mk #[0x40, 1, 2, 3, 4])) (.ok #[1, 2, 3, 4])

-- Variable-length encoding examples from `doc/lz4_Block_format.md`:
-- Example 1: literal length 48 = [15, 33]
#guard eqResult (readVarLen (ByteArray.mk #[33]) 0 15) (.ok (48, 1))
-- Example 2: literal length 280 = [15, 255, 10]
#guard eqResult (readVarLen (ByteArray.mk #[255, 10]) 0 15) (.ok (280, 2))
-- Example 3: literal length 15 = [15, 0]
#guard eqResult (readVarLen (ByteArray.mk #[0]) 0 15) (.ok (15, 1))

-- Overlapping match (RLE with offset = 1, ml = 8):
-- Seq 1: 1 literal 'A' (65), offset = 1, ml = 8 (token = 0x14 -> ll=1, ml=4+4=8)
-- Seq 2: 5 literals 'B','C','D','E','F' (token = 0x50)
-- Total output: 1 + 8 + 5 = 14 bytes; last match starts at 1, 14 - 1 = 13 >= 12.
def rleBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x01, 0x00, 0x50, 66, 67, 68, 69, 70]

#guard eqResult (decodeBlockStrict none rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 69, 70])

-- Exact output capacity succeeds; capacity - 1 fails with `outputLimitExceeded`.
#guard eqResult (decodeBlockStrict (some 14) rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 69, 70])
#guard eqResult (decodeBlockStrict (some 13) rleBlock) (.error .outputLimitExceeded)

-- Match starting in external dictionary and crossing into output:
-- dict = [10, 20, 30], Seq 1: 1 literal [40], offset = 3 (starts at dict[1]=20), ml = 7 (20,30,40,20,30,40,20)
-- Seq 2: 5 literals [1, 2, 3, 4, 5]. Total output = 1 + 7 + 5 = 13; last match starts at 1, 13 - 1 = 12 >= 12.
def dictCrossBlock : ByteArray :=
  ByteArray.mk #[0x13, 40, 0x03, 0x00, 0x50, 1, 2, 3, 4, 5]

#guard eqResult (decodeBlock strictestConfig (ByteArray.mk #[10, 20, 30]) (some 64) dictCrossBlock)
  (.ok #[40, 20, 30, 40, 20, 30, 40, 20, 1, 2, 3, 4, 5])

-- Zero offset: rejected by `strictestConfig`, zero-filled by `loosestConfig`.
def zeroOffsetBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x00, 0x00, 0x50, 66, 67, 68, 69, 70]

#guard eqResult (decodeBlockStrict (some 64) zeroOffsetBlock) (.error .zeroOffset)
#guard eqResult (decodeBlockLoose (some 64) zeroOffsetBlock)
  (.ok #[65, 0, 0, 0, 0, 0, 0, 0, 0, 66, 67, 68, 69, 70])

-- End-of-block rule 2 violation: only 4 trailing literals after a match.
def shortTailBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x01, 0x00, 0x40, 66, 67, 68, 69]

#guard eqResult (decodeBlockStrict (some 64) shortTailBlock) (.error .invalidEndOfBlock)
#guard eqResult (decodeBlockLoose (some 64) shortTailBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 69])

-- End-of-block rule 3 violation: 5 trailing literals, but last match is only 4 bytes (4+5=9 < 12).
def closeMatchBlock : ByteArray :=
  ByteArray.mk #[0x10, 65, 0x01, 0x00, 0x50, 66, 67, 68, 69, 70]

#guard eqResult (decodeBlockStrict (some 64) closeMatchBlock) (.error .invalidEndOfBlock)
#guard eqResult (decodeBlockLoose (some 64) closeMatchBlock)
  (.ok #[65, 65, 65, 65, 65, 66, 67, 68, 69, 70])

-- Offset out of range (no dictionary, 1 literal written, offset = 2).
def badOffsetBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x02, 0x00, 0x50, 66, 67, 68, 69, 70]

#guard eqResult (decodeBlockStrict (some 64) badOffsetBlock) (.error .offsetOutOfRange)
#guard eqResult (decodeBlockLoose (some 64) badOffsetBlock) (.error .offsetOutOfRange)

-- Block ending directly after a match (missing final literal-only sequence) is always rejected.
def noFinalSeqBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x01, 0x00]

#guard eqResult (decodeBlockStrict (some 64) noFinalSeqBlock) (.error .truncatedInput)
#guard eqResult (decodeBlockLoose (some 64) noFinalSeqBlock) (.error .truncatedInput)

-- Truncated 1-byte offset is always rejected.
#guard eqResult (decodeBlockLoose none (ByteArray.mk #[0x10, 65, 0x01])) (.error .truncatedInput)

-- Partial decoding tests (`decodeBlockPartial`):
-- Target = 0: strict still validates the block, loose returns `#[]` immediately.
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 0 rleBlock) (.ok #[])
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 0 (ByteArray.mk #[])) (.error .emptyInput)
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 0 (ByteArray.mk #[])) (.ok #[])

-- Partial decoding of a valid block returns the exact prefix for every target (literal, mid-match, tail, > full).
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 1 rleBlock) (.ok #[65])
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 1 rleBlock) (.ok #[65])
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 5 rleBlock) (.ok #[65, 65, 65, 65, 65])
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 5 rleBlock) (.ok #[65, 65, 65, 65, 65])
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 11 rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67])
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 11 rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67])
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 64 rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 69, 70])
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 64 rleBlock)
  (.ok #[65, 65, 65, 65, 65, 65, 65, 65, 65, 66, 67, 68, 69, 70])

-- Partial decoding with dictionary crossing into output:
#guard eqResult (decodeBlockPartial strictestConfig (ByteArray.mk #[10, 20, 30]) 6 dictCrossBlock)
  (.ok #[40, 20, 30, 40, 20, 30])
#guard eqResult (decodeBlockPartial loosestConfig (ByteArray.mk #[10, 20, 30]) 6 dictCrossBlock)
  (.ok #[40, 20, 30, 40, 20, 30])

-- Block ending right after a 2-byte offset (`input.size - ip3 == 2 <= 2`):
-- strict rejects; loose stops after the literals (matching `lib/lz4.c` partial break).
#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 5 noFinalSeqBlock) (.error .truncatedInput)
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 5 noFinalSeqBlock) (.ok #[65])

-- Truncated block with a dangling token `0xF0` after a match:
-- strict rejects; loose accepts when `target = 5` is reached during the match, and rejects at `target = 10`.
def truncAfterMatchBlock : ByteArray :=
  ByteArray.mk #[0x14, 65, 0x01, 0x00, 0xF0]

#guard eqResult (decodeBlockPartial strictestConfig ByteArray.empty 5 truncAfterMatchBlock) (.error .truncatedInput)
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 5 truncAfterMatchBlock) (.ok #[65, 65, 65, 65, 65])
#guard eqResult (decodeBlockPartial loosestConfig ByteArray.empty 10 truncAfterMatchBlock) (.error .truncatedInput)
