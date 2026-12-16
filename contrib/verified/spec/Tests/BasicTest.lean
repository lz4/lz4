/-
# Unit tests for `Lz4.Basic`
-/

import Lz4.Basic

open Lz4

-- Little-endian 16-bit decoding
example : readLE16 (ByteArray.mk #[0x01, 0x00]) 0 (by decide) = 1 := by decide
example : readLE16 (ByteArray.mk #[0x34, 0x12]) 0 (by decide) = 0x1234 := by decide
example : readLE16 (ByteArray.mk #[0xFF, 0xFF]) 0 (by decide) = 65535 := by decide
example : readLE16 (ByteArray.mk #[0x00, 0x00]) 0 (by decide) = 0 := by decide

-- Normative constants from `doc/lz4_Block_format.md`
example : minMatch = 4 := rfl
example : lastLiterals = 5 := rfl
example : mfLimit = 12 := rfl
example : maxOffset = 65535 := rfl
