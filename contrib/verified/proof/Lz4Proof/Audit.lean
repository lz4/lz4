import Lz4Proof.CopyMatchExact
import Lz4Proof.CopyExtDictMatch
import Lz4Proof.ReadVarLen
import Lz4Proof.ReadLE16
import Lz4Proof.WildCopy
import Lz4Proof.MemcpyUsingOffset
import Lz4Proof.Decompress64k.Entry
import Lz4Proof.DecompressNoDict.Entry
import Lz4Proof.PublicAPIs
import Lz4Proof.PublicAPIsNoDict
import Lz4Proof.SpecBridge
import Lz4Proof.Compress.Scalar
import Lz4Proof.Compress.MemOps
import Lz4Proof.Compress.HashTable

/-!
# Audit of verified LZ4 block decoder and compressor theorems

Fails the build if any verified theorem depends on an axiom outside the three standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), including `sorryAx`.
-/

open Lean Elab Command

/-- Fails if one of the theorems depends on a non-standard axiom. -/
elab "#assert_standard_axioms " theorems:ident+ : command => do
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in theorems do
    let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo theoremName)
    for a in ← liftCoreM (collectAxioms name) do
      unless standard.contains a do
        throwError "'{name}' depends on the axiom '{a}', which is not a standard axiom"

open Lz4Proof in
#assert_standard_axioms
  LZ4_copyMatchExact_ok
  LZ4_copyExtDictMatch_ok
  read_variable_length_ok
  LZ4_isLittleEndian_ok
  LZ4_read16_ok
  LZ4_readLE16_ok
  LZ4_wildCopy8_disjoint_ok
  LZ4_wildCopy8_overlap_ok
  LZ4_wildCopy16_disjoint_ok
  LZ4_wildCopy16_overlap_ok
  LZ4_wildCopy32_disjoint_ok
  LZ4_wildCopy32_overlap_ok
  LZ4_wildCopy64_disjoint_ok
  LZ4_wildCopy64_overlap_ok
  LZ4_copy18_disjoint_ok
  LZ4_copy18_overlap_ok
  LZ4_write32_ok
  LZ4_memcpy_using_offset_base_ok
  LZ4_memcpy_using_offset_base_zero_ok
  LZ4_memcpy_using_offset_ok
  LZ4_memcpy_using_offset_zero_ok
  Decompress64k.LZ4_copyMatchFast_ok
  Decompress64k.LZ4_decompress_copyMatchSafe_ok
  Decompress64k.LZ4_decompress_fastloop_generic_64k_ok
  Decompress64k.LZ4_decompress_generic_64k_ok
  Decompress64k.LZ4_decompress_safe_withPrefix64k_ok
  Decompress64k.LZ4_decompress_safe_partial_withPrefix64k_ok
  DecompressNoDict.LZ4_decompress_fastloop_noDict_ok
  DecompressNoDict.LZ4_decompress_generic_noDict_ok
  DecompressNoDict.LZ4_decompress_safe_ok
  DecompressNoDict.LZ4_decompress_safe_partial_ok
  DecompressNoDict.LZ4_decompress_safe_withSmallPrefix_ok
  DecompressNoDict.LZ4_decompress_safe_partial_withSmallPrefix_ok
  LZ4_decoderRingBufferSize_ok
  LZ4_decompress_safe_usingDict_ok
  LZ4_decompress_safe_usingDict_noDict_ok
  LZ4_decompress_safe_partial_usingDict_ok
  LZ4_decompress_safe_partial_usingDict_noDict_ok
  LZ4_setStreamDecode_ok
  LZ4_decompress_safe_continue_ok
  LZ4_decompress_safe_continue_noDict_ok
  lz4DecodesBlock_iff_decodeBlock_loose
  lz4DecodesBlock_implies_decodeBlock_bounded_loose
  lz4DecodesPartialBlock_implies_decodeBlockPartial_loose
  LZ4_decompress_safe_withPrefix64k_ok_spec
  LZ4_decompress_safe_partial_withPrefix64k_ok_spec
  LZ4_decompress_safe_ok_spec
  LZ4_decompress_safe_partial_ok_spec
  LZ4_decompress_safe_withSmallPrefix_ok_spec
  LZ4_decompress_safe_partial_withSmallPrefix_ok_spec
  LZ4_decompress_safe_usingDict_ok_spec
  LZ4_decompress_safe_usingDict_noDict_ok_spec
  LZ4_decompress_safe_partial_usingDict_ok_spec
  LZ4_decompress_safe_partial_usingDict_noDict_ok_spec
  LZ4_decompress_safe_continue_ok_spec
  LZ4_decompress_safe_continue_noDict_ok_spec
  Compress.LZ4_isLittleEndian_ok
  Compress.compressBoundSpecVal_ge_literal_block
  Compress.LZ4_compressBound_ok
  Compress.LZ4_sizeofState_ok
  Compress.LZ4_clampAcceleration_ok
  Compress.LZ4_largeInputTableType_ok
  Compress.LZ4_outputMayWrap_ok
  Compress.LZ4_dictInputMayWrap_ok
  Compress.LZ4_hash4_ok
  Compress.LZ4_hash5_ok
  Compress.LZ4_NbCommonBytes_ok
  Compress.LZ4_read32_ok
  Compress.LZ4_read_ARCH_ok
  Compress.LZ4_write16_ok
  Compress.LZ4_writeLE16_ok
  Compress.LZ4_write32_ok
  Compress.LZ4_putIndexOnHash_ok
  Compress.LZ4_getIndexOnHash_ok
  Compress.LZ4_clearHash_ok
  Compress.LZ4_resetStream_ok
  Compress.LZ4_prepareTable_ok
  Compress.LZ4_resetStream_fast_ok
