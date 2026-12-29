# Verified LZ4 Block Format (Lean 4 specification)

An executable, human-readable Lean 4 specification of the LZ4 Block Format
(`doc/lz4_Block_format.md`), with machine-checked theorems about the
parameterized decoder, an automated axiom gate, and differential tests
against the C reference implementation in `lib/lz4.c` / `lib/lz4hc.c`.

## Design

The specification is a total, terminating, functional block decoder
(`Lz4.decodeBlock`) written in Lean 4 core (no Mathlib dependency).
Every array access is statically bounds-checked via proofs erased at
compilation.

Where permissive conformant decoders (including `LZ4_decompress_safe` in
`lib/lz4.c`) relax strict format rules — specifically zero-filling on
`offset = 0` and relaxing the 5-byte / 12-byte end-of-block margins — the
specification is parameterized by `DecoderConfig` ordered from
`strictestConfig` to `loosestConfig` (`DecoderConfigLe`), rather than
silently matching only one side.

`spec/Theorems.lean` states the human-reviewed contract:
- Monotonicity in `DecoderConfig` (`strictest_accepts_all`,
  `loosest_rejects_all`, `rejects_match_strictest`) and output uniqueness
  across all accepting configurations (`accepting_configs_same_output`).
- Exact equivalence between bounded (`some cap`) and unbounded (`none`)
  decoding (`decodeBlock_bounded_iff`), plus the universal `255×`
  expansion bound (`decodeBlock_expansion_bound`).
- 65535-byte dictionary window invariance (`decodeBlock_dict_window`,
  `decodeBlockPartial_dict_window`).
- Boundary cases (`decodeBlock_empty_input_rejects`,
  `decodeBlock_empty_block_ok`, `decodeBlockPartial_zero_loose`).
- Partial decoding (`decodeBlockPartial`, modeling `LZ4_decompress_safe_partial`):
  exact prefix agreement with full decoding (`decodeBlockPartial_of_full_strict`),
  monotonicity (`partial_strictest_accepts_all`, `partial_loosest_rejects_all`),
  output uniqueness (`accepting_partial_configs_same_output`), and output size
  bound (`decodeBlockPartial_size_le`).

This proves properties of the Lean specification and tests it
differentially against `lib/lz4.c`. The differential harness enforces a
two-sided sandwich invariant (`strictestConfig ⊆ C ⊆ loosestConfig`) across
`noDict`, external dictionary (`usingExtDict`), and contiguous prefix
(`withPrefix64k`) paths:
- If `strictestConfig` accepts, `lib/lz4.c` must accept with identical bytes.
- If `loosestConfig` rejects, `lib/lz4.c` must reject.
- In the permissive zone between the two, `lib/lz4.c` may accept or reject;
  if it accepts, its output bytes must match `loosestConfig`.

### Formal C decoder proof (`proof/`)

In addition to differential testing, `proof/` contains a machine-checked
[ProofCert](https://github.com/facebookresearch/proofcert) verification of the
real C decoder in `lib/lz4.c` (against CompCert 3.17's formal `Csem` semantics
ported to Lean 4), covering **all inputs including malicious ones**:
- All 13 low-level decoder helpers (`LZ4_isLittleEndian`, `LZ4_read16`,
  `LZ4_readLE16`, `read_variable_length`, `LZ4_wildCopy8/32/64`, `LZ4_copy8`,
  `LZ4_copy18`, `LZ4_memcpy_using_offset_base`, `LZ4_memcpy_using_offset`,
  `LZ4_copyMatchExact`, `LZ4_copyExtDictMatch`).
- End-to-end memory safety (no undefined behavior), strict memory framing, and
  functional correctness of `LZ4_decompress_safe_withPrefix64k`,
  `LZ4_decompress_safe_partial_withPrefix64k`, and the non-obsolete public
  decoder APIs (`LZ4_decoderRingBufferSize`, `LZ4_setStreamDecode`,
  `LZ4_decompress_safe_usingDict`, `LZ4_decompress_safe_partial_usingDict`,
  and `LZ4_decompress_safe_continue` on contiguous `>= 64 KiB - 1` prefixes
  and error paths).
- `proof/Lz4Proof/SpecBridge.lean` formally proves equivalence between the
  relational proof spec (`BlockSpec.lean`) and the public executable spec
  `Lz4.decodeBlock` / `Lz4.decodeBlockPartial` (`spec/Lz4/Block.lean`) under
  `loosestConfig`, yielding end-to-end theorems stated directly against
  `spec/Lz4/Block.lean`.
- Compressor building blocks and stream initialization (`proof/Lz4Proof/Compress/`):
  `LZ4_compressBound`, `LZ4_sizeofState`, `LZ4_clampAcceleration`,
  `LZ4_largeInputTableType`, `LZ4_outputMayWrap`, `LZ4_dictInputMayWrap`,
  `LZ4_hash4`/`LZ4_hash5` (with strict hash-table index bounds `< 4096` / `< 8192`),
  bit-exact `LZ4_NbCommonBytes`, `LZ4_read32`/`LZ4_read_ARCH`,
  `LZ4_write16`/`LZ4_writeLE16`/`LZ4_write32`, `LZ4_putIndexOnHash`/
  `LZ4_getIndexOnHash`/`LZ4_clearHash`, `LZ4_resetStream`, `LZ4_prepareTable`,
  and `LZ4_resetStream_fast`.
- `proof/Lz4Proof/Audit.lean` audits all 62 theorems under
  `#assert_standard_axioms` (`propext`, `Classical.choice`, `Quot.sound` only,
  `0 sorry`), replayed by `leanchecker`.

**Scope limitation:** `noDict` (`LZ4_decompress_safe` / `dictSize == 0` /
small prefixes `< 64 KiB - 1`) and `usingExtDict` (non-contiguous external
dictionaries) are not yet formally certified in ProofCert because their hot
paths compute `op - offset` before bounds checking, which is outside CompCert
C11's strict pointer provenance model.  They remain covered by the differential
test suite and sanitizers.

## Using `Lz4Decoder` as a reference validator

By default, `Lz4Decoder` runs with `strictestConfig` (the normative rules of
`doc/lz4_Block_format.md`), so third-party LZ4 Block encoders and decoders can
use it as an independent conformance validator:

```sh
# Validate a compressed block against the strict format specification
spec/.lake/build/bin/Lz4Decoder --check block.lz4b

# Validate and decode with an explicit capacity bound and/or dictionary prefix
spec/.lake/build/bin/Lz4Decoder block.lz4b decoded.bin --max-out 65536 --dict dict.bin

# Partially decode up to the first 1024 bytes of a valid block
spec/.lake/build/bin/Lz4Decoder block.lz4b prefix.bin --target 1024
```

Exit codes: `0` valid/decoded, `1` rejected (reason printed to stderr),
`2` CLI or I/O error. Pass `--loose` to check against `loosestConfig` instead.

## Layout

| Path | Contents |
| --- | --- |
| `spec/Lz4/Basic.lean` | Normative constants, `DecodeError`, `DecoderConfig`, `DecoderConfigLe`, `readLE16` |
| `spec/Lz4/Block.lean` | Total, executable block decoder (`readVarLen`, `copyLiterals`, `copyMatchBytes`, `decodeBlock`) |
| `spec/Lz4/Proofs/` | Machine-checked proofs (`Monotonicity.lean`, `Properties.lean`, `Partial.lean`) |
| `spec/Theorems.lean` | Human-reviewed theorem statements (the contract) |
| `spec/Tests/` | Unit tests (`BasicTest.lean`, `BlockTest.lean`) |
| `spec/Lz4Decoder.lean` | Optimized (`-O3`) CLI executable for differential testing |
| `tools/lz4_block_ref.c` | Minimal C90 driver calling `lib/lz4.c` and `lib/lz4hc.c` directly |
| `scripts/check_axioms.*` | Proof gate: kernel check + theorem discovery + `#print axioms` + source scan |
| `scripts/run_*_tests.sh` | Unit and differential test suites |
| `proof/` | ProofCert formal verification of `lib/lz4.c` (`noDict`, `withSmallPrefix`, and `withPrefix64k`, full & partial) bridged to `spec/Lz4/Block.lean` |
| `Makefile` | `make` builds `Lz4Decoder`; `make test` runs spec gates & differential tests; `make test-c-proof` runs the C proof |

## Dependencies

* Lean toolchain `leanprover/lean4:v4.35.0` with `lake` (pinned in
  `spec/lean-toolchain`; Lean core only, no external Lake packages).
* `bash`, `python3` (standard library only), `make`, and a C90 compiler.
* For `make test-c-proof` only: `git` and Rust (`cargo`) to build ProofCert's
  `csyntax2sexp-rs` exporter (from `facebookresearch/proofcert`).

## Building and testing

```sh
make            # builds spec/.lake/build/bin/Lz4Decoder
make test       # builds C reference tools + proof gate + unit tests + differential tests
make test-proofs
make test-unit
make test-differential
make test-c-proof   # extracts lib/lz4.c and checks all 78 ProofCert theorems + leanchecker
```

Override toolchain paths if needed:

```sh
make test LAKE=/path/to/lake LEAN=/path/to/lean
```

## Updating the C proof after modifying `lib/lz4.c`

Pull requests that modify the block decoder in `lib/lz4.c` must keep both
`make -C contrib/verified test` and `make -C contrib/verified test-c-proof`
green before merging. Using LLMs or coding agents to update proofs under
`proof/` is welcome (with disclosure per [AI_POLICY.md](../../AI_POLICY.md)),
since `lake build` and `leanchecker` mechanically verify every proof step.

### Non-negotiable contract (audited during review)

When updating `proof/` for a `lib/lz4.c` change, **do not weaken**:

* `spec/Lz4/*` and `spec/Theorems.lean` (these specify the LZ4 Block Format,
  not the C implementation).
* Public theorem statements and axiom audits in `proof/Lz4Proof/Audit.lean`,
  `proof/Lz4Proof/SpecBridge.lean`, and `proof/Lz4Proof/BlockSpec.lean`.
* `proof/scripts/extract_lz4.py` (must extract the real `Decompression functions`
  section of `lib/lz4.c` byte-for-byte, without modifying `lib/lz4.c`).
* Proof gates: `lake build` (`-DwarningAsError=true`), `leanchecker Lz4Proof.Audit`,
  and `check_nosorry.py` (0 `sorry`, standard Lean axioms only).

### Practical workflow

1. Run `make -C contrib/verified proof-extract` to regenerate the CompCert AST
   in `proof/Lz4Proof/Program/Lz4Src.lean` from the modified `lib/lz4.c`.
2. Run `make -C contrib/verified test-c-proof` to see which Lean modules fail.
   Typical mapping between `lib/lz4.c` and `proof/Lz4Proof/`:
   * Local variable additions/reordering in `LZ4_decompress_generic`:
     `Decompress{64k,NoDict}/State.lean` (frame slot count and indices) and
     `Decompress{64k,NoDict}/Safe{Match,Loop,Decode}.lean`.
   * Fast-loop (`LZ4_FAST_DEC_LOOP`) changes: `Decompress{64k,NoDict}/FastLoop.lean`
     and `Decompress{64k,NoDict}/Entry.lean`.
   * Safe-loop changes: `Decompress{64k,NoDict}/Safe{Match,Loop,Decode}.lean`.
   * Decoder helpers: `ReadLE16.lean`, `ReadVarLen.lean`, `WildCopy.lean`,
     `MemcpyUsingOffset.lean`, `CopyMatchExact.lean`, `CopyExtDictMatch.lean`.
3. Inspect the generated `proof/Lz4Proof/Program/Lz4Src.lean` to match exact
   variable IDs, types, and statement structure.
4. Run both `make -C contrib/verified test` and `make -C contrib/verified test-c-proof`
   until everything passes cleanly.
