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

It does **not** yet formally certify that `lib/lz4.c` matches this
specification; that certification is a separate future step, and
`scripts/check_axioms.*` is designed to be reused as its axiom gate.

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
| `Makefile` | `make` builds `Lz4Decoder`; `make test` runs all gates and tests |

## Dependencies

* Lean toolchain `leanprover/lean4:v4.35.0` with `lake` (pinned in
  `spec/lean-toolchain`; Lean core only, no external Lake packages).
* `bash`, `python3` (standard library only), `make`, and a C90 compiler.

## Building and testing

```sh
make            # builds spec/.lake/build/bin/Lz4Decoder
make test       # builds C reference tools + proof gate + unit tests + differential tests
make test-proofs
make test-unit
make test-differential
```

Override toolchain paths if needed:

```sh
make test LAKE=/path/to/lake LEAN=/path/to/lean
```
