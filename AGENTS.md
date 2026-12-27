# Notes for coding agents

LZ4 is a lossless compression library (`lib/`, BSD-2) with a command line tool (`programs/`, GPLv2+).
Pull requests target the `dev` branch.

## Layout
- `lib/` : the library : `lz4.c` (block format, fast levels), `lz4hc.c` (high compression levels),
  `lz4frame.c` (frame format), `lz4file.c` (file API), `xxhash.c`
- `programs/` : the `lz4` command line tool
- `tests/` : tests, organized by kind (see `tests/README.md`)
- `doc/` : format specifications and API manuals
- `build/` : cmake, meson and Visual Studio builds ; the reference build is `make`
- `examples/`, `contrib/`, `ossfuzz/`

## Build and test
- `make` : library and `lz4`
- `make -C tests test-unittest` : unit tests (fast)
- `make -C tests test-lz4-essentials` : main tests of the `lz4` command line
- `make -C tests test-fuzzer`, `make -C tests test-frametest` : randomized tests (90 s each)
- `make test` : all tests (long)
- sanitizers : `make usan`, or `CFLAGS=-fsanitize=address LDFLAGS=-fsanitize=address make -C tests test-unittest`
- formal verification (`lib/lz4.c` block decoder) : `make -C contrib/verified test` (Lean 4 spec + differential tests)
  and `make -C contrib/verified test-c-proof` (ProofCert C decoder proof + `leanchecker`)

## Adding tests
- Library behavior : add a `TEST()` to `tests/unit/unittest_<file>.c` (`lz4`, `lz4hc`, `lz4frame`,
  `lz4frameMT` for multi-threaded compression) : it registers itself (see `tests/unit/unittest.h`).
- Command line behavior : extend a script of `tests/cli/`, or add `tests/cli/test-lz4-<name>.sh`,
  with its target in `tests/Makefile` and its entry in `build/meson/meson/tests/meson.build`.
- A test must succeed for any seed (`make test-unittest` uses a random one) : checks depending on content
  (ratio, matches found, effect of a parameter) use `UT_fixedSample()` / `UT_fixedNoise()`, not `UT_sample()` / `UT_noise()`.

## Rules
- `lib/` and `programs/` are C90 (`/* */` comments, declarations at the top of blocks), with `long long`,
  and must also compile as C++ : see `CODING_STYLE`. Tests follow the same declaration rule.
- CI builds with `-Werror` (C90 to C11, C++, 32-bit), and runs tests under sanitizers.
- Speed matters : changes to compression or decompression code must be measured
  (`lz4 -b`, `tests/fullbench`), not estimated. `tests/bench/fullbench-compare.sh` compares two revisions,
  or a revision and the working tree, at fixed effort (instructions, cycles, speed), in 32 and 64-bit.
- Formal verification : changes to the block decoder in `lib/lz4.c` must keep both
  `make -C contrib/verified test` and `make -C contrib/verified test-c-proof` green. Update proofs under
  `contrib/verified/proof/` as needed, without weakening `contrib/verified/spec/`,
  `proof/Lz4Proof/{Audit,SpecBridge,BlockSpec}.lean`, or `proof/scripts/extract_lz4.py`
  (see `contrib/verified/README.md`).
- API contracts : untrusted input data (compressed blocks, frames, CLI files) must always be validated,
  never causing UB or crashes. Caller-supplied C arguments follow documented API contracts :
  functions without an error return (e.g. `LZ4F_compressBound*()`) assume valid arguments (`assert()` in debug
  builds), and passing a `NULL` buffer or dictionary with a positive size is likewise a caller contract
  violation (`assert()`, not a runtime error check on hot paths) — do not add silent fallbacks, defensive
  `NULL` checks for out-of-contract `(NULL, size > 0)` calls, or tests for out-of-contract arguments
  (e.g. uninitialized structs or out-of-range enum values).
- `NEWS` lists significant user-visible changes, not every change : data corruption or memory safety
  in valid usage, major features, API or behavior changes users must act on, large speed or ratio changes.
  Such a change gets its line in the same pull request : short, in the style of previous versions.
  Minor fixes (edge cases, invalid arguments, small speed changes) extend an existing grouped line, or get none.
  Bugs never released get none.

## Deliberate limitations
Not bugs : not to be changed, nor reported.
- `lz4 -d` : a legacy frame (`lz4 -l`) following a frame is not supported (#2166).
- in-place decompression : assumes valid input ; corrupted input may overlap copies (#2192).
