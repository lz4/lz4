Programs and scripts for automated testing of LZ4
=======================================================

This directory is organized as follows :
- `unit/` : unit tests, each one autonomous (see `unit/unittest.h` to add tests)
- `fuzz/` : randomized tests of the library (`fuzzer`, `frametest`, `frameMT`)
- `cli/` : tests of the `lz4` command line (`test-lz4-*.sh`)
- `compat/` : ABI, versions, installation, freestanding and build environment checks
- `bench/` : `fullbench` (speed of each lz4 function), `fullbench-compare.sh` (compares two revisions with it)
- `tools/` : `datagen` (synthetic data generator), `checkFrame` (frame properties checker)
- `data/` : sample files

Test programs are built in this directory, by `make <program>`, and run by `make test-<name>` (see `Makefile`).


#### Running tests

- `make test-unittest` : unit tests, built twice : `unittest`, and `unittest-mt` with multi-threading support.
  `./unittest -l` lists them, `./unittest <filter>` runs the tests whose name contains `<filter>`,
  `-s#` changes the seed of their data, `-r` selects a random one, reported at the end.
  `make test-unittest` uses a random seed.
- `make test-lz4-essentials` : main tests of the `lz4` command line
- `make test` : all tests (long)


#### Comparing the dictionary-bounds candidate

`bench/dict-bounds-compare.sh` runs an A/B performance matrix against the fixed
reference revision `be335fe8`. Its default candidate is `34885e57`, which isolates
the uncommon 32-bit address case outside the normal compressor. It never
downloads input data.

```sh
tests/bench/dict-bounds-compare.sh /path/to/local/corpus.tar

# Select particular installed compiler versions and build settings.
COMPILERS="gcc-13 clang-18" DIALECTS="default gnu90 c11" \
  BITS="native 32" ROUNDS=7 CFLAGS="-O3 -march=native" \
  tests/bench/dict-bounds-compare.sh /path/to/local/corpus.tar

# Shorter, targeted comparison of the previously sensitive cases.
COMPILERS="gcc clang" BITS=32 BLOCKS="4 7" \
  FUNCS="c1 c8 c9 c13 c14 c15" DICT_CASES="5 9 13" \
  PASSES=1 ROUNDS=3 DICT_BYTES=67108864 \
  tests/bench/dict-bounds-compare.sh /path/to/local/corpus.tar
```

Run from the repository root. Without a file argument, it uses `lib/lz4frame.c`
as a small smoke-test input; that does not replace a representative corpus.
The default compiler list is `cc gcc clang`, with identical compiler aliases
deduplicated. An explicit `COMPILERS` list is always used as written. Each entry
is one executable name or path, without command-line arguments. `gnu90` exercises
the library's older-C inlining behavior while still compiling the fullbench
driver. The default matrix uses the native ABI and, when available, `-m32`.
Unsupported toolchains/ABIs are reported as `SKIP`; project build and benchmark
failures are reported as `ERROR` and give the script a nonzero exit status.

The script builds both revisions with the project's Makefiles, including their
normal compiler-dependent branch-alignment options. The same benchmark sources
are supplied to both revisions, including the corrected `fullbench` speed display
for incompressible inputs. `fullbench` covers ordinary
compression, several accelerations, streaming, external dictionaries, frames and
a decompression control, at block sizes 64 KB, 256 KB and 4 MB. The same portable
`dictbench.c` is supplied to both revisions for the loaded/attached-dictionary
cases. `dictbench --list` describes those cases; it validates round trips and
reports compressed-output fingerprints.

Results are kept under `tests/.dict-bounds-bench/run.*/`: compiler and machine
details, input hash, exact revisions, build commands, `measurements.tsv`,
`status.tsv`, and a combined `summary.tsv`. The default console output is compact.
Use `VERBOSE=1` to print every case and retain successful per-invocation logs;
failed invocations are always logged. Runs alternate A/B
order. The summary reports medians and min-to-max spread, never an average across
unrelated workloads. Losses beyond `REGRESSION_PCT` (default 1%) are marked
`REGRESSION` when the observed speed ranges do not overlap, otherwise `CHECK_NOISE`
(`MORE_ROUNDS` when fewer than three rounds were requested).
These are prompts for further measurement, not an automatic merge decision.

`perf` counters are optional (`PERF_MODE=off` disables them). With counters, the
script subtracts a one-pass run from a `PASSES+1` run to remove initialization;
without counters it runs exactly `PASSES`. `CORE=none` disables CPU pinning.
`PASSES` overrides the normal fixed effort, while `DICT_BYTES` sets
the effort per synthetic case. `REV_A`/`REV_B`, `FUNCS`, `BLOCKS`, `DICT_CASES`,
`MAKE`, `JOBS`, and `BENCH_ROOT` are also configurable; see `--help`.


#### Adding tests

Unit tests of the library go to `unit/`, in the file of the corresponding library source
(`unittest_lz4.c`, `unittest_lz4hc.c`, `unittest_lz4frame.c`, `unittest_lz4frameMT.c` for multi-threaded compression) :
```c
TEST(getBlockSize_64KB)
{
    ASSERT_EQ(LZ4F_getBlockSize(LZ4F_max64KB), 64 KB);
}
```
Tests register themselves, and run in the order of the source.
Each test runs in its own context : buffers from `UT_malloc()` and `UT_sample()` are released at the end of the test,
even when it fails, and a failed assertion only ends this test.
See `unit/unittest.h` for assertions and helpers, and `unit/lz4frame_helpers.h` for lz4frame.

Tests of the command line go to `cli/` : extend an existing script, or create `cli/test-lz4-<name>.sh`,
with a `test-lz4-<name>` target in `Makefile` and an entry in `build/meson/meson/tests/meson.build`.
Scripts run from this directory, and find `lz4` and `datagen` in `PATH`.
Their temporary files start with a prefix unique to the script, itself starting with `tmp`,
and are removed on success.


#### `compat/test-lz4-versions.py` - script for testing lz4 interoperability between versions

This script creates `versionsTest` directory to which lz4 repository is cloned.
Then all tagged (released) versions of lz4 are compiled.
In the following step interoperability between lz4 versions is checked.


#### License

All files in this directory are licensed under GPL-2.0-or-later, unless a file states otherwise.
See [COPYING](data/COPYING) for details.
The text of the license is also included at the top of each source file.
