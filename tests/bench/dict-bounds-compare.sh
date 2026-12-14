#!/bin/bash
# Reproducible compiler/ABI matrix for the 32-bit dictionary-bounds candidate.
set -eo pipefail
export LC_ALL=C

usage() {
  echo "usage: $0 [LOCAL_CORPUS_FILE]"
  echo "Defaults to lib/lz4frame.c for a quick, non-representative source-code sample."
  echo "env: COMPILERS='cc gcc clang' (executable names/paths, no arguments)"
  echo "     DIALECTS='default gnu90'; BITS='native 32'; BLOCKS='4 5 7'"
  echo "     REV_A, REV_B; ROUNDS=5; BENCH_BYTES=268435456; PASSES (overrides bytes)"
  echo "     DICT_BYTES=268435456; DICT_CASES=all; FUNCS; JOBS=4"
  echo "     MAKE, CFLAGS, CPPFLAGS, LDFLAGS; CORE=auto|none|N; PERF_MODE=auto|off|required"
  echo "     REGRESSION_PCT=1; VERBOSE=0|1; BENCH_ROOT=tests/.dict-bounds-bench"
  echo "VERBOSE=1 prints all results and retains successful invocation logs."
  echo "No downloads. Requires Bash, GNU make, git, tar, awk and a working C toolchain."
}
die() { echo "$*" >&2; exit 1; }
if [[ ${1-} == --help ]]; then usage; exit 0; fi
(( $# <= 1 )) || { usage >&2; exit 2; }
TOP=$(git -C "$(dirname "$0")/../.." rev-parse --show-toplevel)
F=${1:-"$TOP/lib/lz4frame.c"}
[[ -f $F ]] || die "input not found: $F"
F=$(cd "$(dirname "$F")" && pwd)/$(basename "$F")
fileBytes=$(wc -c <"$F")
(( fileBytes >= 8 )) || die "input must contain at least 8 bytes"
REV_A=${REV_A:-be335fe86737f80050784c7791b562f5fd5a7bd0}
REV_B=${REV_B:-34885e5749b351873e99eaa9e033c367639d4f1a}
REV_A=$(git -C "$TOP" rev-parse --verify "$REV_A^{commit}")
REV_B=$(git -C "$TOP" rev-parse --verify "$REV_B^{commit}")
autoCompilers=0; [[ -z ${COMPILERS+x} ]] && autoCompilers=1
COMPILERS=${COMPILERS:-"cc gcc clang"}
DIALECTS=${DIALECTS:-"default gnu90"}; BITS=${BITS:-"native 32"}
BLOCKS=${BLOCKS:-"4 5 7"}; ROUNDS=${ROUNDS:-5}; JOBS=${JOBS:-4}
VERBOSE=${VERBOSE:-0}
[[ $VERBOSE == 0 || $VERBOSE == 1 ]] || die "VERBOSE must be 0 or 1"
FUNCS=${FUNCS:-"c1 c2 c3 c5 c7 c8 c9 c13 c14 c15 d4"}
BENCH_BYTES=${BENCH_BYTES:-268435456}; DICT_BYTES=${DICT_BYTES:-268435456}
[[ $BENCH_BYTES =~ ^[1-9][0-9]*$ ]] || die "invalid BENCH_BYTES"
if [[ -z ${PASSES+x} ]]; then
  PASSES=$(((BENCH_BYTES+fileBytes-1)/fileBytes))
  (( PASSES >= 3 )) || PASSES=3
fi
[[ $PASSES =~ ^[1-9][0-9]*$ ]] || die "invalid PASSES"
for dialect in $DIALECTS; do
  [[ $dialect == default || $dialect =~ ^(c|gnu)[0-9][a-z0-9]*$ ]] || die "invalid dialect: $dialect"
done
for abi in $BITS; do case $abi in native|32|64) ;; *) die "invalid ABI: $abi";; esac; done
BENCH_ROOT=${BENCH_ROOT:-"$TOP/tests/.dict-bounds-bench"}
mkdir -p "$BENCH_ROOT"
BENCH_ROOT=$(cd "$BENCH_ROOT" && pwd)
RUN=$(mktemp -d "$BENCH_ROOT/run.XXXXXX")
mkdir "$RUN/tmp"
export TMPDIR=$RUN/tmp
{
  date -u
  uname -a
  if command -v lscpu >/dev/null 2>&1; then lscpu
  elif command -v sysctl >/dev/null 2>&1; then sysctl -n machdep.cpu.brand_string 2>/dev/null || true; fi
  echo "A=$REV_A"; echo "B=$REV_B"; echo "FILE=$F BYTES=$fileBytes"
  echo "COMPILERS=$COMPILERS DIALECTS=$DIALECTS BITS=$BITS"
  echo "BLOCKS=$BLOCKS FUNCS=$FUNCS PASSES=$PASSES ROUNDS=$ROUNDS"
  echo "DICT_BYTES=$DICT_BYTES DICT_CASES=${DICT_CASES:-all} VERBOSE=$VERBOSE"
  echo "CFLAGS=${CFLAGS-}"; echo "CPPFLAGS=${CPPFLAGS-}"; echo "LDFLAGS=${LDFLAGS-}"
  echo "JCC_ERRATUM=${JCC_ERRATUM-default}"
} >"$RUN/environment.txt"
STATUS=$RUN/status.tsv; SUMMARY=$RUN/summary.tsv
printf 'compiler\tdialect\tabi\tstatus\tdetail\n' >"$STATUS"
echo "Benchmark run: $RUN"
echo "Reference: $REV_A"
echo "Candidate: $REV_B"
if (( $# == 0 )); then echo "No corpus supplied: source-code sample only. Repeat with representative local data."; fi

seenCompilers=(); seenTargets=()
index=0; completed=0; failed=0
for name in $COMPILERS; do
  compiler=$(command -v "$name" 2>/dev/null || true)
  if [[ -z $compiler ]]; then
    printf '%s\t-\t-\tSKIP\tnot installed\n' "$name" | tee -a "$STATUS"
    continue
  fi
  target=$("$compiler" -dumpmachine 2>/dev/null || echo unknown)
  duplicate=
  if (( autoCompilers )); then
    for ((i=0; i<${#seenCompilers[@]}; i++)); do
      if [[ $target == "${seenTargets[i]}" ]] && cmp -s "$compiler" "${seenCompilers[i]}"; then
        duplicate=${seenCompilers[i]}; break
      fi
    done
  fi
  if [[ -n $duplicate ]]; then
    printf '%s\t-\t-\tSKIP\talias of %s\n' "$name" "$duplicate" | tee -a "$STATUS"
    continue
  fi
  seenCompilers+=("$compiler"); seenTargets+=("$target")
  for dialect in $DIALECTS; do
    flags=${CFLAGS-}
    [[ $dialect == default ]] || flags="$flags -std=$dialect"
    read -r -a cppFlags <<<"${CPPFLAGS-}"
    read -r -a cFlags <<<"$flags"
    read -r -a ldFlags <<<"${LDFLAGS-}"
    for abi in $BITS; do
      index=$((index+1))
      config=$RUN/config-$index
      mkdir "$config"
      archFlags=()
      case $abi in 32) archFlags=(-m32);; 64) archFlags=(-m64);; esac
      {
        echo "name=$name"; echo "compiler=$compiler"; "$compiler" --version
        echo "target=$target dialect=$dialect abi=$abi"
        echo "CFLAGS=$flags"
      } >"$config/compiler.txt"
      # Unsupported compilers/ABIs are skipped here, before building LZ4.
      # Any later project build or test failure is a real error.
      if ! printf '#include <stdio.h>\nint main(void) { printf("%%u\\n", (unsigned)sizeof(void*) * 8); return 0; }\n' \
          | "$compiler" "${archFlags[@]}" -O3 "${cppFlags[@]}" "${cFlags[@]}" \
              -x c - -o "$config/abi-probe" "${ldFlags[@]}" >"$config/probe-build.log" 2>&1; then
        printf '%s\t%s\t%s\tSKIP\ttoolchain/ABI unavailable; config-%s/probe-build.log\n' \
          "$name" "$dialect" "$abi" "$index" | tee -a "$STATUS"
        continue
      fi
      if ! actualBits=$("$config/abi-probe" 2>"$config/probe-run.log") \
         || [[ $actualBits != 32 && $actualBits != 64 ]] \
         || [[ $abi != native && $abi != "$actualBits" ]]; then
        printf '%s\t%s\t%s\tSKIP\tcannot run requested ABI; config-%s\n' \
          "$name" "$dialect" "$abi" "$index" | tee -a "$STATUS"
        continue
      fi
      echo "=== $name / $dialect / $abi ($actualBits-bit) ==="
      if env CC="$compiler" CFLAGS="$flags" BITS="$abi" BLOCKS="$BLOCKS" \
          FUNCS="$FUNCS" PASSES="$PASSES" ROUNDS="$ROUNDS" JOBS="$JOBS" \
          RUN_DIR="$config" FULLBENCH_SOURCE="$TOP/tests/bench/fullbench.c" \
          DICTBENCH_SOURCE="$TOP/tests/bench/dictbench.c" \
          DICT_BYTES="$DICT_BYTES" CHECK_OUTPUT=1 VERBOSE="$VERBOSE" \
          bash "$TOP/tests/bench/fullbench-compare.sh" "$F" "$REV_A" "$REV_B" \
          2>&1 | tee "$config/run.log"; then
        completed=$((completed+1))
        printf '%s\t%s\t%s\tOK\tconfig-%s\n' "$name" "$dialect" "$abi" "$index" >>"$STATUS"
        if [[ ! -s $SUMMARY ]]; then
          printf 'compiler\tdialect\t' >"$SUMMARY"
          head -n 1 "$config/summary.tsv" >>"$SUMMARY"
        fi
        awk -v compiler="$name" -v dialect="$dialect" 'BEGIN {OFS="\t"} NR>1 {print compiler,dialect,$0}' \
          "$config/summary.tsv" >>"$SUMMARY"
      else
        failed=$((failed+1))
        printf '%s\t%s\t%s\tERROR\tsee config-%s/run.log\n' \
          "$name" "$dialect" "$abi" "$index" | tee -a "$STATUS"
      fi
    done
  done
done
echo "Completed configurations: $completed; failed: $failed"
echo "Status: $STATUS"
if [[ -s $SUMMARY ]]; then
  echo "Combined results: $SUMMARY"
  if [[ $VERBOSE == 1 ]]; then
    echo "Cases to inspect (no averaging across workloads):"
    awk -F '\t' 'NR==1 || $NF=="REGRESSION" || $NF=="CHECK_NOISE" || $NF=="MORE_ROUNDS"' "$SUMMARY"
  else
    awk -F '\t' 'NR>1 {count[$NF]++} END {
      printf "Cases to inspect: %d regression, %d check-noise, %d need-more-rounds\n", count["REGRESSION"], count["CHECK_NOISE"], count["MORE_ROUNDS"]
    }' "$SUMMARY"
  fi
fi
echo "All binaries, build commands and raw measurements remain in $RUN"
(( completed > 0 && failed == 0 ))
