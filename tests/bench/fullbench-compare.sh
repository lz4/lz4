#!/bin/bash
# Compare two revisions at fixed effort. See --help.
set -eo pipefail
export LC_ALL=C

die() { echo "$*" >&2; exit 1; }
usage() {
  echo "usage: $0 FILE REV_A [REV_B]"
  echo "REV_B defaults to the tracked working tree."
  echo "env: CC, MAKE, CFLAGS, CPPFLAGS, LDFLAGS; BITS='32 64' (or native); BLOCKS=7"
  echo "     FUNCS='c1 c2 c3 c9 c14 d4'; PASSES=5; ROUNDS=3; JOBS=4"
  echo "     CORE=auto|none|N; PERF_MODE=auto|off|required; RUN_DIR"
  echo "     FULLBENCH_SOURCE, DICTBENCH_SOURCE, DICT_CASES=all, DICT_BYTES=268435456"
  echo "     CHECK_OUTPUT=0|1; REGRESSION_PCT=1; VERBOSE=0|1"
  echo "Builds, measurements and TSV reports are retained in RUN_DIR."
  echo "VERBOSE=1 also prints every case and retains successful invocation logs."
}
if [[ ${1-} == --help ]]; then usage; exit 0; fi
if (( $# < 2 || $# > 3 )); then usage >&2; exit 2; fi
F=$1; A=$2; B=${3-}
FUNCS=${FUNCS:-"c1 c2 c3 c9 c14 d4"}; BITS=${BITS:-"32 64"}
BLOCKS=${BLOCKS:-7}; PASSES=${PASSES:-5}; ROUNDS=${ROUNDS:-3}; JOBS=${JOBS:-4}
CORE=${CORE:-auto}; PERF_MODE=${PERF_MODE:-auto}; CHECK_OUTPUT=${CHECK_OUTPUT:-0}
VERBOSE=${VERBOSE:-0}
FULLBENCH_SOURCE=${FULLBENCH_SOURCE:-}
DICTBENCH_SOURCE=${DICTBENCH_SOURCE:-}; DICT_CASES=${DICT_CASES:-all}
DICT_BYTES=${DICT_BYTES:-268435456}; REGRESSION_PCT=${REGRESSION_PCT:-1}
CC=${CC:-cc}
MAKE=${MAKE:-make}
read -r -a ccCommand <<<"$CC"
for n in "$PASSES" "$ROUNDS" "$JOBS" "$DICT_BYTES"; do
  [[ $n =~ ^[1-9][0-9]*$ ]] || die "positive integer expected: $n"
done
(( PASSES < 1000000000 )) || die "PASSES is too large"
[[ $CHECK_OUTPUT == 0 || $CHECK_OUTPUT == 1 ]] || die "CHECK_OUTPUT must be 0 or 1"
[[ $VERBOSE == 0 || $VERBOSE == 1 ]] || die "VERBOSE must be 0 or 1"
[[ $REGRESSION_PCT =~ ^[0-9]+([.][0-9]+)?$ ]] || die "invalid REGRESSION_PCT"
for f in $FUNCS; do
  [[ $f =~ ^[cd][0-9][0-9]?$ ]] || die "invalid fullbench function: $f"
done
for b in $BITS; do case $b in native|32|64) ;; *) die "invalid ABI: $b";; esac; done
for b in $BLOCKS; do case $b in 4|5|6|7) ;; *) die "invalid block size: $b";; esac; done
[[ -f $F ]] || die "input not found: $F"
F=$(cd "$(dirname "$F")" && pwd)/$(basename "$F")
if [[ -n $FULLBENCH_SOURCE ]]; then
  [[ -f $FULLBENCH_SOURCE ]] || die "fullbench source not found: $FULLBENCH_SOURCE"
  FULLBENCH_SOURCE=$(cd "$(dirname "$FULLBENCH_SOURCE")" && pwd)/$(basename "$FULLBENCH_SOURCE")
fi
if [[ -n $DICTBENCH_SOURCE ]]; then
  [[ -f $DICTBENCH_SOURCE ]] || die "dictbench source not found: $DICTBENCH_SOURCE"
  DICTBENCH_SOURCE=$(cd "$(dirname "$DICTBENCH_SOURCE")" && pwd)/$(basename "$DICTBENCH_SOURCE")
  if [[ $DICT_CASES != all ]]; then
    for n in $DICT_CASES; do [[ $n =~ ^(0|[1-9][0-9]*)$ ]] || die "invalid dictionary case: $n"; done
  fi
fi
TOP=$(git -C "$(dirname "$0")/../.." rev-parse --show-toplevel)
cd "$TOP"
commitOf() { git rev-parse --verify "$1^{commit}" || die "unknown revision: $1"; }
checksum() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"
  elif command -v shasum >/dev/null 2>&1; then shasum -a 256 "$1"
  else cksum "$1"; fi
}
COMMIT_A=$(commitOf "$A")
if [[ -n $B ]]; then
  COMMIT_B=$(commitOf "$B")
else
  COMMIT_B=$(git stash create)
  [[ -n $COMMIT_B ]] || COMMIT_B=$(commitOf HEAD)
fi

if [[ -z ${RUN_DIR:-} ]]; then RUN_DIR=$(mktemp -d "${TMPDIR:-/tmp}/fullbench-compare.XXXXXX"); fi
mkdir -p "$RUN_DIR"
RUN_DIR=$(cd "$RUN_DIR" && pwd)
BUILD=$RUN_DIR/build; LOGS=$RUN_DIR/logs
[[ ! -e $BUILD && ! -e $LOGS && ! -e $RUN_DIR/metadata.txt ]] || die "RUN_DIR already contains benchmark results"
mkdir "$BUILD" "$LOGS"   # never reuse stale binaries or overwrite an earlier run
mkdir -p "$RUN_DIR/tmp"
export TMPDIR=$RUN_DIR/tmp

PIN=()
if [[ $CORE == auto ]]; then
  if command -v taskset >/dev/null 2>&1; then
    CORE=$(taskset -pc $$ | sed -E 's/.*: *([0-9]+).*/\1/')
  else
    CORE=none
  fi
fi
if [[ $CORE != none ]]; then
  [[ $CORE =~ ^[0-9]+$ ]] || die "CORE must be auto, none or a CPU number"
  taskset -c "$CORE" true || die "cannot pin to CPU $CORE"
  PIN=(taskset -c "$CORE")
fi
PERF=()
case $PERF_MODE in auto|off|required) ;; *) die "invalid PERF_MODE: $PERF_MODE";; esac
if [[ $PERF_MODE != off ]] && command -v perf >/dev/null 2>&1 \
   && perf stat -x, -e instructions:u,cycles:u true >"$RUN_DIR/perf-probe.log" 2>&1 \
   && [[ $(awk -F, '$3 ~ /^(instructions|cycles):u$/ && $1 ~ /^[0-9]+$/ {n++} END {print n+0}' "$RUN_DIR/perf-probe.log") == 2 ]]; then
  PERF=(perf stat '-x,' -e 'instructions:u,cycles:u')
elif [[ $PERF_MODE == required ]]; then
  die "perf counters unavailable; see $RUN_DIR/perf-probe.log"
fi

{
  echo "A=$COMMIT_A"; echo "B=$COMMIT_B"; echo "FILE=$F"
  echo "CC=$CC"; "${ccCommand[@]}" --version
  echo "MAKE=$MAKE JOBS=$JOBS"
  echo "CFLAGS=${CFLAGS-}"; echo "CPPFLAGS=${CPPFLAGS-}"; echo "LDFLAGS=${LDFLAGS-}"
  echo "JCC_ERRATUM=${JCC_ERRATUM-default}"; echo "BITS=$BITS BLOCKS=$BLOCKS"
  echo "PASSES=$PASSES ROUNDS=$ROUNDS CORE=$CORE PERF_MODE=$PERF_MODE"
  echo "DICT_BYTES=$DICT_BYTES CHECK_OUTPUT=$CHECK_OUTPUT VERBOSE=$VERBOSE"
  uname -a
  checksum "$F"
  if [[ -n $FULLBENCH_SOURCE ]]; then checksum "$FULLBENCH_SOURCE"; fi
  if [[ -n $DICTBENCH_SOURCE ]]; then checksum "$DICTBENCH_SOURCE"; fi
} >"$RUN_DIR/metadata.txt"
echo "A=$COMMIT_A B=$COMMIT_B"
echo "results: $RUN_DIR"
[[ ${#PERF[@]} != 0 ]] || echo "perf counters unavailable or disabled; measuring speed only"

for abi in $BITS; do
  archflags=
  case $abi in 32) archflags=-m32;; 64) archflags=-m64;; esac
  bitsA=
  for rev in A B; do
    commit=$COMMIT_A; [[ $rev == B ]] && commit=$COMMIT_B
    dir=$BUILD/$rev-$abi
    mkdir "$dir"
    git archive "$commit" | tar -x -C "$dir"
    if [[ -n $FULLBENCH_SOURCE ]]; then
      cp "$FULLBENCH_SOURCE" "$dir/tests/bench/fullbench.c"
    fi
    if [[ -n $DICTBENCH_SOURCE ]]; then
      cp "$DICTBENCH_SOURCE" "$dir/tests/bench/dictbench.c"
      # Use the project's real compilation flags for both benchmarks.
      # The same harness is supplied to old revisions which lack dictbench.c.
      if ! "$MAKE" -C "$dir/tests" -f Makefile -f - fullbench dictbench \
          CC="$CC" MCM_CFLAGS="$archflags" -j"$JOBS" V=1 >"$RUN_DIR/build-$rev-$abi.log" 2>&1 <<'MAKE'
dictbench: DEBUGLEVEL=0
dictbench: MCM_CPPFLAGS += -DNDEBUG
$(eval $(call c_program,dictbench,bench/dictbench.o $(LIB_OBJS)))
MAKE
      then
        tail -30 "$RUN_DIR/build-$rev-$abi.log" >&2
        die "build failed: $rev/$abi"
      fi
    elif ! "$MAKE" -C "$dir/tests" fullbench CC="$CC" MCM_CFLAGS="$archflags" \
          -j"$JOBS" V=1 >"$RUN_DIR/build-$rev-$abi.log" 2>&1; then
      tail -30 "$RUN_DIR/build-$rev-$abi.log" >&2
      die "build failed: $rev/$abi"
    fi
    "$dir/tests/fullbench" -l >"$RUN_DIR/functions-$rev-$abi.txt" 2>&1
    bits=$(sed -nE 's/.* ([0-9]+)-bits,.*/\1/p' "$RUN_DIR/functions-$rev-$abi.txt")
    [[ $bits == 32 || $bits == 64 ]] || die "cannot determine ABI of $rev/$abi"
    [[ $abi == native || $abi == "$bits" ]] || die "requested $abi bits, built $bits"
    if [[ $rev == A ]]; then bitsA=$bits
    else [[ $bits == "$bitsA" ]] || die "A and B have different ABIs"; fi
    if [[ -n $DICTBENCH_SOURCE ]]; then
      "$dir/tests/dictbench" --list >"$RUN_DIR/dict-cases-$rev-$abi.tsv"
    fi
  done
  printf '%s\t%s\n' "$abi" "$bitsA" >>"$RUN_DIR/abis.tsv"
  if [[ -n $DICTBENCH_SOURCE ]]; then
    cmp "$RUN_DIR/dict-cases-A-$abi.tsv" "$RUN_DIR/dict-cases-B-$abi.tsv" \
      || die "A and B describe different dictionary cases"
    if [[ $DICT_CASES != all ]]; then
      for n in $DICT_CASES; do
        awk -v n="$n" '$1==n {found=1} END {exit !found}' "$RUN_DIR/dict-cases-A-$abi.tsv" \
          || die "unknown dictionary case: $n"
      done
    fi
  fi
done

# Prints instructions, cycles, MB/s and output signature. Failures are always logged.
measure() {
  local abi=$1 rev=$2 block=$3 func=$4 count=$5 round=$6 out ins=- cyc=- mbs sig=-
  local log=$LOGS/${abi}_${round}_${rev}_${block}_${func}_${count}.txt
  local binary=$BUILD/$rev-$abi/tests/fullbench
  local args=(--no-prompt "-B$block" -i1 "-n$count" "-$func" "$F")
  if [[ $func == x* ]]; then
    binary=$BUILD/$rev-$abi/tests/dictbench
    args=("${func#x}" "$count")
  fi
  if ! out=$("${PIN[@]}" "${PERF[@]}" "$binary" "${args[@]}" 2>&1); then
    printf '%s\n' "$out" >"$log"
    echo "$out" >&2; return 1
  fi
  out=${out//$'\r'/$'\n'}
  if [[ $VERBOSE == 1 ]]; then printf '%s\n' "$out" >"$log"; fi
  if [[ $func == x* ]]; then
    mbs=$(awk '$1=="dictbench" {print $9}' <<<"$out")
    sig=$(awk '$1=="dictbench" {print $5 ":" $6 ":" $7}' <<<"$out")
  else
    mbs=$(grep -oE '[0-9]+([.][0-9]+)? MB/s' <<<"$out" | tail -1 | cut -d' ' -f1) || mbs=
    if [[ $func == c* ]]; then
      sig=$(sed -nE 's/.*->[[:space:]]*([0-9]+)[[:space:]]+\(.*/\1/p' <<<"$out" | tail -1)
    fi
  fi
  if [[ -z $mbs || -z $sig ]] || ! awk -v n="$mbs" 'BEGIN {exit !(n>0)}'; then
    printf '%s\n' "$out" >"$log"
    echo "invalid result or timing too short: $binary $func; see $log" >&2; return 1
  fi
  if [[ ${#PERF[@]} != 0 ]]; then
    ins=$(awk -F, '$3=="instructions:u" {print $1}' <<<"$out")
    cyc=$(awk -F, '$3=="cycles:u" {print $1}' <<<"$out")
    if [[ ! $ins =~ ^[0-9]+$ || ! $cyc =~ ^[0-9]+$ ]]; then
      printf '%s\n' "$out" >"$log"
      echo "invalid perf counters; see $log" >&2; return 1
    fi
  fi
  printf '%s %s %s %s\n' "$ins" "$cyc" "$mbs" "$sig"
}

RAW=$RUN_DIR/measurements.tsv
printf '# abi\tbits\tblock\tfunc\trev\tround\tinstructions\tcycles\tMBps\tsignature\tpasses\n' >"$RAW"
compareCase() {
  local abi=$1 bits=$2 block=$3 func=$4 passes=$5 round rev order
  local ins cyc mbs sig ins1 cyc1 sigA sigB result count
  (( passes > 0 && passes < 1000000000 )) || die "invalid effort: $passes"
  count=$passes
  if [[ ${#PERF[@]} != 0 ]]; then count=$((passes+1)); fi
  if [[ $VERBOSE == 1 ]]; then echo "measuring $abi/$bits B$block $func ($passes passes)"; fi
  for ((round=1; round<=ROUNDS; round++)); do
    order="A B"; (( round % 2 == 0 )) && order="B A"
    sigA=; sigB=
    for rev in $order; do
      result=$(measure "$abi" "$rev" "$block" "$func" "$count" "$round") || die "measurement failed"
      read -r ins cyc mbs sig <<<"$result"
      if [[ ${#PERF[@]} != 0 ]]; then
        result=$(measure "$abi" "$rev" "$block" "$func" 1 "$round") || die "initialization measurement failed"
        read -r ins1 cyc1 _ <<<"$result"
        ins=$((ins-ins1)); cyc=$((cyc-cyc1))
        (( ins >= 0 && cyc >= 0 )) || die "negative counter difference; increase effort"
      fi
      if [[ $rev == A ]]; then sigA=$sig; else sigB=$sig; fi
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$abi" "$bits" "$block" "$func" "$rev" "$round" "$ins" "$cyc" "$mbs" "$sig" "$passes" >>"$RAW"
    done
    [[ $CHECK_OUTPUT == 0 || $sigA == "$sigB" ]] || die "compressed output changed for $abi B$block $func"
  done
}
while read -r abi bits; do
  for block in $BLOCKS; do
    echo "measuring $abi/$bits B$block ($PASSES passes, $ROUNDS rounds)"
    for func in $FUNCS; do compareCase "$abi" "$bits" "$block" "$func" "$PASSES"; done
  done
  if [[ -n $DICTBENCH_SOURCE ]]; then
    echo "measuring $abi/$bits dictionary cases ($DICT_BYTES bytes/case, $ROUNDS rounds)"
    while read -r id _ _ size; do
      if [[ $DICT_CASES == all || " $DICT_CASES " == *" $id "* ]]; then
        compareCase "$abi" "$bits" 0 "x$id" "$(((DICT_BYTES+size-1)/size))"
      fi
    done <"$RUN_DIR/dict-cases-A-$abi.tsv"
  fi
done <"$RUN_DIR/abis.tsv"

# Keep every case separate: gains elsewhere must not hide a regression.
awk -v threshold="$REGRESSION_PCT" '
BEGIN { OFS="\t" }
/^#/ { next }
{ k=$1 OFS $2 OFS $3 OFS $4
  if (!(k in seen)) {seen[k]=1; keys[++nk]=k}
  c=++n[k,$5]; for (m=1;m<=3;m++) v[k,$5,m,c]=$(m+6) }
function stat(k,r,m,which, i,j,c,t,a) {
  c=n[k,r]; for(i=1;i<=c;i++) a[i]=v[k,r,m,i]
  for(i=2;i<=c;i++) {t=a[i];for(j=i-1;j>=1&&a[j]>t;j--)a[j+1]=a[j];a[j+1]=t}
  if(which=="min")return a[1]; if(which=="max")return a[c]
  return c%2?a[(c+1)/2]:(a[c/2]+a[c/2+1])/2 }
function delta(k,m, a,b) {
  if(v[k,"A",m,1]=="-")return "-"
  a=stat(k,"A",m,"median"); b=stat(k,"B",m,"median")
  return a>0?sprintf("%.3f",100*(b/a-1)):"-" }
function spread(k,r, med) {
  med=stat(k,r,3,"median")
  return sprintf("%.3f",100*(stat(k,r,3,"max")-stat(k,r,3,"min"))/med) }
END {
  print "abi","bits","block","func","instructions_pct","cycles_pct","MBps_A","MBps_B","speed_pct","spread_A_pct","spread_B_pct","assessment"
  for(i=1;i<=nk;i++) {
    k=keys[i]; d=delta(k,3)+0; assessment="-"
    if(d < -threshold) {
      if(n[k,"A"]<3 || n[k,"B"]<3) assessment="MORE_ROUNDS"
      else assessment=stat(k,"B",3,"max")<stat(k,"A",3,"min")?"REGRESSION":"CHECK_NOISE"
    }
    print k,delta(k,1),delta(k,2),stat(k,"A",3,"median"),stat(k,"B",3,"median"),delta(k,3),spread(k,"A"),spread(k,"B"),assessment
  }
}' "$RAW" >"$RUN_DIR/summary.tsv"
if [[ $VERBOSE == 1 ]]; then
  cat "$RUN_DIR/summary.tsv"
else
  awk -F '\t' 'NR>1 {n++; count[$NF]++} END {
    printf "completed %d cases: %d regression, %d check-noise, %d need-more-rounds\n", n, count["REGRESSION"], count["CHECK_NOISE"], count["MORE_ROUNDS"]
  }' "$RUN_DIR/summary.tsv"
fi
echo "reports: $RUN_DIR/{summary,measurements}.tsv"
