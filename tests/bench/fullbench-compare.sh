#!/bin/bash
# fullbench-compare.sh : compares the speed of two revisions of lz4, with fullbench at fixed effort (-n#),
# on the same input, in 32 and 64-bit : instructions and cycles (perf stat), speed (MB/s),
# medians of alternated rounds.
#
# usage : tests/bench/fullbench-compare.sh FILE REV_A [REV_B]
#   REV_B : by default, the working tree (tracked files, with their uncommitted changes)
#   e.g. : tests/bench/fullbench-compare.sh silesia.tar origin/dev      (origin/dev vs working tree)
#          tests/bench/fullbench-compare.sh silesia.tar HEAD~1 HEAD
# Each revision is built in a temporary directory : the clone is left unchanged.
# Revisions must have fullbench -n# (2026-12).
#
# env :
#   FUNCS  : fullbench functions : c# (compression), d# (decompression), see `fullbench -l`
#            (default "c1 c2 c3 c9 c14 d4")
#   BITS   : default "32 64" ; 32-bit builds need gcc-multilib
#   PASSES : passes over FILE measured, default 5
#   ROUNDS : default 3
#   CORE   : core running the measures (taskset), default 2
# Instructions and cycles count the measured passes only : each measure runs fullbench with PASSES+1 passes,
# then with 1, and subtracts, removing loading and preparation (for d#, compression of FILE).
# They need perf : without it, only speeds are compared.
# d# decompresses the output of LZ4_compress_default() of the same revision.
set -e
F=$1; A=$2; B=$3
FUNCS=${FUNCS:-"c1 c2 c3 c9 c14 d4"}; BITS=${BITS:-"32 64"}
PASSES=${PASSES:-5}; ROUNDS=${ROUNDS:-3}; CORE=${CORE:-2}
[ -n "$A" ] || { echo "usage : $0 FILE REV_A [REV_B]  (see the top of this script)"; exit 1; }
[ -f "$F" ] || { echo "input not found : $F"; exit 1; }
F=$(cd "$(dirname "$F")" && pwd)/$(basename "$F")
for f in $FUNCS; do
  case $f in [cd][0-9]|[cd][0-9][0-9]) ;; *) echo "FUNCS : c# or d# expected, not $f"; exit 1 ;; esac
done
TOP=$(git rev-parse --show-toplevel); cd "$TOP"   # git archive exports the current directory only

commitOf() { git rev-parse -q --verify "$1^{commit}" || { echo "unknown revision : $1" >&2; exit 1; }; }
COMMIT_A=$(commitOf "$A"); NAME_A="$A ($(git rev-parse --short "$COMMIT_A"))"
if [ -n "$B" ]; then
  COMMIT_B=$(commitOf "$B"); NAME_B="$B ($(git rev-parse --short "$COMMIT_B"))"
else   # a commit of the working tree, outside of any branch : the clone is not modified
  COMMIT_B=$(git stash create); NAME_B="working tree ($(git rev-parse --short HEAD) + uncommitted changes)"
  [ -n "$COMMIT_B" ] || { COMMIT_B=$(git rev-parse HEAD); NAME_B="working tree ($(git rev-parse --short HEAD), no change)"; }
fi

PERF=
if command -v perf >/dev/null && [ "$(perf stat -x, -e instructions:u,cycles:u true 2>&1 | grep -c '^[0-9]')" = 2 ]; then
  PERF="perf stat -x, -e instructions:u,cycles:u"
else
  echo "perf stat can't count instructions and cycles here : speeds only"
fi
PIN=; command -v taskset >/dev/null && PIN="taskset -c $CORE"

TMP=$(mktemp -d /tmp/fullbench-compare.XXXXXX)
trap 'rm -rf "$TMP"' EXIT
for r in A B; do
  if [ $r = A ]; then commit=$COMMIT_A; else commit=$COMMIT_B; fi
  for b in $BITS; do
    mkdir "$TMP/$r-$b"; git archive "$commit" | tar -x -C "$TMP/$r-$b"
    m32=; [ "$b" = 32 ] && m32=-m32
    make -C "$TMP/$r-$b/tests" fullbench MCM_CFLAGS=$m32 -j4 >"$TMP/build.log" 2>&1 ||
      { tail -20 "$TMP/build.log"; echo "build failed : $r ($b-bit)"; exit 1; }
    "$TMP/$r-$b/tests/fullbench" --no-prompt -i1 -n1 -c1 "$F" 2>&1 | tr '\r' '\n' | grep -q "MB/s" ||
      { echo "fullbench of $r ($b-bit) doesn't run, or lacks -n#"; exit 1; }
  done
done

# measure BINARY FUNC PASSES : prints "instructions cycles MB/s" ("-" for counts without perf)
measure() {
  local out ins cyc mbs
  out=$($PIN $PERF "$1" --no-prompt -i1 -n"$3" -"$2" "$F" 2>&1 | tr '\r' '\n')
  mbs=$(echo "$out" | grep 'MB/s' | tail -1 | sed -E 's/.* ([0-9.]+) MB\/s.*/\1/')
  [ -n "$mbs" ] || { echo "no result for $2 from $1 :" >&2; echo "$out" >&2; exit 1; }
  ins=-; cyc=-
  [ -n "$PERF" ] && { ins=$(echo "$out" | grep ',instructions' | cut -d, -f1); cyc=$(echo "$out" | grep ',cycles' | cut -d, -f1); }
  echo "$ins $cyc $mbs"
}

OUT=/tmp/fullbench-compare_$(date +%Y%m%d-%H%M%S).txt
{ echo "# A : $NAME_A"; echo "# B : $NAME_B"; echo "# FILE=$F PASSES=$PASSES"
  echo "# bits func rev instructions cycles MB/s"; } > "$OUT"
for _ in $(seq "$ROUNDS"); do for b in $BITS; do for f in $FUNCS; do for r in A B; do
  res=$(measure "$TMP/$r-$b/tests/fullbench" "$f" $((PASSES+1))); read -r ins cyc mbs <<< "$res"
  if [ -n "$PERF" ]; then
    res=$(measure "$TMP/$r-$b/tests/fullbench" "$f" 1); read -r ins1 cyc1 _ <<< "$res"
    ins=$((ins - ins1)); cyc=$((cyc - cyc1))
  fi
  echo "$b $f $r $ins $cyc $mbs" | tee -a "$OUT"
done; done; done; done

echo; echo "A : $NAME_A"; echo "B : $NAME_B"
awk -v rounds="$ROUNDS" '
/^#/ { next }
{ k = $1 " " $2; if (!(k in seen)) { seen[k] = 1; keys[++nk] = k }
  c = ++n[k, $3]; for (m = 1; m <= 3; m++) v[k, $3, m, c] = $(m + 3) }
function median(k, r, m,   i, j, c, t, a) {
  c = n[k, r]; for (i = 1; i <= c; i++) a[i] = v[k, r, m, i]
  for (i = 2; i <= c; i++) { t = a[i]; for (j = i - 1; j >= 1 && a[j] > t; j--) a[j + 1] = a[j]; a[j + 1] = t }
  return (c % 2) ? a[(c + 1) / 2] : (a[c / 2] + a[c / 2 + 1]) / 2 }
function delta(k, m,   x, y) {
  if (v[k, "A", m, 1] == "-") return sprintf("%9s", "-")
  x = median(k, "A", m); y = median(k, "B", m); return sprintf("%+8.3f%%", 100 * (y / x - 1)) }
END {
  printf "medians of %d rounds ; deltas : B vs A\n", rounds
  printf "%4s %4s %12s %9s %9s %9s %9s\n", "bits", "func", "instructions", "cycles", "MB/s A", "MB/s B", "speed"
  for (i = 1; i <= nk; i++) { k = keys[i]; split(k, kk, " ")
    printf "%4s %4s %12s %9s %9.1f %9.1f %9s\n", kk[1], kk[2], delta(k, 1), delta(k, 2),
           median(k, "A", 3), median(k, "B", 3), delta(k, 3) } }' "$OUT"
echo; echo "raw results : $OUT"
