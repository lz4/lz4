#!/usr/bin/env bash
# Generic axiom gate for a Lake project (in the shape of proofcert's axiom audit).
#
# Verifies that the proofs are correct (Lean kernel checks every
# proof during `lake build`) and that every theorem declared in
# the theorems module — discovered automatically, never listed by
# hand here — depends only on the stated axioms
# {propext, Classical.choice, Quot.sound}: no sorryAx, no custom
# axioms. See check_axioms.py and ../README.md.
#
# Usage:
#   ./check_axioms.sh [--project DIR] [--module MODULE] [--exclude PATH ...]
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [[ -f "$script_dir/../spec/lakefile.toml" ]]; then
  project="$(cd "$script_dir/.." && pwd)/spec"
else
  project="$script_dir"
fi
module="Theorems"
excludes=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --project) project="${2:?--project needs a directory}"; shift 2 ;;
    --module) module="${2:?--module needs a name}"; shift 2 ;;
    --exclude) excludes+=("${2:?--exclude needs a path}"); shift 2 ;;
    -h|--help) sed -n '2,12p' "${BASH_SOURCE[0]}"; exit 0 ;;
    *) echo "check_axioms.sh: unknown argument: $1" >&2; exit 2 ;;
  esac
done

project="$(cd "$project" && pwd)"

LAKE="${LAKE:-lake}"
LEAN="${LEAN:-lean}"
export LAKE LEAN

have_tool() {
  case "$1" in
    */*) [[ -x "$1" ]] ;;
    *) command -v "$1" >/dev/null 2>&1 ;;
  esac
}
for tool in "$LAKE" "$LEAN" python3; do
  if ! have_tool "$tool"; then
    echo "check_axioms.sh: missing dependency: $tool not found." >&2
    exit 1
  fi
done

cd "$project"

echo "== toolchain =="
"$LEAN" --version
"$LAKE" --version

echo "== lake build (kernel checks all proofs) =="
"$LAKE" build
"$LAKE" build "$module"

echo "== axiom audit (discover theorems, #print axioms, source scan) =="
py_args=(--source-root "$project" --module "$module" --lake "$LAKE" --lean "$LEAN")
for e in "${excludes[@]:-}"; do
  [[ -n "$e" ]] && py_args+=(--exclude "$e")
done
python3 "$script_dir/check_axioms.py" "${py_args[@]}"

echo "ALL PROOF CHECKS PASSED"
