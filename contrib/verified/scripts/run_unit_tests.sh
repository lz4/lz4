#!/usr/bin/env bash
# Runs all Lean unit tests under spec/Tests/.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
spec_dir="$(cd "$script_dir/.." && pwd)/spec"

LAKE="${LAKE:-lake}"
LEAN="${LEAN:-lean}"

cd "$spec_dir"
"$LAKE" build Lz4

count=0
for test_file in Tests/*.lean; do
  echo "== unit test: $test_file =="
  "$LAKE" env "$LEAN" "$test_file"
  count=$((count + 1))
done

echo "UNIT TESTS PASSED ($count files)"
