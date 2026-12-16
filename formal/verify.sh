#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
# Resolve module names through Lake: Mathlib is not in this project's root.
# Request all Mathlib imports, even on warm runs, so a partial cache can be filled.
mapfile -t mathlib_modules < <(
  awk '$1 == "import" {
    for (i = 2; i <= NF && $i !~ /^--/; i++)
      if ($i ~ /^Mathlib([.][[:alnum:]_]+)*$/) print $i
  }' ./*.lean tests/*.lean | LC_ALL=C sort -u
)
if (("${#mathlib_modules[@]}")) && ! lake exe cache get "${mathlib_modules[@]}"; then
  echo "warning: Mathlib cache unavailable; building missing modules from source (this can take an hour or more)." >&2
fi
lake build
log=$(mktemp)
reg=$(mktemp)
trap 'rm -f "$log" "$reg"' EXIT
lake env lean Audit.lean | tee "$log"
python3 check.py "$log"
lake env lean --run tests/Regression.lean | tee "$reg"
diff -u tests/expected.txt "$reg"
echo "Regression output matches tests/expected.txt."
