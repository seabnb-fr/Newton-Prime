#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/PrimesInAP.olean ]]; then
  if ! lake exe cache get Mathlib/NumberTheory/Bertrand.lean Mathlib/NumberTheory/LSeries/PrimesInAP.lean Mathlib/Analysis/SpecialFunctions/Log/Base.lean Mathlib/LinearAlgebra/Dimension/RankNullity.lean Mathlib/Tactic.lean Mathlib/Data/Finset/Interval.lean Mathlib/Data/Fintype/Powerset.lean; then
    echo "warning: Mathlib cache unavailable; building Mathlib from source (this can take an hour or more)." >&2
  fi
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
