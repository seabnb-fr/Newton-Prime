#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/PrimesInAP.olean ]]; then
  lake exe cache get Mathlib/NumberTheory/Bertrand.lean Mathlib/NumberTheory/LSeries/PrimesInAP.lean Mathlib/Analysis/SpecialFunctions/Log/Base.lean Mathlib/LinearAlgebra/Dimension/RankNullity.lean Mathlib/Tactic.lean Mathlib/Data/Finset/Interval.lean Mathlib/Data/Fintype/Powerset.lean
fi
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 check.py "$log"
