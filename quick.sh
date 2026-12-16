#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [ -n "${PYTHONOPTIMIZE:-}" ]; then echo "Python assertions required"; exit 1; fi
lean --version
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lean checks/Newton.lean | tee "$out"
! grep -Eq 'sorryAx|declaration uses .sorry.' "$out" || exit 1
test "$(grep -c "^'Newton" "$out")" -eq 26
make -C engine bulk.so
for file in verify_certificate verify_modular_theorems verify_row_necessity context_law sparse_rows adaptive audit chen_checks; do
 python3 "checks/$file.py"
done
(cd engine && python3 verify_final.py && python3 circuit.py)
echo "Quick checks passed. This does not certify external arithmetic or asymptotic bounds."
