#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash quick.sh
make -C engine verify
(cd engine && python3 - <<'PY'
import finite_newton as f
print(f.verify_codes(),f.verify_contexts())
p,*_=f.generate(2**24-1,105,4,'wheel-rows',512,'lehmer')
assert p==f.reference(2**24-1)
print(len(p))
PY
python3 bulk_newton.py --limit 4194303 --block 105 --radius 4 --kind wheel-rows --oracle log --T 4096 --check
python3 bulk_newton.py --limit 65535 --block 15 --radius 3 --engine 2d-grouped --threshold 512 --oracle log --T 512 --check)
cd checks
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -march=native -std=c++20 -pthread u7_sieve.cpp -o "$tmp/sieve"
for t in test verifylarge overflowtest paralleltest; do "$tmp/sieve" "$t"; done
python3 billion.py
