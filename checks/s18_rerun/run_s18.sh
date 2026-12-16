#!/usr/bin/env bash
# Rerun of Table 18 and Figures 22-23 (Section S18 of the supplement).
# Usage: bash checks/s18_rerun/run_s18.sh [output-dir]
# Writes s18_runs.csv (one row per timed run), host.txt and summary.txt to the output directory,
# by default s18_results_<time> in the repository root, which Git ignores.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=${1:-$repo/s18_results_$(date +%Y%m%d_%H%M%S)}
mkdir -p "$out"
CXX=${CXX:-g++}
flags="-O3 -march=native -std=c++20"

native=$(echo | $CXX $flags -x c++ -dM -E -)
missing=()
for m in __AVX512F__ __AVX512VPOPCNTDQ__ __GFNI__ __BMI2__; do
  grep -q "define $m " <<<"$native" || missing+=("$m")
done
{
  echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "system: $(uname -srm)"
  if [[ -r /proc/cpuinfo ]]; then echo "cpu: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')"
  else echo "cpu: $(sysctl -n machdep.cpu.brand_string 2>/dev/null || echo unknown)"; fi
  echo "compiler: $($CXX --version | head -1)"
  echo "flags: $flags"
  echo "repo commit: $(git -C "$repo" rev-parse HEAD 2>/dev/null || echo unknown)"
  if ((${#missing[@]})); then echo "native AVX-512 kernels: no (missing ${missing[*]}; portable emulation)"
  else echo "native AVX-512 kernels: yes"; fi
} | tee "$out/host.txt"
if ((${#missing[@]})); then
  echo "warning: this host lacks ${missing[*]}. The kernels run through checks/u7_portability.h," >&2
  echo "warning: so these timings are not comparable with Table 18 (Xeon Platinum 8573C, GCC 14.2.0)." >&2
fi

$CXX $flags -I "$repo/checks" "$here/s18_bench.cpp" -o "$out/s18_bench"
"$out/s18_bench" selftest

csv="$out/s18_runs.csv"
echo "N,method,rep,primes,ms" > "$csv"
run() { "$out/s18_bench" "$@" | tail -n +2 >> "$csv"; }
run enum 4194303 7
run enum 100000000 7
run enum 1000000000 5
run ablation 1000000000 5
echo "$(($(wc -l < "$csv") - 1)) timed runs written to $csv"

python3 "$here/summarize_s18.py" "$csv" | tee "$out/summary.txt"
