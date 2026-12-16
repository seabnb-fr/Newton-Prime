"""Medians of a Section S18 rerun next to the published values of Table 18 and Figure 23."""
import csv
import statistics
import sys
from collections import defaultdict

ROWS = [
    ("simple_reference", "Original simple reference"),
    ("wheel_only", "Previous wheel-only control"),
    ("tuned_wheel_simd", "Tuned previous wheel / SIMD"),
    ("carried_simd", "Carried-phase / SIMD"),
    ("exact_size", "Exact-size output variant"),
    ("tuned_wheel_newton", "Tuned previous wheel + Newton"),
    ("carried_newton", "Carried-phase + Newton"),
]
ABLATION = [
    ("recompute_sequential", "Recompute + sequential masks"),
    ("recompute_fused", "Recompute + fused masks"),
    ("carry_sequential", "Carry + sequential masks"),
    ("carry_fused", "Carry + fused masks"),
]
LIMITS = [4194303, 100000000, 1000000000]
PUBLISHED = {
    4194303: {"simple_reference": 27.521, "wheel_only": 1.102, "tuned_wheel_simd": 1.030, "carried_simd": 0.451,
              "exact_size": 0.383, "tuned_wheel_newton": 1.074, "carried_newton": 0.507},
    100000000: {"wheel_only": 27.504, "tuned_wheel_simd": 28.480, "carried_simd": 14.552, "exact_size": 13.595,
                "tuned_wheel_newton": 27.286, "carried_newton": 16.170},
    1000000000: {"wheel_only": 430.250, "tuned_wheel_simd": 419.079, "carried_simd": 277.668, "exact_size": 278.541,
                 "tuned_wheel_newton": 553.366, "carried_newton": 288.656,
                 "recompute_sequential": 279.857, "recompute_fused": 169.9, "carry_sequential": 251.8,
                 "carry_fused": 145.856},
}
RATIOS = [
    ("wheel-only / carried-phase at 10^9", 1000000000, "wheel_only", "carried_simd"),
    ("tuned wheel / carried-phase at 10^9", 1000000000, "tuned_wheel_simd", "carried_simd"),
    ("Newton output: tuned wheel / carried-phase at 10^9", 1000000000, "tuned_wheel_newton", "carried_newton"),
    ("simple reference / carried-phase at 2^22-1", 4194303, "simple_reference", "carried_simd"),
    ("count ablation: recompute+sequential / carry+fused", 1000000000, "recompute_sequential", "carry_fused"),
]


def main(path):
    runs = defaultdict(list)
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            if row["N"] == "N":
                continue
            runs[(int(row["N"]), row["method"])].append(float(row["ms"]))
    med = {key: statistics.median(v) for key, v in runs.items()}

    def show(title, rows, limits):
        print(title)
        print(f"{'Method':34s}" + "".join(f"{lim:>26d}" for lim in limits))
        for key, label in rows:
            cells = []
            for lim in limits:
                new, old = med.get((lim, key)), PUBLISHED.get(lim, {}).get(key)
                if new is None and old is None:
                    cells.append(f"{'--':>26s}")
                    continue
                n = len(runs.get((lim, key), []))
                text = f"{new:.3f} ({n}x)" if new is not None else "not run"
                text += f" vs {old:.3f}" if old is not None else ""
                cells.append(f"{text:>26s}")
            print(f"{label:34s}" + "".join(cells))
        print()

    show("Table 18: new median (runs) vs published, ms", ROWS, LIMITS)
    show("Figure 23 (count only): new median (runs) vs published, ms", ABLATION, [1000000000])
    print("Ratios quoted in the text: new vs published")
    for label, lim, a, b in RATIOS:
        if (lim, a) in med and (lim, b) in med:
            new = med[(lim, a)] / med[(lim, b)]
            old = PUBLISHED[lim][a] / PUBLISHED[lim][b]
            print(f"  {label:52s} {new:6.2f} vs {old:6.2f}")


if __name__ == "__main__":
    main(sys.argv[1])
