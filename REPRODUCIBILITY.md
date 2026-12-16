# Reproducing the experiments

## Build and environment

The recorded comparison used a shared Intel Xeon Platinum 8370C host, Python 3.12.16 and NumPy 2.3.5. The native polynomial code links GMP and uses carryless multiplication. The packed sieve uses native CPU instructions. The build is intended for compatible x86-64 Linux hosts. On Debian the native dependencies are make, g++ and libgmp-dev. For typesetting use a full TeX Live installation with TikZ, amsmath, microtype, hyperref, placeins, booktabs and scalable fonts.

Run `make -C engine bulk.so` before using standalone engine scripts. The quick and extended suites build this dependency automatically. The native shared object, generated streams, virtual environments and temporary typesetting files are excluded from this release.

## What was measured

The record in [logs/matched.jsonl](logs/matched.jsonl) is the source for the timing table in Section 9.2 of the article. The generator is [engine/matched.py](engine/matched.py). Three repetitions rotate five methods at each inclusive endpoint. Timings include generation of the full sorted list. Comparison with a separately generated reference list is outside the timer. The internal bytearray sieve also supplies the seed. Repeated timings on a shared machine can vary.

| Test | Inclusive limit | Prime count | Evidence |
| --- | ---: | ---: | --- |
| Packed sieve with 1 and 4 workers | 1,000,000,000 | 50,847,534 | [Elementwise comparison and hashes](logs/stream.txt) |
| Direct quadratic generator | 16,777,215 | 1,077,871 | [Extended tests](logs/extras.txt) |
| Bulk polynomial generator | 4,194,303 | 295,947 | [Native corrections](logs/native.txt) |
| Grouped field transform | 65,535 | 6,542 | [Grouped run](logs/baseline.txt) |
| Gate-level finite experiment | 4,094 | 564 | [Circuit checks](logs/circuit.txt) |

The two largest bulk count runs use full rank on a 24-lane wheel context. The smaller grouped transform required 21 fallback blocks out of 31. The finite gate experiment required six out of eight. Each test applies to a different configuration. Historical figures in the supplement retain earlier experimental settings. The current release includes the present tests and curated logs. Superseded drafts and the complete historical development archives are excluded. This includes the programs `adaptive_dnws.cpp` and `adaptive_archive.cpp` described in the supplement.

## Engine options

- `--oracle log` computes independent bucket counts. Set U7_PYTHON_WINDOWS=1 to select the earlier correction loop. The faster path combines native execution and pruning.
- `--oracle rank` requires full rank on both wheel phases. In this case the inverse determines all surviving bits without additional counts.
- `--oracle probe` resolves the free columns of a restricted binary matrix by trial division with seed primes.
- `--check` compares the complete output against a reference sieve. Use validation at the supplied sizes before changing parameters.

Inverse tables may grow exponentially. The logarithmic path requires a bound below 998244353, precision at least one more than the bit length of the bound, and polynomial lengths supported by the NTT field. The geometric transform needs enough distinct field points. The packed C++ implementation supports at most one billion.

## Optional industrial control

There are no measured official primesieve results in this release. With a compatible library and pkg-config installed, the optional harness can be built from the checks directory.

```bash
g++ -O3 -march=native -pthread -std=c++20 -DHAVE_PRIMESIEVE u7_sieve.cpp $(pkg-config --cflags --libs primesieve) -o u7_sota
./u7_sota sota 1000000000 5 count
./u7_sota sota 1000000000 5 list
```

## Rerunning Section S18

The harness that produced Table 18 and Figures 22 and 23 of the supplement is not part of this release, and neither are the individual runs behind their medians. [checks/s18_rerun](checks/s18_rerun/) reruns the same experiments with the v1.6 kernels in [checks/fast_reference_v16.inc](checks/fast_reference_v16.inc). The assignment of table rows to kernel calls follows the parameters stated in Section S18, but it is a reconstruction.

```bash
bash checks/s18_rerun/run_s18.sh
```

The script records the host and writes one CSV row per timed run, 141 in total. It checks every output against an independent sieve outside the timer and prints the new medians next to the published ones. It follows the published protocol: one thread pinned to CPU 0 on Linux, rotated method order, reused context tables, and seven repetitions at 2^22−1 and 10^8 and five at 10^9. It makes no untimed warm-up run.

Comparable timings need x86-64 with AVX-512F, VPOPCNTDQ, GFNI and BMI2. The published runs used a Xeon Platinum 8573C and GCC 14.2.0. On other hosts the kernels run through the portable definitions in [checks/u7_portability.h](checks/u7_portability.h), and the script warns that the timings are not comparable. A run on an Apple M1 Pro confirmed all outputs, but there the list-output kernels were slower than the scalar wheel control.

## Verification boundaries

[logs/lean.txt](logs/lean.txt) records the original standalone check. For the expanded project run `bash formal/verify.sh` and compare against [formal/axioms.txt](formal/axioms.txt). The file contains no admitted proofs. The statements formalize only the definitions and assumptions in the Lean source. Tests of finite instances do not prove an asymptotic estimate. The coverage register uses A for the article and S for the supplement. The odd-support density remains a conjecture. The recorded quick log replaces the original build directory with a relative path.
