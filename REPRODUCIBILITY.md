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

The two largest bulk count runs use full rank on a 24-lane wheel context. The smaller grouped transform required 21 fallback blocks out of 31. The finite gate experiment required six out of eight. Each test applies to a different configuration. Historical figures in the supplement retain earlier experimental settings. The current release includes the present tests and curated logs. Superseded drafts and the complete historical development archives are excluded.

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

## Verification boundaries

[logs/lean.txt](logs/lean.txt) records the original standalone check. For the expanded project run `bash formal/verify.sh` and compare against [formal/axioms.txt](formal/axioms.txt). The file contains no admitted proofs. The statements formalize only the definitions and assumptions in the Lean source. Tests of finite instances do not prove an asymptotic estimate. The coverage register uses A for the article and S for the supplement. The odd-support density remains a conjecture. The recorded quick log replaces the original build directory with a relative path.
