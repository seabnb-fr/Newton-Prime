# Prime Enumeration with Binary Newton Measurements and Near-Primorial Blocks

**Tigran Nersissian** · Independent researcher, Nice, France · [ORCID](https://orcid.org/0009-0001-8755-7412)  
Research release 2.1 · 14 December 2026

[Read the paper and supplement](paper/NewtonPrimes.pdf) · [LaTeX source](paper/main.tex) · [Verification register](COVERAGE.csv) · [Lean 4 project](formal/README.md)

This project studies which binary measurements suffice to recover primes from quadratic-form computations. The article separates the choice of sparse code from the choice of block size. It also examines how many adaptive queries recover a small unknown support.

## Main results

- **Measurement transfer.** Under the arithmetic estimates of [Harvey](https://arxiv.org/abs/2606.22851) and [Chen](https://arxiv.org/abs/2612.05929), selected Newton rows preserve the optimal word cost for printing the prime list. The classical multiplication refinement also works for Chen's Vandermonde code. Section 6 states the assumptions and limits of this comparison.
- **Adaptive recovery.** Theorem 3.5 gives the exact worst-case number of individual row queries for sparsity at most two and at most a power of two minus one. The bounded-weight fixed critical set is due to [Roth and Benedek](https://www.cs.columbia.edu/~atw12/downloads/Roth.Benedek.interpolation.GF2.pdf).
- **Finite implementation.** Missing independent coordinates can be supplied by explicit primality tests. The cost of those tests is included in the benchmark. The internal conventional sieve was faster at both measured endpoints.

The supplement uses S-prefixed section numbers. The gap between S11 and S16 preserves the historical identifiers for the experimental data. The main article replaces the former Sections 12–15.

## Lean verification update

The audit covers 274 named declarations in 48 proof modules. [The executable reference](formal/Guarded.lean) is correct for every input and uses independent sieve checks. The odd-moment scan now derives its parity input from an integer norm-count identity. The logarithmic exponent comparison is verified. The asymptotic transfer has explicit cost hypotheses, and the density conjecture has an equivalent signed-sum formulation. See [the scope notes](formal/README.md) before citing these results.

## Quick start

The expanded Lean project uses Lean 4.19.0 and a pinned Mathlib revision. With elan, Git and Python 3 available, run the following command from the repository root.

```bash
bash formal/verify.sh
```

The original 26-statement check uses only Lean’s standard library. Run it separately for a quick smoke test.

```bash
lean checks/Newton.lean
```

For the combined tests, use x86-64 Linux with SSE4.1 and PCLMULQDQ, GNU Make, g++ with C++17 and C++20, GMP development headers, Lean, and Python 3.12 with NumPy. Use a virtual environment and keep Python assertions enabled.

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
bash quick.sh
```

The quick suite builds the native library and checks Lean declarations, algebraic examples, decision trees, finite ranks, packet recovery and arithmetic kernels. The final message says which checks passed. For a small explicit output run use

```bash
python3 engine/bulk_newton.py --limit 65535 --block 105 --radius 4 --kind wheel-rows --oracle rank --check --output primes.txt
```

## Verification and reproduction

| Command | Scope |
| --- | --- |
| `bash quick.sh` | Selected kernel proofs and finite regression tests |
| `bash extended.sh` | Larger tests including the one- and four-worker ordered lists through one billion |
| `make benchmark` | Recompute the five-method timing comparison in a new local file |
| `make paper` | Build the article with the technical supplement using pdfLaTeX |
| `make verify-files` | Check the release manifest before editing |

The extended tests require four available CPUs, temporary disk space for a 203 MB stream, and at least 1 GB of working memory. See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for precise evidence and limits.

## Repository layout

| Path | Contents |
| --- | --- |
| [paper](paper/) | Article, supplement, vector figures and compiled PDF |
| [engine](engine/) | Quadratic-form generator, finite-field transforms, counting and decoding |
| [formal](formal/) | Mathlib proofs, dependency audit and verification script |
| [checks](checks/) | Original standalone proofs, independent checks and packed C++ sieve |
| [logs](logs/) | Recorded test results and benchmark samples |
| [COVERAGE.csv](COVERAGE.csv) | Claim-by-claim mapping of proof and test scope |

## Scientific scope

The expanded [formal project](formal/README.md) includes the original 26 declarations. The [coverage table](COVERAGE.csv) records hypotheses and remaining gaps. The analytic estimates and complete enumeration complexity are paper arguments. The finite circuit uses Karatsuba multiplication. The uniform fast circuit and the asymptotic simultaneous-counting algorithm are external inputs. Performance data apply only to the configurations tested.

The manuscript describes the use of OpenAI ChatGPT and Codex in the derivations, editing, code and experimental work. Citation metadata is provided in [CITATION.cff](CITATION.cff).
