# Lean proofs for NewtonPrimes

This project accompanies *Prime Enumeration with Binary Newton Measurements and Near-Primorial Blocks*. It contains 274 named theorems in 48 modules, including the original 26 standard-library declarations. The article and supplement contain additional mathematics. The full word-RAM running-time theorem remains outside this formalization.

## Reproduce the checks

Install Lean through elan, Git and Python 3. From this directory run

```bash
bash verify.sh
```

The project pins Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first run downloads dependencies and compiled Mathlib modules. Allow several GB of free space. For subsequent incremental compilation use `lake build`. To inspect one declaration, start a Lean file with the following lines and run it with `lake env lean`.

```lean
import Pair
#print Moments.threshold
#print axioms Moments.threshold
```

The complete check rebuilds the project and runs every entry in [Audit.lean](Audit.lean). [check.py](check.py) compares the output to the named declarations, rejects missing reports, and permits only `propext`, `Classical.choice` and `Quot.sound`. See [axioms.txt](axioms.txt) for the recorded output. No numerical experiment is used as a proof of an infinite claim.

## What to inspect

| Question | Lean declarations |
| --- | --- |
| Why do the degree layers recover light supports? | `Moments.distance`, `Moments.capped`, `Moments.padded` |
| Which individual rows are indispensable? | `Moments.fixedBound`, `Moments.fixedExact`, `Moments.layerCount` |
| Are the adaptive budgets exact? | `Moments.threshold`, `Moments.exactOne`, `Moments.exactTwo`, `Moments.atMostTwo` |
| How do odd moments factor through the rows? | `Compression.oddBits`, `Compression.throughRows`, `Compression.codeCorrect` |
| Is the one-deletion constant sharp? | `Wheel.near`, `Wheel.sharp` |
| What does the independent count certify? | `Transfer.certify`, `Enumeration.failure`, `Enumeration.failuresBound` |
| What is the scope of the enumeration theorem? | `Enumeration.primeEnumeration` in [Scan.lean](Scan.lean) |
| What lower bounds were proved? | `Cost.proxy`, `Coordinates.lower`, `Packets.noCompression` |
| How are dyadic scales related? | `Scales.phase`, `Scales.join`, `Scales.correctWindow` |
| How are arbitrary depths and finite columns handled? | `Equivalence.transport`, `Equivalence.window` |
| How does the separation argument use Dirichlet? | `Arithmetic.dirichlet`, `Arithmetic.separation`, `Arithmetic.independent` |
| What are the full and odd ranks? | `Full.fixedPrime`, `Full.cumulativePrime`, `Full.singleRank`, `Full.throughOne`, `Ranks.fixed`, `Ranks.cumulative` |
| Can either Newton sequence be eventually periodic? | `Full.aperiodic`, `Full.oddAperiodic`, `Full.infiniteKernel` |
| Which high-bit copies preserve prime submasks? | `Replication.anchored`, `Replication.rising`, `Replication.replicate` |
| How do replicated blocks affect optimal cover size? | `Blocks.sameBudgets` |
| How do markings and encoded states interact? | `Packets.update`, `Packets.rank`, `Packets.obstruction`, `Sieve.correct`, `Sieve.packet` |

## Reading the statements

A mask is a finite set of complemented coordinates. A state is a finite set of masks. The row at T is the parity of the number of labels containing T. Dyadic hypotheses use inequalities such as `2^d ≤ n` and `n < 2^(d+1)`. The adaptive results minimize over explicit deterministic binary decision trees. The proofs establish existence and use classical choice where needed.

The sequence transform uses binary recursion over ZMod 2. `Replication.expand` identifies it with the sum over subsets of bit positions. The rank statements use the span of actual decimations. `Full.fixedPrime` and `Full.cumulativePrime` use the index e + 2 to cover every depth at least two. The independence proof applies Mathlib’s Dirichlet theorem twice. It chooses one large prime value and then holds the other values fixed modulo suitable divisors.

The high-bit construction iterates a one-bit extension. At each step Euler’s theorem supplies a common exponent that rules out new primes. It proves the infinite extension without certifying the paper’s separate quantitative lcm estimate.

## Additional results in version 5

| Module | Checked result |
| --- | --- |
| Period | Finite support of the transform is equivalent to an initial power-of-two period. Both bits recur arbitrarily far along odd indices. |
| BoundedCube | A common stride divides the least common multiple of the integers below the bound. The constructed highs preserve every prime submask. |
| Greedy | Any separating ordered family of linear rows yields a basis. The sum of context widths is the exact fixed storage minimum. |
| ContextLaw and PacketCRT | Distribution, inversion, generating identity, total width and intersection convolution for the complete residue period. |
| CarrySum | Direct weighted products of two finite arrays equal the corresponding regrouped sum with the carry. |
| TailBudget | Under a heavy-block estimate, constants and an upper bound on block length, the cost of the exceptions is bounded by the initial prefactor divided by the square of the word length. |

## Publication boundary

### What is unconditional?

For every natural N, `Certified.unconditional` proves that `Certified.primes N` is strictly increasing and contains exactly the primes at most N. The executable uses raw form parity proposals with four packets of eight positions, an independent sieve count, membership checks and a sieve fallback. The guard works even with arbitrary proposals by `Certified.allGuesses`. The theorem makes no claim about the correctness of raw parity by itself. After building, run the regression examples with

```bash
lake env lean --run tests/Regression.lean
```

### What remains conditional?

`EulerParity.fromNorm` proves the odd-moment enumeration conclusion from the integer hypothesis `EulerParity.normCount`. This input equates three finite Euler expansions to three copies of the square count plus twice the representation count. The proof checks the reduction of the integer counts to parity, including square multiplicities, prime powers and the three splitting classes. The geometric norm counts are still imported mathematics. The arithmetic evaluator in this proof specifies a direct finite sum.


`Syndromes.oddScan` proves sorted, exact enumeration for the odd-moment model under `Channel.parity N`, positive dimensions, the block-size condition and distinct nonzero field labels. The parity hypothesis equates the three quadratic-form sums to the prime-power representation sum at every input through N. `Channel.split` removes the small-prime terms and separates the contribution of 2. `Syndromes.encoding` then derives the required correction equation. The proof uses a direct sum over possible sources and sieve-based prefix totals. A fast implementation still needs an efficient evaluator and its cost proof.

`Exponent.classicalBound` constructs an odd squarefree block length from the wheel lemma and bounds the rounded dimensions. It sums the costs over a finite set of levels under explicit bounds on level count, aggregate length, multiplication cost and remaining work. `Exponent.exponent` and `Exponent.versusSeven` give unconditional little-o comparisons for the logarithmic factor.

`Energy.density` reduces the density problem to a uniform second-moment bound on disjoint blocks of the signed sum, including the final truncated block. This estimate remains unproved.


`Certified.exactCount` derives totals including endpoint truncation. `Certified.scanWithCounts` uses this construction for the correction scan. `Forward.later` proves strict ordering and the exponent restriction. `Forward.scan` needs the representation identity, support and cutoff of the correction stream and a light decoder. The fast scan uses a mathematical decoder defined by choice. Verification of the executable reference does not transfer a speed guarantee to it.

`Growth.theta` proves the asymptotic comparison with N divided by the floor of log base two. Its ledger includes explicit per-component bounds, the heavy-block tail and a fallback budget. It also requires a printing lower bound. `Growth.sufficient` derives the fallback budget from an exponent inequality. The project does not construct the required ledger for the external algorithms.

`Bias.densityLimit` proves an equivalence with cancellation of a signed sum. No proof of the cancellation estimate is included.

The accounting module bounds total work from explicit inequalities for preparation, scanning, arithmetic, output and the heavy-block tail. The restricted cost theorem proves the explicit lower inequality under the sufficient tail budget. The near-primorial proof proves the interval, factor restrictions and sharpness. The residue-density estimate, matching asymptotic upper bounds, external convolution and counting algorithms, and full word-RAM complexity remain outside the checked results. The infinite-kernel proofs exclude finite machines reading padded digits least significant first. Christol’s theorem remains external. The odd-support density in S8.1 remains a conjecture.

The companion coverage table distinguishes formal statements, remaining assumptions, finite tests and paper proofs. The declaration count includes supporting lemmas. It is not a count of manuscript results.
