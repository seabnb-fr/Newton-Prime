# Checks of the external results

The transfer theorems of the article (Theorems 1.1 and 6.1–6.3) are conditional on two preprints. [Harvey, arXiv:2606.22851](https://arxiv.org/abs/2606.22851) supplies Assumption H. [Chen, arXiv:2612.05929v1](https://arxiv.org/abs/2612.05929v1) supplies Assumption C, and its Lemma 1 rests on a third preprint, [OpenAI, "The logarithmic exponent of finite Fourier transforms"](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf) (cited as [9] by Chen). This file records what was checked of Chen's preprint for this release, and what was not.

These checks are not a substitute for peer review of the cited preprints. The other results of the article do not depend on them (Table 1 of the article).

## How the checks were done

On 16 December 2026, Chen's version 1 (3 December 2026, the only version at that date) was read in full from its arXiv HTML page. Each part was refereed step by step: every identity was re-derived, every cost bound was recomputed from the stated parameters, and every statement that can be tested on small parameters was run. Reference [9] was available at the URL above and was read for the statements Chen takes from it.

The tests are collected in [checks/chen_checks.py](checks/chen_checks.py). It uses only the Python standard library, takes about ten seconds, and is part of `bash quick.sh`:

```bash
python3 checks/chen_checks.py
```

Each group compares Chen's construction with a direct computation. Most groups also include a negative control: one ingredient is removed and the check must then fail. This shows the test can actually detect an error.

## Results by part

| Part of Chen | Used by the article as | Verdict | Remarks |
| --- | --- | --- | --- |
| §2 Block encodings | (C1) | Correct | The parity identity is Harvey's Theorem 2.6, tested here for all odd u < 200,000. Chen's power-sum code is injective and one-sided, tested exhaustively for B ≤ 15. |
| §3 Computing the encodings | (C1) | Correct | Vertical evaluation, horizontal products with carries, interpolation, unpacking and layout transpose all re-derive. A toy instance of the pipeline matches direct block syndromes. The cost bounds follow from the stated parameters. Minor: the leaf step of the restricted difference must toggle only pairs whose a² and 4b² lie in the same leaf; Chen leaves this implicit. |
| §4 Corrections, decoding, verification | (C1), with Harvey's Theorem 8.2 | Correct | The invariant and the fallback rule are tested by a full sweep: fallbacks occur exactly at heavy blocks. Minor: the constants must be chosen in order, first the constant c of W, then C_R > 4c. The interval written (n, n) should read (√n, n); this may be a rendering error of the HTML version. |
| §5 Exact counts at all boundaries | (C3) | Correct | Every identity re-derives, and the full procedure is exact at all 257 tested boundaries. Minor: Chen does not give explicit constants; C₀ = 3, M = ⌈T log₂ n⌉ + C₀w + 2 and D₀ = ⌈n((C₀+2)w + 6)/T⌉ work for large n. The cost bound needs W to grow faster than every power of w, which the article's choice of W satisfies. |
| §6 Classical alternative | Comparison for Theorem 6.2 | Correct | The (log log n)⁷ bound re-derives, with each of the seven factors accounted for. It does not use Lemma 1 or [9]. Minor: the O(1)-delay argument needs explicit instruction-level interleaving. |
| App. A, Lemma 1 | (C2), sharp bound only | Conditional; one gap | See below. |

### Lemma 1 and reference [9]

- **Correct:** every self-contained step of the proof. This covers the parameter chain, the splitting of X^m − 1, the half-radix packing, the CRT tensor decomposition and the reduction of a field multiplication to three F₂ convolutions. The size recurrence also closes at exponent 5/8, but only with very large constants.
- **External, not verified:** the circuit size bound. It is [9, Theorem 7.1], which states that circuits of size O(n(log n)^α) exist for every α > 1/2. That theorem rests on [9, Theorems 4.1 and 5.1 and Lemma 6.1], which were read but not verified.
  - The README of the repository that hosts [9] states that its manuscripts were produced by an internal OpenAI model.
  - The formalization scope listed there does not include Theorem 7.1.
- **Gap:** the construction time. Lemma 1 also asserts a deterministic construction of the circuits in O(L polylog L) word operations. [9, Theorem 7.1] is an existence statement, and the construction is only sketched in Chen's appendix.

The article states the construction time as part of Assumption (C2). Only the sharp bound (Theorem 6.1, and the sharp part of Theorem 6.3) depends on it. The classical refinement (Theorem 6.2) uses neither Lemma 1 nor [9].

## How the article uses Chen

The article makes two claims about how Chen's argument applies to its codes and block sizes. Both were checked against Chen's text.

1. **Only a few properties of the block length B are used.** Chen uses the primorial-prefix property only to estimate ρ(B)/B and to bound the size lost to the next prime. Otherwise the argument needs only that B is odd, squarefree and divides W. The check found that the size loss also enters Chen's main regime, through B = w^{3/4+o(1)}, and the article's wording was corrected accordingly.
2. **The small-block code enters the horizontal stage only through the bit masks of its single-position images, combined linearly.** This is true. Elsewhere the code enters only through:
   - its injectivity on light supports;
   - its width;
   - its single-position masks in the corrections.

   These are exactly the hypotheses of Theorem 6.3.

## Not checked

- Harvey's preprint. Theorem 2.6 was tested numerically, and the formal project derives it from an explicit norm-count hypothesis. Theorem 8.2 was not checked.
- Theorems 4.1 and 5.1 and Lemma 6.1 of [9], or its Lean code.
- The asymptotic cost bounds, beyond re-deriving them from the stated parameters.
- The standard results Chen cites: Shoup's irreducible polynomials, Cantor–Kaltofen multiplication, AKS, and the Baker–Harman–Pintz gap bound.
