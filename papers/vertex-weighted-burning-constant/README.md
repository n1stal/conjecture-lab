# The sharp asymptotic constant for vertex-weighted graph burning with a bounded additive error

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Reproduction archive](reproduction.zip) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** [Blake Stone’s manuscript of 22 December 2026](https://github.com/blakestone-x/math/blob/7e853d84c348cce0414ab1ce4905b31c104bdd4b/Weighted-Graph-Burning/exact-constant-1505/Exact-weighted-burning-asymptotic-constant.tex) already answers Yu’s question: the extremal asymptotic constant is 4/√15. The [sniper repository](https://github.com/FlareZ123/sniper/blob/8e7f42b0fd1883685224180aab0aba6f04540e52/problems/vertex-weighted-burning-conjecture/im-results/double-pendant-arms-agent46.md) had the family that gives the lower bound on 5 December 2026. We missed both in our 29 December edition, which is [kept here](https://github.com/n1stal/conjecture-lab/tree/288a2bb80f97569536228206575f602f418b11e6/papers/vertex-weighted-burning-constant). What this paper adds is the sharp leading constant together with a fixed additive error, for all n and W. Yu had such a bound with leading constant about 1.2876 and additive error 1.

**Result.** The time to burn an n-vertex connected graph with positive integer vertex delays bounded by W is at most ⌈(4/√15)√(nW)⌉ + 95. The leading term is sharp, by the lower bound of the sniper repository and, later, of Yu. This does not claim that 95 is optimal or settle the finite classical unweighted burning conjecture.

**Original question and prior work.** [Tianxing Yu, arXiv:2612.24508v1, Question 5.1](https://arxiv.org/html/2612.24508v1#S5) gives the lower bound. [Wu–Lu, arXiv:2608.18967v1, Theorem 1.3](https://arxiv.org/abs/2608.18967v1) provides the metric-tree cover bound used for the high phases. The new upper bound uses a finite exact phase atlas and a two-step rounding transfer from fractional covers to integer schedules.

**Review and reproducibility.** Jaime Nistal directed the work; AI assisted in the proofs, code, exposition and internal reviews. This is a computer-assisted preprint, neither human peer-reviewed nor Lean-formalized. The archive includes the mathematical phase arguments, exact verification scripts, and numerical receipts. Independent AI reviewers checked the rounding transfer, the analytic tails and phase coverage. For this edition an independent AI reader compared the new credits with the cited sources, and we corrected the errors it found. For the upper endpoint of phase 15 the metric bound explicitly covers order 210.

Check the deposit with `sha256sum -c SHA256SUMS`. This edition was built with `SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted paper.tex` (Tectonic 0.17.0). After extracting the archive, use Python 3 with NumPy/SciPy and Node 20+. Read the proof and run:

```sh
sha256sum -c SHA256SUMS
python3 checks/replay.py 2
python3 checks/replay.py controls
python3 checks/replay.py
```

The full replay may take substantially longer than the controls. Phase 14 and phase 15 can also be replayed independently with `node checks/large.cjs 14 22 194` and `node checks/large.cjs 15 24 209`. The finite checks do not replace the analytic reduction and tails.
