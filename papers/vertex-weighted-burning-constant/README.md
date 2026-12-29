# The sharp asymptotic constant for vertex-weighted graph burning

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Reproduction archive](reproduction.zip) · [Release checksums](SHA256SUMS)

**Result.** The time to burn an n-vertex connected graph with positive integer vertex delays bounded by W is at most ⌈(4/√15)√(nW)⌉ + 95. Yu’s matching lower bound gives the sharp asymptotic constant 4/√15. This does not claim that 95 is optimal or settle the finite classical unweighted burning conjecture.
ceil+95). Yu’s matching lower bound gives the sharp asymptotic constant (4/sqrt{15}). This does not claim that 95 is optimal or settle the finite classical unweighted burning conjecture.

**Original question and prior work.** [Tianxing Yu, arXiv:2612.24508v1, Question 5.1](https://arxiv.org/html/2612.24508v1#S5) gives the lower bound. [Wu–Lu, arXiv:2608.18967v1, Theorem 1.3](https://arxiv.org/abs/2608.18967v1) provides the metric-tree cover bound used for the high phases. The new upper bound uses a finite exact phase atlas and a two-step rounding transfer from fractional covers to integer schedules.

**Review and reproducibility.** Jaime Nistal directed the work; AI assisted in the proofs, code, exposition and internal reviews. This is a computer-assisted preprint, neither human peer-reviewed nor Lean-formalized. The archive includes the mathematical phase arguments, exact verification scripts, and numerical receipts. Independent AI reviewers checked the rounding transfer, the analytic tails and phase coverage. For the upper endpoint of phase 15 the metric bound explicitly covers order 210.

Check the deposit with `sha256sum -c SHA256SUMS`. Rebuild the paper with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. After extracting the archive, use Python 3 with NumPy/SciPy and Node 20+. Read the proof and run:

```sh
sha256sum -c SHA256SUMS
python3 checks/replay.py 2
python3 checks/replay.py controls
python3 checks/replay.py
```

The full replay may take substantially longer than the controls. Phase 14 and phase 15 can also be replayed independently with `node checks/large.cjs 14 22 194` and `node checks/large.cjs 15 24 209`. The finite checks do not replace the analytic reduction and tails.
