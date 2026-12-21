# Symmetric quantum signal processing: counterexamples to both global iterative convergence guarantees

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full negative answers to the two global maximal-solution convergence questions in Open Quantum Problems A38. Newton fails for admissible even targets of arbitrarily small sup norm: the first true update reaches physical response 1 and the second Jacobian solve is inconsistent. Zero-start fixed-point iteration has an admissible even degree-six target whose physical matrix sequence cannot approach the normalized maximal solution, even along a subsequence or wrapped phase lifts. Fresh strict 63-module source-only replay, actual complex matrices and unique Chebyshev coefficient map, standard axioms only, two independent raw mathematical audits. No residual divergence claim for FPI, and no claim against damping or alternative algorithms. Prior numerical FPI failures credited.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`fb47c5b20d27165dfd1f417dcef00d1fc4e347b7`](https://github.com/n1stal/conjecture-lab/tree/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7/research/a38-qsp-iterations/lean/FPIRawStatement.lean)
- [Paper (PDF)](../papers/a38-qsp-newton/paper.pdf) · [LaTeX source](../papers/a38-qsp-newton/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7/research/a38-qsp-iterations/README.md)

## Original source and attribution
- [Lin ICM 2026 §9; Dong–Lin–Ni–Wang arXiv:2307.12468 Algorithm 3.1 and 2209.10162 Algorithm 1; OQP A38 both branches](https://arxiv.org/abs/2510.00443v2)

## Statement and platform acknowledgements
- [Lin Lin](https://arxiv.org/abs/2510.00443v2) — Original ICM open Newton convergence question. ICM 2026 §9, DOI 10.1137/25M1806120; original Newton question.
- [Dong, Lin, Ni and Wang](https://arxiv.org/abs/2307.12468v1) — Exact symmetric QSP algorithm and definitions. Algorithm 3.1, physical phase convention and coefficient map; prior ℓ¹ guarantees credited.
- [Open Quantum Problems](https://openquantumproblems.com/p/A38) — A38 question catalogue. Both original global convergence branches to the maximal solution are addressed; other solvers and residual convergence are not claimed.
- [Dong, Lin, Ni and Wang](https://arxiv.org/abs/2209.10162v3) — Original fixed-point iteration and proven small-coefficient regime. Algorithm 1; half-step and zero start, prior ℓ¹ guarantee retained.
- [Ni and Ying](https://arxiv.org/abs/2410.06409v2) — Prior numerical FPI failure in coherent regime. Numerical failures credited; new theorem distinguishes exact maximal-branch separation.

## Earlier verified versions
- Original Newton-only paper and strict proof (immutable): [proof](https://github.com/n1stal/conjecture-lab/blob/91ffd3eec56c337974d175d146fde7cf0c79a673/research/a38-qsp-newton/README.md) · [paper](https://github.com/n1stal/conjecture-lab/blob/91ffd3eec56c337974d175d146fde7cf0c79a673/papers/a38-qsp-newton/paper.pdf)
- Independent hosted comparison of the literal Newton convergence counterexample: [proof](https://github.com/n1stal/conjecture-lab/blob/ab3dc274a39f0982475c73ca3077025f01cac033/PalomarPackages/A38QSPNewton/ORIGINAL-README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47277406440)

## External citations received
- [Open Quantum Problems contributor record, A38](https://github.com/jpbruneton/open_quantum_problems/blob/91e8a437c4ca4aa2ff5b941fd4fde64276442927/app/data/contributions.js#L79-L86) (verified 2026-12-20). The catalogue references the frozen bundle for both zero-start iteration counterexamples. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7/research/a38-qsp-iterations).
- [Open Quantum Problems literature update, 2026-12-04](https://github.com/jpbruneton/open_quantum_problems/blob/91e8a437c4ca4aa2ff5b941fd4fde64276442927/docs/reviews/2026-12-04-literature-update.md#L15) (verified 2026-12-20). The literature note links the frozen bundle and describes its examination of the paper and Lean files. External reference, not peer review. [Original citation target](https://github.com/n1stal/conjecture-lab/tree/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7/research/a38-qsp-iterations).

## Lean declarations

- `A38.newton_failure_arbitrarily_small`
- `A38FPI.fpi_failure_physical_maximal_degree_six`
- `A38FPIRegistry.palomar_fpi_result`

## Cite this result

```bibtex
@misc{nistal2026a38qspnewton,
  author = {Nistal, Jaime},
  title = {{Symmetric quantum signal processing: counterexamples to both global iterative convergence guarantees}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/fb47c5b20d27165dfd1f417dcef00d1fc4e347b7},
  note = {Conjecture Lab, source commit fb47c5b20d27165dfd1f417dcef00d1fc4e347b7; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
