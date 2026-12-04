# Symmetric quantum signal processing: undamped Newton fails at arbitrarily small target norm

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full negative answer to the Newton branch of Open Quantum Problems A38 and the 2026 Lin ICM global-convergence question. For every ε>0 an admissible nonzero even real polynomial of exact degree 2m has sup norm below min(ε,1), the actual reduced Chebyshev response map satisfies F(0)=0, DF(0)=2I, its unique first Newton step is c/2, the physical complex QSP response equals 1 at x=1/√2, and the next undamped Newton linear system is inconsistent for every direction. Actual matrices, finite Chebyshev sampling inverse, true Fréchet derivative, and explicit Rudin–Shapiro/sideband construction in 13 strict fresh modules, only standard axioms, two independent mathematical and raw audits. No FPI, residual-aware damping, or general solver failure claim.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`91ffd3eec56c337974d175d146fde7cf0c79a673`](https://github.com/n1stal/conjecture-lab/tree/91ffd3eec56c337974d175d146fde7cf0c79a673)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/91ffd3eec56c337974d175d146fde7cf0c79a673/research/a38-qsp-newton/lean/Solution.lean)
- [Paper (PDF)](../papers/a38-qsp-newton/paper.pdf) · [LaTeX source](../papers/a38-qsp-newton/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/91ffd3eec56c337974d175d146fde7cf0c79a673/research/a38-qsp-newton/README.md)

## Original source and attribution
- [Lin Lin, 2026 ICM survey §9; Dong–Lin–Ni–Wang arXiv:2307.12468v1 Algorithm 3.1; OQP A38 Newton branch](https://arxiv.org/abs/2510.00443v2)

## Statement and platform acknowledgements
- [Lin Lin](https://arxiv.org/abs/2510.00443v2) — Original ICM open Newton convergence question. ICM 2026 §9, DOI 10.1137/25M1806120; the Newton branch is refuted, not FPI.
- [Dong, Lin, Ni and Wang](https://arxiv.org/abs/2307.12468v1) — Exact symmetric QSP algorithm and definitions. Algorithm 3.1, physical phase convention and coefficient map; prior ℓ¹ guarantees credited.
- [Open Quantum Problems](https://openquantumproblems.com/p/A38) — A38 question catalogue. Newton-only scope, no FPI claim.

## Earlier verified versions
- Independent hosted comparison of the literal Newton convergence counterexample: [proof](https://github.com/n1stal/conjecture-lab/blob/ab3dc274a39f0982475c73ca3077025f01cac033/PalomarPackages/A38QSPNewton/ORIGINAL-README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47277406440)

## Lean declarations

- `A38.newton_failure_arbitrarily_small`

## Cite this result

```bibtex
@misc{nistal2026a38qspnewton,
  author = {Nistal, Jaime},
  title = {{Symmetric quantum signal processing: undamped Newton fails at arbitrarily small target norm}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/91ffd3eec56c337974d175d146fde7cf0c79a673},
  note = {Conjecture Lab, source commit 91ffd3eec56c337974d175d146fde7cf0c79a673; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
