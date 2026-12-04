# Exact adaptive and collective pure-state discrimination error prefactors

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every equiprobable m-state pure ensemble with common overlap modulus 0<r<1 and arbitrary complex phases, the actual collective error normalized by r^(2N) converges to (m−1)/4, and the actual fresh-copy adaptive local error has liminf at least (m−1)^2/4. When r≤1/(m−1), the local limit equals (m−1)^2/4 exactly, so the local/collective ratio tends to m−1. Actual full tensor-copy Born model and arbitrary finite complete PSD matrix POVMs. Fresh strict 24-module replay all byte-identical, standard axioms, independent raw audit. Prior Zhang trine counterexample credited. The accompanying all-prior ratio-one classification is mathematical only, not a formal resolution or a first disproof of IQOQI31.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`8f6aec6d8d986addf415e949fc521f91ad3cd8bd`](https://github.com/n1stal/conjecture-lab/tree/8f6aec6d8d986addf415e949fc521f91ad3cd8bd)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/8f6aec6d8d986addf415e949fc521f91ad3cd8bd/research/pure-discrimination-prefactors/lean/PurePhaseSolution.lean)
- [Paper (PDF)](../papers/pure-discrimination-prefactors/paper.pdf) · [LaTeX source](../papers/pure-discrimination-prefactors/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/8f6aec6d8d986addf415e949fc521f91ad3cd8bd/research/pure-discrimination-prefactors/README.md)

## Original source and attribution
- [IQOQI Vienna open problem 31, local versus collective strategies; exact phase-independent uniform equi-overlap family](https://oqp.iqoqi.oeaw.ac.at/)

## Statement and platform acknowledgements
- [IQOQI Vienna open problems](https://oqp.iqoqi.oeaw.ac.at/) — Original local versus collective discrimination question. Problem 31; prior trine counterexample credited in the manuscript.

## Lean declarations

- `PurePrefactor.pure_equi_matrix_actual_full`
- `PurePrefactor.pure_equi_matrix_actual_all_lower`
- `PurePrefactor.pure_negative_matrix_actual_full`

## Cite this result

```bibtex
@misc{nistal2026purediscriminationprefactors,
  author = {Nistal, Jaime},
  title = {{Exact adaptive and collective pure-state discrimination error prefactors}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/8f6aec6d8d986addf415e949fc521f91ad3cd8bd},
  note = {Conjecture Lab, source commit 8f6aec6d8d986addf415e949fc521f91ad3cd8bd; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
