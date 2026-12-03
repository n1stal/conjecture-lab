# Exact correction to a quantum erasure hypercontractivity theorem

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The universal stated c=1 cross-two range in the public author version fails at p=2, q=8, ε=6/7 and diag(1,0), with exact eighth-power values 67/896>56/896. This recovers a prior classical obstruction, not a new classical disproof. Related repaired and extended estimates are mathematical arguments not fully formalized.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`65d13a8534a36a0f5c8bcf094cebfffa40c7e5df`](https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/erasure-hc-correction/lean/FullStatement.lean)
- [Paper (PDF)](../papers/erasure-hc-correction/paper.pdf) · [LaTeX source](../papers/erasure-hc-correction/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/erasure-hc-correction/README.md)

## Original source and attribution
- [Theorems 1.2 and 3.2 Case 1; Eq. (10), public author version](https://arxiv.org/abs/2311.14321v2)

## Statement and platform acknowledgements
- [Bao, Dong, Ou and Yao](https://arxiv.org/abs/2311.14321v2) — Original printed range. Additional prior work and exact citation in the pinned proof and paper.
- [Nair–Wang](https://doi.org/10.1109/ISIT.2016.7541363) — Prior classical obstruction. The exact displayed quantum theorem correction recovers their prior classical obstruction; no novel classical disproof claimed. Full citation in paper.

## Lean declarations

- `ErasureHC.original_case1_full_false`
- `ErasureHC.exact_source_witness`

## Cite this result

```bibtex
@misc{nistal2026erasurehccorrection,
  author = {Nistal, Jaime},
  title = {{Exact correction to a quantum erasure hypercontractivity theorem}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df},
  note = {Conjecture Lab, source commit 65d13a8534a36a0f5c8bcf094cebfffa40c7e5df; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
