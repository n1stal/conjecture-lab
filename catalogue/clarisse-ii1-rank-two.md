# Clarisse Conjecture II.1: sharp universal Schmidt-two white-noise radius

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For arbitrary finite bipartite dimensions, every positive trace-one matrix ρ has Schmidt number of I+βρ at most two for −1≤β≤14; 14 is sharp. Also proves both χ=2 criteria of ABMS Conjecture 1, with exact one-copy distillability boundary. The all-k conjecture and multi-copy distillability remain open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`65d13a8534a36a0f5c8bcf094cebfffa40c7e5df`](https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/clarisse-ii1-rank-two/Solution.lean)
- [Paper (PDF)](../papers/clarisse-ii1-rank-two/paper.pdf) · [LaTeX source](../papers/clarisse-ii1-rank-two/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/clarisse-ii1-rank-two/PROOF-MATHEMATICAL.md)

## Original source and attribution
- [Conjecture II.1 (2005/2006); ABMS Conjecture 1, χ=2](https://arxiv.org/abs/quant-ph/0512012)

## Statement and platform acknowledgements
- [Lieven Clarisse](https://arxiv.org/abs/quant-ph/0512012) — Original conjecture. Additional prior work and exact citation in the pinned proof and paper.
- [Abellanet-Vidal, Müller-Rigat, Rico and Sanpera](https://arxiv.org/abs/2604.02420v4) — Original χ=2 question. Additional prior work and exact citation in the pinned proof and paper.

## Related proofs of the same original problem
- [Combined problem record](problems/clarisse-schmidt-balls.md)

## External citations received
- [Explicit Block-Trace Witnesses Against Clarisse's Conjecture II.2 and Quadratic Schmidt Balls Around the Identity, Lluis Eriksson](https://zenodo.org/records/25440379/files/ARR-2026-56MCBVP95J84WR14-v1.pdf#page=2) (verified 2026-12-29). pp. 1–4, 10, 17, 20 · [9] and [10], Remark 6.3. Eriksson compares both the dimension-independent bound and a separate obstruction to optimal witnesses. [Catalogue record](https://conjectures.nist.al/results/clarisse-ii1-rank-two/).
- [Dimension-independent white-noise bounds for Schmidt number, Zi-Ning Ye](https://zenodo.org/records/25679633/files/schmidt-white-noise-bounds-v2.pdf#page=1) (verified 2026-12-29). pp. 1, 11 · [3]. Attributes the sharp coefficient for Schmidt number two to Nistal’s proof. [Catalogue record](https://conjectures.nist.al/results/clarisse-ii1-rank-two/).

## Lean declarations

- `ClarisseK2.clarisse_schmidt_two_white_noise`
- `ClarisseK2.clarisse_sharpness`
- `ClarisseK2.abms_conjecture_one_chi_two`

## Cite this result

```bibtex
@misc{nistal2026clarisseii1ranktwo,
  author = {Nistal, Jaime},
  title = {{Clarisse Conjecture II.1: sharp universal Schmidt-two white-noise radius}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df},
  note = {Conjecture Lab, source commit 65d13a8534a36a0f5c8bcf094cebfffa40c7e5df; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
