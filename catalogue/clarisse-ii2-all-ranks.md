# Clarisse Conjecture II.2: optimal Schmidt witnesses

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The symmetric diagonal filtered reduction-witness optimality assertion is false at every Schmidt rank k≥2. Exact physical counterexamples include a continuum for k≥3 and a rank-two four-level state. Not the universal II.1 or multi-copy distillability question.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3`](https://github.com/n1stal/conjecture-lab/tree/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/clarisse-II2-all-ranks/Solution.lean)
- [Paper (PDF)](../papers/clarisse-ii2-all-ranks/paper.pdf) · [LaTeX source](../papers/clarisse-ii2-all-ranks/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/clarisse-II2-all-ranks/PROOF-MATHEMATICAL.md)

## Original source and attribution
- [Conjecture II.2 (2005; published 2006); thesis Conjecture 2.4.2](https://arxiv.org/abs/quant-ph/0512012v1)

## Statement and platform acknowledgements
- [Lieven Clarisse](https://arxiv.org/abs/quant-ph/0512012v1) — Original conjecture and normalization. Full prior-work and source acknowledgements are in the pinned proof and paper.

## Related proofs of the same original problem
- [Combined problem record](problems/clarisse-schmidt-balls.md)

## Lean declarations

- `ClarisseII2.clarisse_conjecture_II2_false`
- `ClarisseII2All.clarisse_II2_normalized_counterexample_all_k`
- `ClarisseII2All.clarisse_II2_rank_two_counterexample`

## Cite this result

```bibtex
@misc{nistal2026clarisseii2allranks,
  author = {Nistal, Jaime},
  title = {{Clarisse Conjecture II.2: optimal Schmidt witnesses}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3},
  note = {Conjecture Lab, source commit 7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
