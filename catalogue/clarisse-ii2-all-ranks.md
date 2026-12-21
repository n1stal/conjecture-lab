# Clarisse Conjecture II.2: optimal Schmidt witnesses

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The proposed optimality of symmetric diagonal filtered reduction witnesses fails for every Schmidt-number bound k ≥ 2. Exact counterexamples include a continuum for k ≥ 3 and a four-level input of Schmidt rank four for k = 2. The universal bound in II.1 and multi-copy distillability are separate questions.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`388d60546b4ff0a97bd3067daaceff6c3f9e467c`](https://github.com/n1stal/conjecture-lab/tree/388d60546b4ff0a97bd3067daaceff6c3f9e467c)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/388d60546b4ff0a97bd3067daaceff6c3f9e467c/PalomarPackages/ClarisseII2All/Solution.lean)
- [Paper (PDF)](../papers/clarisse-ii2-all-ranks/paper.pdf) · [LaTeX source](../papers/clarisse-ii2-all-ranks/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/388d60546b4ff0a97bd3067daaceff6c3f9e467c/PalomarPackages/ClarisseII2All/PROOF-MATHEMATICAL.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47224068052)

## Original source and attribution
- [Conjecture II.2 (2005; published 2006); thesis Conjecture 2.4.2](https://arxiv.org/abs/quant-ph/0512012v1)

## Statement and platform acknowledgements
- [Lieven Clarisse](https://arxiv.org/abs/quant-ph/0512012v1) — Original conjecture and normalization. Full prior-work and source acknowledgements are in the pinned proof and paper.

## Related proofs of the same original problem
- [Combined problem record](problems/clarisse-schmidt-balls.md)

## Earlier verified versions
- Canonical public proof and manuscript before independent hosted registry-port check: [proof](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/clarisse-II2-all-ranks/PROOF-MATHEMATICAL.md)

## External citations received
- [Explicit Block-Trace Witnesses Against Clarisse’s Conjecture II.2 and Quadratic Schmidt Balls Around the Identity, Lluis Eriksson (AIRR v1)](https://airr.science/papers/ARR-2026-56MCBVP95J84WR14/versions/v1/) (verified 2026-12-20). Reference 10 cites the all-ranks complementary-projection preprint by its aiXiv identifier. External reference, not peer review. [Original citation target](https://aixiv.online/abs/2612.04103).

## Lean declarations

- `ClarisseII2.clarisse_conjecture_II2_false`
- `ClarisseII2.clarisse_II2_witness_counterexample`
- `ClarisseII2.exact_conjectured_bound`
- `ClarisseII2All.two_amplitude_counterexample`
- `ClarisseII2All.clarisse_II2_normalized_counterexample_all_k`
- `ClarisseII2All.two_pair_rank_two_counterexample`
- `ClarisseII2All.clarisse_II2_rank_two_counterexample`

## Cite this result

```bibtex
@misc{nistal2026clarisseii2allranks,
  author = {Nistal, Jaime},
  title = {{Clarisse Conjecture II.2: optimal Schmidt witnesses}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/388d60546b4ff0a97bd3067daaceff6c3f9e467c},
  note = {Conjecture Lab, source commit 388d60546b4ff0a97bd3067daaceff6c3f9e467c; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
