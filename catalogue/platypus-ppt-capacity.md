# Exact adaptive PPT-preserving-assisted capacity of general Platypus channels

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every normalized finite nonnegative profile, the unique scalar water-filling root gives exact operational PPT-preserving-assisted quantum capacity and uniform strong converse over arbitrary adaptive protocols. The unassisted capacity remains open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3`](https://github.com/n1stal/conjecture-lab/tree/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/platypus-ppt-capacity/lean/SupportSimulation.lean)
- [Paper (PDF)](../papers/platypus-ppt-capacity/paper.pdf) · [LaTeX source](../papers/platypus-ppt-capacity/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/platypus-ppt-capacity/MATHEMATICAL-PROOF-AUDITED.md)

## Original source and attribution
- [Generalized Platypus channel Eq. (30) and related bounds](https://doi.org/10.1109/TIT.2023.3245985)

## Statement and platform acknowledgements
- [Leditzky and coauthors](https://doi.org/10.1109/TIT.2023.3245985) — Original generalized channel and prior bounds. Full prior-work and source acknowledgements are in the pinned proof and paper.
- [Wang–Duan](https://arxiv.org/abs/1606.09421v3) — Prior uniform two-label resource and PPT distillation. Known two-label rate and witness; no novelty claim for that special case.

## Lean declarations

- `PlatypusPPT.General.profile_capacity_strong`
- `PlatypusPPT.General.profile_capacity`
- `PlatypusPPT.General.rateRoot_unique_nonnegative`

## Cite this result

```bibtex
@misc{nistal2026platypuspptcapacity,
  author = {Nistal, Jaime},
  title = {{Exact adaptive PPT-preserving-assisted capacity of general Platypus channels}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3},
  note = {Conjecture Lab, source commit 7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
