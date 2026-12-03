# Exact adaptive PPT-preserving-assisted capacity of general Platypus channels

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every normalized finite nonnegative profile, the unique scalar water-filling root gives exact operational PPT-preserving-assisted quantum capacity and uniform strong converse over arbitrary adaptive protocols. The unassisted capacity remains open.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`f907bda05cb2fa4a40ab213443139dceffd6444c`](https://github.com/n1stal/conjecture-lab/tree/f907bda05cb2fa4a40ab213443139dceffd6444c)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/f907bda05cb2fa4a40ab213443139dceffd6444c/PalomarPackages/PlatypusAllProfile/Solution.lean)
- [Paper (PDF)](../papers/platypus-ppt-capacity/paper.pdf) · [LaTeX source](../papers/platypus-ppt-capacity/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/f907bda05cb2fa4a40ab213443139dceffd6444c/PalomarPackages/PlatypusAllProfile/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47227173658)

## Original source and attribution
- [Generalized Platypus channel Eq. (30) and related bounds](https://doi.org/10.1109/TIT.2023.3245985)

## Statement and platform acknowledgements
- [Leditzky and coauthors](https://doi.org/10.1109/TIT.2023.3245985) — Original generalized channel and prior bounds. Full prior-work and source acknowledgements are in the pinned proof and paper.
- [Wang–Duan](https://arxiv.org/abs/1606.09421v3) — Prior uniform two-label resource and PPT distillation. Known two-label rate and witness; no novelty claim for that special case.

## Earlier verified versions
- Canonical public proof and manuscript before independent hosted registry-port check: [proof](https://github.com/n1stal/conjecture-lab/blob/7a99bd59d713afd0f1091fbfd01f8f6b87fa25d3/research/platypus-ppt-capacity/MATHEMATICAL-PROOF-AUDITED.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/None)

## Lean declarations

- `PlatypusPPT.General.palomar_main_result`

## Cite this result

```bibtex
@misc{nistal2026platypuspptcapacity,
  author = {Nistal, Jaime},
  title = {{Exact adaptive PPT-preserving-assisted capacity of general Platypus channels}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/f907bda05cb2fa4a40ab213443139dceffd6444c},
  note = {Conjecture Lab, source commit f907bda05cb2fa4a40ab213443139dceffd6444c; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
