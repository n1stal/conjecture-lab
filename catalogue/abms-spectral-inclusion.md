# Absolute negativity does not imply absolute k-reduction

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every 2≤k<m≤n an explicit density state has negativity strictly below (k−1)/2 after every global unitary and fails the k-reduction criterion. Full-rank witnesses exist; no positive dimension-free negativity cap suffices for any fixed k≥1. The earlier ordinary non-FS result is credited.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`8331bc4520cd913083b6597d58aeb7ec9c20340c`](https://github.com/n1stal/conjecture-lab/tree/8331bc4520cd913083b6597d58aeb7ec9c20340c)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/8331bc4520cd913083b6597d58aeb7ec9c20340c/PalomarPackages/ABMSSpectralInclusion/Solution.lean)
- [Paper (PDF)](../papers/abms-spectral-inclusion/paper.pdf) · [LaTeX source](../papers/abms-spectral-inclusion/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/8331bc4520cd913083b6597d58aeb7ec9c20340c/PalomarPackages/ABMSSpectralInclusion/PROOF-MATHEMATICAL.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47225763553)

## Original source and attribution
- [Section 5.4, open spectral inclusion](https://arxiv.org/abs/2604.02420v4)

## Statement and platform acknowledgements
- [Abellanet-Vidal, Müller-Rigat, Rico and Sanpera](https://arxiv.org/abs/2604.02420v4) — Original spectral question. Additional prior work and exact citation in the pinned proof and paper.
- [The Omega Institute](https://www.trureturing.org/research/abellanet-vidal-muller-rigat-rico-sanpera-2026-negativity-reduction-inclusion/) — Earlier ordinary non-FS counterexample, not spectral. Additional prior work and exact citation in the pinned proof and paper.

## Earlier verified versions
- Canonical public proof and manuscript before independent hosted registry-port check: [proof](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/abms-spectral-inclusion/PROOF-MATHEMATICAL.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/None)

## Lean declarations

- `AbsoluteNegativity.spectral_inclusion_false_every_dim`
- `AbsoluteNegativity.full_rank_spectral_counterexample`
- `AbsoluteNegativity.state_absolute_negativity_strict`
- `AbsoluteNegativity.no_positive_dimension_free_cap`

## Cite this result

```bibtex
@misc{nistal2026abmsspectralinclusion,
  author = {Nistal, Jaime},
  title = {{Absolute negativity does not imply absolute k-reduction}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/8331bc4520cd913083b6597d58aeb7ec9c20340c},
  note = {Conjecture Lab, source commit 8331bc4520cd913083b6597d58aeb7ec9c20340c; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
