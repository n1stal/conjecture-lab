# An explicit mode-independent gap above the purity bound for Wigner entropy

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every m≥1 and every Wigner-positive density spectrum on complex L²(R^m), the actual physical Shannon entropy is strictly greater than m ln(2π)+1/4000. Countable normalized orthogonal eigenwaves, arbitrary mixed states, literal Fourier/Wigner integral and exact entropy; strict 19-module isolated replay, only standard axioms. The standard spectral theorem identifies this model with density operators. Stronger 1/960 Shannon and Rényi bounds are independently audited mathematical companions only. Prior fixed-mode gap by He is credited; sharp infimum and attainment remain open.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`c1ab338753503ac6ca86f503cffd0df4557e041e`](https://github.com/n1stal/conjecture-lab/tree/c1ab338753503ac6ca86f503cffd0df4557e041e)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/c1ab338753503ac6ca86f503cffd0df4557e041e/PalomarPackages/F16WignerEntropy/Solution.lean)
- [Paper (PDF)](../papers/f16-wigner-entropy/paper.pdf) · [LaTeX source](../papers/f16-wigner-entropy/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/c1ab338753503ac6ca86f503cffd0df4557e041e/PalomarPackages/F16WignerEntropy/ORIGINAL-README.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47252833372)

## Original source and attribution
- [Van Herstraeten–Cerf–Chabaud arXiv:2609.24670v1 Discussion and outlook; Open Quantum Problems F16 minimal explicit positive gap](https://arxiv.org/abs/2609.24670)

## Statement and platform acknowledgements
- [Van Herstraeten–Cerf–Chabaud](https://arxiv.org/abs/2609.24670) — Original Wigner entropy discussion and open lower-bound question. The vacuum-minimality conjecture is already refuted; this is a uniform gap above the purity floor.
- [Dias–Prata](https://arxiv.org/abs/2303.10531) — Prior purity entropy bound. Universal m ln(2π) lower bound credited.
- [Z. He](https://doi.org/10.5281/zenodo.23630636) — Prior dimension-dependent strict gap. Version 1.7, §9; no first fixed-mode strictness claim.
- [Van Herstraeten–Cerf](https://arxiv.org/abs/2411.05562v2) — Prior outer interference formula. Actual physical normalization derived in Lean.
- [B. Demange](https://doi.org/10.1112/S0024610705006903) — Prior ambiguity-function shifted-product symmetry. Credited and rederived.
- [Open Quantum Problems](https://openquantumproblems.com/p/F16) — F16 minimal target catalogue. J.-P. Bruneton maintainer; distinct from exact infimum.

## Earlier verified versions
- Canonical public Lean proof and manuscript before hosted independent registry port: [proof](https://github.com/n1stal/conjecture-lab/blob/9fe407ad48d42b0a815adec9eb1c3931c5853387/research/f16-wigner-entropy/README.md)

## Lean declarations

- `F16Registry.palomar_main_result`

## Cite this result

```bibtex
@misc{nistal2026f16wignerentropy,
  author = {Nistal, Jaime},
  title = {{An explicit mode-independent gap above the purity bound for Wigner entropy}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/c1ab338753503ac6ca86f503cffd0df4557e041e},
  note = {Conjecture Lab, source commit c1ab338753503ac6ca86f503cffd0df4557e041e; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
