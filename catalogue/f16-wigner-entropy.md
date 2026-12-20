# An explicit mode-independent gap above the purity bound for Wigner entropy

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every m≥1, every Wigner-positive countable normalized orthogonal complex L² density spectrum has actual physical Shannon entropy >m ln(2π)+1/960; for every real 0<α<2 the physical Rényi entropy is >m ln(2π)+(2−α)/4000. Literal Fourier/Wigner integrals and extended moment inequality, including infinite moments and α=1; fresh 30-module isolated strict replay, original19 byte-identical, standard axioms only. Independent raw semantic audit passed. Standard spectral theorem identifies the model with all trace-class density operators. Prior fixed-mode gap by He credited; sharp infimum and attainment remain open. The canonical source was checked locally in Lean. Separate hosted comparisons passed for the earlier Shannon bound and for the strengthened Shannon and Rényi bounds.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`952df286518bed32284afa226f1fffac3f3e5a40`](https://github.com/n1stal/conjecture-lab/tree/952df286518bed32284afa226f1fffac3f3e5a40)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/952df286518bed32284afa226f1fffac3f3e5a40/research/f16-wigner-entropy/strengthened-v2/lean/StrongSolution.lean)
- [Paper (PDF)](../papers/f16-wigner-entropy/paper.pdf) · [LaTeX source](../papers/f16-wigner-entropy/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/952df286518bed32284afa226f1fffac3f3e5a40/research/f16-wigner-entropy/strengthened-v2/README.md)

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
- Earlier verified Shannon 1/4000 proof and independent registry checker: [proof](https://github.com/n1stal/conjecture-lab/blob/c1ab338753503ac6ca86f503cffd0df4557e041e/PalomarPackages/F16WignerEntropy/ORIGINAL-README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47252833372) · [paper](https://github.com/n1stal/conjecture-lab/blob/9fe407ad48d42b0a815adec9eb1c3931c5853387/papers/f16-wigner-entropy/paper.pdf)
- Independent hosted mechanical comparison of strengthened Shannon and Rényi theorem: [proof](https://github.com/n1stal/conjecture-lab/blob/69f63ba11fd4dd438957281fe0975068d43630e0/PalomarPackages/F16WignerEntropy/ORIGINAL-README.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/47266585936) · [paper](https://github.com/n1stal/conjecture-lab/blob/952df286518bed32284afa226f1fffac3f3e5a40/papers/f16-wigner-entropy/paper.pdf)

## Lean declarations

- `F16.uniform_entropy_gaps`
- `F16.uniform_shannon_gap_960`
- `F16.uniform_renyi_gap`

## Cite this result

```bibtex
@misc{nistal2026f16wignerentropy,
  author = {Nistal, Jaime},
  title = {{An explicit mode-independent gap above the purity bound for Wigner entropy}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/952df286518bed32284afa226f1fffac3f3e5a40},
  note = {Conjecture Lab, source commit 952df286518bed32284afa226f1fffac3f3e5a40; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
