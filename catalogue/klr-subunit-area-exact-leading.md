# Exact leading asymptotics of subunit polynomial lemniscate area

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every fixed real 0<t<1, the infimum actual planar Lebesgue area of strict modulus-t sublevels of monic complex degree-n polynomials with roots in the closed unit disk, multiplied by n, converges to −π log(1−t²). The same exact limit holds with unit-circle roots. This proves the original 2025 fixed-subunit order conjecture, with the exact multiplier. The genuine inverse-fiber area formula and exact integrated kernel are also Lean-verified; no unit-level or varying-level result is claimed in this edition.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`a617fb8baa9c7025b00a22921a7f5959b1f89f1f`](https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/klr-subunit-area-exact-leading/source/KLRLeadingFinal.lean)
- [Paper (PDF)](../papers/klr-subunit-area-exact-leading/paper.pdf) · [LaTeX source](../papers/klr-subunit-area-exact-leading/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/a617fb8baa9c7025b00a22921a7f5959b1f89f1f/research/klr-subunit-area-exact-leading/STATEMENTS.md)

## Original source and attribution
- [Krishnapur–Lundberg–Ramachandran, On the area of polynomial lemniscates (2025), §6.3](https://arxiv.org/abs/2503.18270v1)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://arxiv.org/abs/2503.18270v1) — Original statement and attribution. Krishnapur–Lundberg–Ramachandran, On the area of polynomial lemniscates (2025), §6.3; see manuscript bibliography and proof-package credits.

## Lean declarations

- `KLR2025.leading_exact_area_formula`
- `KLR2025.leading_kernel_integral`
- `KLR2025.klr_fixed_subunit_exact_leading`
- `KLR2025.klr_fixed_subunit_exact_leading_circle`

## Cite this result

```bibtex
@misc{nistal2026klrsubunitareaexactleading,
  author = {Nistal, Jaime},
  title = {{Exact leading asymptotics of subunit polynomial lemniscate area}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/a617fb8baa9c7025b00a22921a7f5959b1f89f1f},
  note = {Conjecture Lab, source commit a617fb8baa9c7025b00a22921a7f5959b1f89f1f; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
