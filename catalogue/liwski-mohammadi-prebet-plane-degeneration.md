# Liwski–Mohammadi–Prébet maximal finite-plane matroid degenerations

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Full four-family maximal proper weak-order degeneration classification for every finite projective plane and affine plane of order≥3; includes non-Desarguesian planes, exact labelled counts and order-two affine correction (four coloop degenerations). The projective no-rainbow three-color lemma is earlier work (Bérczi–Schwarcz–Yamaguchi, Theorem 3.7); the affine extension and maximal weak-degeneration argument are separate.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`6d731b415b8ff4ca5aeaea04d2777006dd12523d`](https://github.com/n1stal/conjecture-lab/tree/6d731b415b8ff4ca5aeaea04d2777006dd12523d)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/6d731b415b8ff4ca5aeaea04d2777006dd12523d/PalomarPackages/PlaneDegeneration/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/6d731b415b8ff4ca5aeaea04d2777006dd12523d/PalomarPackages/PlaneDegeneration/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47061782799)

## Original source and attribution
- [Conjecture 7.5](https://arxiv.org/abs/2504.16632v2)

## Statement and platform acknowledgements
- [Kristóf Bérczi, Tamás Schwarcz and Yutaro Yamaguchi](https://arxiv.org/html/1911.10485v2#S3.SS3) — Prior projective-plane classification. Theorem 3.7 already proves the no-rainbow three-color singleton or line-complement classification in arbitrary finite projective planes; our Section 2 is an independent reproof, not a new projective coloring theorem. The affine extension is separately proved. Thanks to Fatemeh Mohammadi for pointing to this reference.

## Earlier verified versions
- Original verified proof before exact 2020 projective-coloring attribution correction: [proof](https://github.com/n1stal/conjecture-lab/blob/d0cb5a8a4659eec8ed8fd198ea05f70bfa0372da/PalomarPackages/PlaneDegeneration/PROOF.md) · [hosted check](https://github.com/n1stal/conjecture-lab/actions/runs/46856077219)

## Lean declarations

- `PlaneDeg.liwski_mohammadi_prebet_conjecture_7_5`
- `PlaneDeg.liwski_mohammadi_prebet_affine_order_two`

## Cite this result

```bibtex
@misc{nistal2026liwskimohammadiprebetplanedegeneration,
  author = {Nistal, Jaime},
  title = {{Liwski–Mohammadi–Prébet maximal finite-plane matroid degenerations}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/6d731b415b8ff4ca5aeaea04d2777006dd12523d},
  note = {Conjecture Lab, source commit 6d731b415b8ff4ca5aeaea04d2777006dd12523d; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
