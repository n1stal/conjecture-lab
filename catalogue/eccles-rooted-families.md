# Eccles: two conjectures on simply rooted set families

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The numbered root-count weight conjecture is false, with an infinite family of exact violations m/7. The unnumbered dimension-free stability conjecture holds for every finite simply rooted family with ε=1/16 and δ=1/10000, using the literal colex segment. Both author-preprint statements are checked; no claim about the distinct Frankl half-frequency conjecture.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`65d13a8534a36a0f5c8bcf094cebfffa40c7e5df`](https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/eccles-rooted-families/lean/EcclesPolygonLiteralEndpoint.lean)
- [Paper (PDF)](../papers/eccles-rooted-families/paper.pdf) · [LaTeX source](../papers/eccles-rooted-families/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df/research/eccles-rooted-families/README.md)

## Original source and attribution
- [Section 7, p. 19 (2013 author preprint; journal DOI 10.1017/S0963548315000176)](https://arxiv.org/abs/1311.2298)

## Statement and platform acknowledgements
- [Tom Eccles](https://arxiv.org/abs/1311.2298) — Original conjectures and rooted compression. Additional prior work and exact citation in the pinned proof and paper.

## Related proofs of the same original problem
- [Combined problem record](problems/eccles-union-closed-weight-stability.md)

## Lean declarations

- `EcclesConj1.conjecture_false`
- `EcclesConj1.amplified_violation_exact`
- `EcclesDimensionFree.PolygonFinal.original_dimension_free_literal`

## Cite this result

```bibtex
@misc{nistal2026ecclesrootedfamilies,
  author = {Nistal, Jaime},
  title = {{Eccles: two conjectures on simply rooted set families}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/65d13a8534a36a0f5c8bcf094cebfffa40c7e5df},
  note = {Conjecture Lab, source commit 65d13a8534a36a0f5c8bcf094cebfffa40c7e5df; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
