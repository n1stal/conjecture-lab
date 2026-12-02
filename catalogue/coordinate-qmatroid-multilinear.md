# Exact multilinear representability criterion for coordinate q-matroids

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every finite field, each coordinate cyclic-flat lift of a classical matroid is representable by a matrix rank-metric code of arbitrary width iff the classical matroid is multilinearly representable. Explicit lift and GLJ negative examples for Vámos, Fano odd characteristic and non-Fano characteristic two. Undecidability is a mathematical corollary using the published Kühne–Yashfe theorem, not separately mechanized.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`41c26b53e32102e74c29ae7f752f5eb0566f1cd5`](https://github.com/n1stal/conjecture-lab/tree/41c26b53e32102e74c29ae7f752f5eb0566f1cd5)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/41c26b53e32102e74c29ae7f752f5eb0566f1cd5/PalomarPackages/CoordinateMultilinearLiftV2/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/41c26b53e32102e74c29ae7f752f5eb0566f1cd5/PalomarPackages/CoordinateMultilinearLiftV2/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46942833539)

## Original source and attribution
- [Section 4, Example 4.8 and following open question](https://arxiv.org/abs/2104.06570v3)

## Lean declarations

- `CoordinateMulti.coordinate_multilinear_iff`
- `CoordinateMulti.vamos_q_not_multilinear`
- `CoordinateMulti.fano_q_not_multilinear`
- `CoordinateMulti.nonfano_q_not_multilinear_any_line`
- `CoordinateMulti.liftRank_qrank`
- `CoordinateMulti.liftRank_coordinate`
- `CoordinateMulti.liftRank_coordinateCorresponds`
- `CoordinateMulti.liftRank_multilinear_iff`

## Cite this result

```bibtex
@misc{nistal2026coordinateqmatroidmultilinear,
  author = {Nistal, Jaime},
  title = {{Exact multilinear representability criterion for coordinate q-matroids}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/41c26b53e32102e74c29ae7f752f5eb0566f1cd5},
  note = {Conjecture Lab, source commit 41c26b53e32102e74c29ae7f752f5eb0566f1cd5; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
