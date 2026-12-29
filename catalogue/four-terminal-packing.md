# Sharp distance packing for four prescribed terminals

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For positive integers k and p, among finite simple connected graphs with distance-k packing number p, the maximum sum of the six pairwise shortest distances on four distinct vertices is 6k + 4(k+1)(p−1). A distance-k packing requires all its pairwise distances to exceed k. More generally, for nonnegative integer terminal weights the maximum product-weighted sum is k times the total weight of the six pairs plus (k+1)(p−1) times the maximum weighted cut on the four terminals. Both endpoints prove the universal bound and construct an attaining connected graph with exact packing number p.

**Status:** Publicly registered in Palomar.
A registry listing is not independent human peer review.

**Immutable source:** [`a82e9bfeaf6622cf3cfcbaffe29c8cdfda3ee3f7`](https://github.com/n1stal/conjecture-lab/tree/a82e9bfeaf6622cf3cfcbaffe29c8cdfda3ee3f7)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/a82e9bfeaf6622cf3cfcbaffe29c8cdfda3ee3f7/PalomarPackages/FourTerminalPacking/Palomar/FourTerminalPacking/Solution.lean)
- [Public Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000051&version=1)
- [Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46018059193)

## Original source and attribution
- [Triameter, distance packings, and vertex connectivity](https://arxiv.org/abs/2611.17259v1) (Theorem 1.1 and Section 7, Question 3)
- [The average distance and the independence number](https://doi.org/10.1002/jgt.3190120213) (Journal of Graph Theory 12 (1988), 229–235)

## External citations received
- [Graph Triameter, Wolfram MathWorld](https://mathworld.wolfram.com/GraphTriameter.html) (verified 2026-12-29). Text and bibliography · Nistal 2026. The article credits Nistal with the sharp bound on the six distances between four prescribed vertices. [Original citation target](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000051&version=1).

## Lean declarations

- `TriameterQ3Attainment.four_terminal_unweighted_exact`
- `TriameterQ3Attainment.weighted_four_terminal_exact`

## Cite this result

```bibtex
@misc{nistal2026fourterminalpacking,
  author = {Nistal, Jaime},
  title = {{Sharp distance packing for four prescribed terminals}},
  year = {2026},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000051&version=1},
  note = {Conjecture Lab, source commit a82e9bfeaf6622cf3cfcbaffe29c8cdfda3ee3f7; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
