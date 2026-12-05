# Exact root-to-lemniscate-boundary distance sum in the unit disk

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every n≥1 and every 0<t≤1, actual roots in the closed unit disk of a monic complex polynomial satisfy a sum of actual distances to the modulus-t topological boundary at least n((1+t)^(1/n)−1). The lower bound is attained by z^n−1, and degree n≥2 equality holds exactly for z^n−c with |c|=1. The sharp absolute strict bound at t=1 is log 2. This resolves the separate 1976 disk-root question; the broader connected-only sharp conjecture remains open.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-root-boundary-distance-sum-1976/source/RootSumTopologicalBoundary.lean)
- [Paper (PDF)](../papers/erdos-root-boundary-distance-sum-1976/paper.pdf) · [LaTeX source](../papers/erdos-root-boundary-distance-sum-1976/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-root-boundary-distance-sum-1976/STATEMENTS.md)

## Original source and attribution
- [Erdős, Extremal problems on polynomials (1976), §5 printed p.350, disk-root clause](https://www.renyi.hu/~p_erdos/1976-12.pdf#page=5)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://www.renyi.hu/~p_erdos/1976-12.pdf#page=5) — Original statement and attribution. Erdős, Extremal problems on polynomials (1976), §5 printed p.350, disk-root clause; see manuscript bibliography and proof-package credits.

## Lean declarations

- `Erdos1976RootSum.modulusLevel_eq_frontier`
- `Erdos1976RootSum.modulusLevel_eq_closed_frontier`
- `Erdos1976RootSum.rootLevelDistance_eq_boundary`
- `Erdos1976RootSum.root_topological_boundary_sum_lower`
- `Erdos1976RootSum.root_boundary_sum_lower`
- `Erdos1976RootSum.root_boundary_sum_attained`
- `Erdos1976RootSum.root_boundary_sum_eq_iff`
- `Erdos1976RootSum.root_boundary_sum_degree_one`
- `Erdos1976RootSum.root_boundary_sum_gt_log_two`
- `Erdos1976RootSum.root_boundary_sum_log_two_sharp`

## Cite this result

```bibtex
@misc{nistal2026erdosrootboundarydistancesum1976,
  author = {Nistal, Jaime},
  title = {{Exact root-to-lemniscate-boundary distance sum in the unit disk}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
