# Exact answers and counterexamples for four weak-intersection questions of Erdős and Sós

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Problem 5: exactly six prescribed r-edges first beat the fixed-edge family at every rank r≥2 with augmentable ground. Problem 1: actual pentagonal wheel has exact value 17/64 and ten edges are necessary for a K4-free counterexample to one quarter. Problem 4: the pentagonal wheel is nonstandard bicritical and the sharp first nonstandard example has ten edges in the specified sense. Problem 6: the proposed clique-free identification is false at every r≥3, n≥r+8. The sharp supremum 5/16 and accumulation supplement are mathematical-only. No classification of all critical graphs, true hypergraph maximum, spectrum density or triangle-free Problem 2 is claimed.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`037c0b129a8c2f293dbe8617d6365b7380daf46b`](https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-sos-weak-intersections-1986/source/ESWeakReleaseFinal.lean)
- [Paper (PDF)](../papers/erdos-sos-weak-intersections-1986/paper.pdf) · [LaTeX source](../papers/erdos-sos-weak-intersections-1986/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/037c0b129a8c2f293dbe8617d6365b7380daf46b/research/erdos-sos-weak-intersections-1986/STATEMENTS.md)

## Original source and attribution
- [Erdős–Sós, Utilitas Mathematica 29 (1986), pp.61,64,66–68, Problems 1,4,5,6](https://users.renyi.hu/~sos/1986_Problems_and_Results_on_Intersections_of_Set_Systems_of_Structural_Type.pdf)

## Statement and platform acknowledgements
- [Original source and credited prior work](https://users.renyi.hu/~sos/1986_Problems_and_Results_on_Intersections_of_Set_Systems_of_Structural_Type.pdf) — Original statement and attribution. Erdős–Sós, Utilitas Mathematica 29 (1986), pp.61,64,66–68, Problems 1,4,5,6; see manuscript bibliography and proof-package credits.

## Lean declarations

- `ErdosSos1986.weak_intersection_minimum_edges_six`
- `ErdosSos1986.weak_intersections_requires_six`
- `ErdosSos1986.problem1_pentagonal_wheel_exact`
- `ErdosSos1986.problem1_minimum_edges_ten`
- `ErdosSos1986.problem4_bicritical_pentagonal_wheel`
- `ErdosSos1986.problem4_small_critical_shapes`
- `ErdosSos1986.problem6_proposed_identification_false`

## Cite this result

```bibtex
@misc{nistal2026erdossosweakintersections1986,
  author = {Nistal, Jaime},
  title = {{Exact answers and counterexamples for four weak-intersection questions of Erdős and Sós}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/037c0b129a8c2f293dbe8617d6365b7380daf46b},
  note = {Conjecture Lab, source commit 037c0b129a8c2f293dbe8617d6365b7380daf46b; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
