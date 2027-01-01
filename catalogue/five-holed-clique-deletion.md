# Making 5-holed graphs chordal by deleting cliques

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** For every positive integer k there is a connected 5-holed graph on 8k − 3 vertices with no clique cutset and tree-independence number two. Exactly k clique deletions are needed to make it chordal. Any vertex set whose deletion makes it chordal contains k independent vertices. The case k = 3 refutes Barbados Problem 8.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`61b8486113de3d7cce280978d6d55d823a83737a`](https://github.com/n1stal/conjecture-lab/tree/61b8486113de3d7cce280978d6d55d823a83737a)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/61b8486113de3d7cce280978d6d55d823a83737a/Proofs/BarbadosFamily.lean)
- [Paper (PDF)](../papers/five-holed-clique-deletion/paper.pdf) · [LaTeX source](../papers/five-holed-clique-deletion/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/61b8486113de3d7cce280978d6d55d823a83737a/results/five-holed-clique-deletion/PROOF.md)

## Original source and attribution
- [Cook, Dallard and Trotignon, Barbados 2024, Problem 8, p. 2](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2)
- [Princeton copy, Problem 8, p. 2](https://web.math.princeton.edu/~tunghn/2024bbd.pdf#page=2)
- [Cook et al., structure of ℓ-holed graphs for ℓ ≥ 7](https://doi.org/10.1016/j.jctb.2024.04.006)
- [Rong Wu, Lemma 8.1, Example 8.2 and Theorem 8.3](https://arxiv.org/abs/2612.22302v1)

## Earlier verified versions
- The 21-vertex counterexample and negative answer to Barbados Problem 8: [proof](https://github.com/n1stal/conjecture-lab/blob/ac9fba97329970a701e054ce7f7f845463627fde/results/five-holed-clique-deletion/PROOF.md) · [paper](https://github.com/n1stal/conjecture-lab/blob/52b023a03f73f3d6fa5e06d0eb54c887aa4b4b9e/papers/five-holed-clique-deletion/paper.pdf)

## Lean declarations

- `Barbados.Family.exact_family`

## Cite this result

```bibtex
@misc{nistal2027fiveholedcliquedeletion,
  author = {Nistal, Jaime},
  title = {{Making 5-holed graphs chordal by deleting cliques}},
  year = {2027},
  url = {https://github.com/n1stal/conjecture-lab/tree/61b8486113de3d7cce280978d6d55d823a83737a},
  note = {Conjecture Lab, source commit 61b8486113de3d7cce280978d6d55d823a83737a; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
