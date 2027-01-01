# A 21-vertex counterexample to Barbados Problem 8

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** A connected 21-vertex graph has only holes of length five and no clique cutset. Deleting any two cliques leaves an induced five-cycle. This refutes coconut-separability in Barbados 2024 Problem 8. Lean checks the finite counterexample. The exact bound for every k and the tree-independence theorem have written proofs in the paper.

**Status:** Lean checked; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`ac9fba97329970a701e054ce7f7f845463627fde`](https://github.com/n1stal/conjecture-lab/tree/ac9fba97329970a701e054ce7f7f845463627fde)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/ac9fba97329970a701e054ce7f7f845463627fde/Proofs/Barbados.lean)
- [Paper (PDF)](../papers/five-holed-clique-deletion/paper.pdf) · [LaTeX source](../papers/five-holed-clique-deletion/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/ac9fba97329970a701e054ce7f7f845463627fde/results/five-holed-clique-deletion/PROOF.md)

## Original source and attribution
- [Cook, Dallard and Trotignon, Barbados 2024, Problem 8, p. 2](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2)
- [Princeton copy, Problem 8, p. 2](https://web.math.princeton.edu/~tunghn/2024bbd.pdf#page=2)
- [Cook et al., structure of ℓ-holed graphs for ℓ ≥ 7](https://doi.org/10.1016/j.jctb.2024.04.006)
- [Rong Wu, Lemma 8.1, Example 8.2 and Theorem 8.3](https://arxiv.org/abs/2612.22302v1)

## Lean declarations

- `Barbados.counterexample`
- `Barbados.problem8_false`

## Cite this result

```bibtex
@misc{nistal2027fiveholedcliquedeletion,
  author = {Nistal, Jaime},
  title = {{A 21-vertex counterexample to Barbados Problem 8}},
  year = {2027},
  url = {https://github.com/n1stal/conjecture-lab/tree/ac9fba97329970a701e054ce7f7f845463627fde},
  note = {Conjecture Lab, source commit ac9fba97329970a701e054ce7f7f845463627fde; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
