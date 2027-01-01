# Making 5-holed graphs chordal by deleting cliques

Jaime Nistal · AI research and formalization by OpenAI Codex · 1 January 2027

Cook, Dallard and Trotignon asked whether every connected 5-holed graph is coconut-separable in [Problem 8 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2).

**The answer is no.** A 21-vertex example has no clique cutset, and every pair of cliques misses an induced pentagon. Three such pentagons have no edges between them, so a clique can meet at most one.

**The obstruction can grow arbitrarily large.** For every positive integer k the construction gives a connected graph on 8k − 3 vertices with no clique cutset. Every induced cycle of length at least four has length five. The graph has tree-independence number two. Deleting k cliques makes it chordal, and every vertex set whose deletion makes it chordal contains k independent vertices. In particular k is optimal.

## Proofs and verification

- [Written proof and six-row construction](PROOF.md)
- [Inductive Lean proof](../../Proofs/BarbadosFamily.lean) of `Barbados.Family.exact_family` for every positive k
- [Standalone Lean proof](../../Proofs/Barbados.lean) of the explicit witness `Barbados.counterexample` and the negative answer `Barbados.problem8_false`
- [Statement, attribution and verification audit](audit.md) and [repository verification instructions](../../docs/verification.md)
- [Paper](../../papers/five-holed-clique-deletion/paper.pdf), [aiXiv record](https://aixiv.online/abs/2701.00085) and [earlier finite proof record](https://github.com/n1stal/conjecture-lab/blob/ac9fba97329970a701e054ce7f7f845463627fde/results/five-holed-clique-deletion/README.md)

With the repository’s pinned Lean toolchain and dependencies installed, run the following from the repository root.

```sh
lake build --wfail
python3 -B scripts/check_publication.py
```

All three declarations report only `propext`, `Classical.choice` and `Quot.sound`. The finite proof is independent of the family proof and can also be checked with `lean -DwarningAsError=true Proofs/Barbados.lean` using only Lean’s standard library.

The construction leaves open whether tree-independence is bounded for **all** 5-holed graphs. We make no minimality claim about the order 21. The paper predates both Lean proofs. Neither human peer review nor external registry approval is claimed.
