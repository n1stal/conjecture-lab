# A 21-vertex counterexample to Barbados Problem 8

Jaime Nistal · AI research and formalization by OpenAI Codex · 1 January 2027

Cook, Dallard and Trotignon asked whether every connected 5-holed graph is coconut-separable in [Problem 8 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2).

**The answer is no.** The 21-vertex graph has 58 edges. Every induced cycle of length at least four has length five, and the graph stays connected after deleting any clique. Three induced pentagons have no edges between them. Each clique can meet at most one, so deleting two cliques always leaves a pentagon.

## Verification

- [Written proof and six-row construction](PROOF.md)
- [Lean source](../../Proofs/Barbados.lean) with the explicit witness `Barbados.counterexample` and the negative answer `Barbados.problem8_false`
- [Statement, attribution and verification audit](audit.md)
- [Repository verification instructions](../../docs/verification.md)
- [Full paper](../../papers/five-holed-clique-deletion/paper.pdf) and [aiXiv record](https://aixiv.online/abs/2701.00085)

With the repository’s pinned Lean toolchain installed, run the following from the repository root. The standalone proof uses only Lean’s standard library.

```sh
lean -DwarningAsError=true Proofs/Barbados.lean
```

Both declarations report only `propext`, `Classical.choice` and `Quot.sound`. The finite witness settles the original question. The construction for arbitrary k, the matching upper bound on the number of clique deletions and the tree-independence calculation remain written proofs in the paper. These results have no human peer review or external registry approval.
