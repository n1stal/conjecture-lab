# Cardoso's adverse-graph conjecture is false

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** Every even cyclic Latin-square graph of order q≥6 is adverse but not a Q-graph: least adjacency eigenvalue −3, QP optimum q, actual independence number q−1, and both eigenvalue and optimum preserved under deletion of every open neighborhood. An infinite family disproves the original conjecture.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`4eb474bdc2dd04c58328a93b948e8361d768e0d5`](https://github.com/n1stal/conjecture-lab/tree/4eb474bdc2dd04c58328a93b948e8361d768e0d5)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/4eb474bdc2dd04c58328a93b948e8361d768e0d5/PalomarPackages/CardosoAdverse/Solution.lean)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/4eb474bdc2dd04c58328a93b948e8361d768e0d5/PalomarPackages/CardosoAdverse/PROOF.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/46818404292)

## Original source and attribution
- [Conjecture 4.2, Section 4](https://arxiv.org/abs/1811.05516v1)

## External citations received
- [Unbounded multiplicative gaps in Cardoso’s quadratic relaxation on connected adverse graphs, Blake Stone](https://github.com/blakestone-x/math/blob/ac2bb87d9860e06bdd5fdeb58476f39b6bdc6487/Graph-Theory/Cardoso-Adverse-Graphs-Polynomial-Multiplicative-Gap-20261224/paper.tex#L16) (verified 2026-12-29). paper.tex · lines 16, 47, 362, 364, 365. Credits the earlier refutation and identifies the family used in Nistal’s construction. [Catalogue record](https://conjectures.nist.al/results/cardoso-adverse-graphs/).

## Lean declarations

- `Cardoso.not_conjecture42`
- `Cardoso.cyclic_counterexamples`
- `Cardoso.cyclic_parameters`

## Cite this result

```bibtex
@misc{nistal2026cardosoadversegraphs,
  author = {Nistal, Jaime},
  title = {{Cardoso's adverse-graph conjecture is false}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/4eb474bdc2dd04c58328a93b948e8361d768e0d5},
  note = {Conjecture Lab, source commit 4eb474bdc2dd04c58328a93b948e8361d768e0d5; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
