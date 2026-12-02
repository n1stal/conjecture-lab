# Source fidelity and bounded priority audit

Checked 2026-12-02 UTC.

## Original question

Johann A. Makowsky and Vsevolod Rakita, *Almost Unimodal and Real-Rooted Graph
Polynomials*, European Journal of Combinatorics 107 (2023), article 103637.
DOI <https://doi.org/10.1016/j.ejc.2022.103637>.
Primary text <https://arxiv.org/html/2102.00268v4>.

Definition 1.5 defines almost unimodality using the probability that the
polynomial is unimodal in the random labelled graph G(n,1/2), tending to 1.
Problem 1.1 asks whether this holds for the independence polynomial. Question
4.4 reiterates the same question. The polynomial counts independent subsets
by cardinality; coefficients past the independence number are zero, and
including them through n does not change unimodality. The formal statement
uses exactly Mathlib's ordinary finite SimpleGraph (Fin n) and independent
set cardinalities. Every graph is counted once. The proved equivalence to
all subsets of non-diagonal Sym2 (Fin n) ensures exactly the independent
fair-edge model. The theorem uses actual Filter.Tendsto of the probability
ratio to 1 and makes no claim of a finite universal graph-wise property.

This is not the source's adjacent Conjecture 1 on every upward monotone
augmented graph property. An unverified posted argument for that more
general conjecture is indexed on MathDB; it is not used.

## Prior-art scope checks

- David Galvin, *Two problems on independent sets in graphs* (2011)
  <https://arxiv.org/abs/1206.3206>: almost unimodality in random
  equibipartite graphs G(n,n,p), not ordinary G(n,p). The presence of
  two entirely independent sides fundamentally changes the coefficient
  distribution.
- Steven Heilman, *Independent Sets of Random Trees and Sparse Random
  Graphs*, <https://arxiv.org/abs/2006.04756>, J Graph Theory
  <https://doi.org/10.1002/jgt.23225>: partial unimodality for random
  trees and sparse G(n,d/n), with a missing region near the mode. Not a
  complete solution for the source's ordinary dense G(n,1/2).
- Brown and Cameron's sector/root stability conjectures are related but
  stronger and different. On 2026-11-26 the registered contribution
  by adamben04, <https://itsdavis.com/solved-conjectures/results/brown-cameron-stability/>,
  reported positive subsequential probabilities of instability and
  non-log-concavity; its own
  <https://itsdavis.com/solved-conjectures/results/brown-cameron-stability/audit/>
  explicitly distinguishes Makowsky–Rakita Question 4.4 and notes that
  the high-index violations do not create a coefficient valley. The
  present theorem is compatible with these findings; it proves
  unimodality, not log-concavity, and does not re-use their argument.
- The forest, tree and very-well-covered graph conjectures concern
  different graph distributions or universal graph classes. Recent
  resolutions do not settle this random ordinary graph question.

Repeated exact-author/identifier/problem-number and phrase searches
("almost unimodal", "independence polynomial", "clique polynomial",
"clique counts", "random graph", "Erdős–Rényi", "unimodality", graph
models) found no earlier complete resolution of this exact source
question. This is bounded negative evidence; unindexed or unpublished
work may exist. No novelty is claimed for the classical first/second
moments of subgraph counts or the separate elementary probability
inequalities. The contribution is their quantitative combination
to control the full coefficient sequence including the sparse upper tail
and the mode, and the end-to-end kernel-verified result.

An independent mathematical review by the arithmetic-module
collaborator checked source scope, overlap event union, exact
hypergeometric bound, geometric relative-variance sum, threshold
signs, prefix unimodality and all-tail extension counting; no gap found.
