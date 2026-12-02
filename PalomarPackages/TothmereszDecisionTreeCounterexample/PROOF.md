# A counterexample to Tóthmérész's Problem 62

## Result and source
Lilla Tóthmérész, *The Two-Variable Hypergraph Tutte Polynomial via Embedding Activities and Computation-Tree Activities*, Electronic Journal of Combinatorics 33(4) (2026), #P4.7, published 9 October 2026, [DOI:10.37236/13306](https://doi.org/10.37236/13306), [paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf), Problem 62 (Section 6, p. 32), asks whether the embedding activities of hypergraphs can always be obtained as `(ct,min)` activities from a suitable computation tree. The answer is **no**. A connected hypergraph with five vertices and four hyperedges suffices. This concerns the actual internal and external activity sets at each hypertree, not merely their aggregate polynomial. It does not address the separate violet-Jaeger Conjecture 55 of the paper.

We use the definitions in the source: Definition 3 (tour), Definition 17 (computation-tree activities), Definitions 22, 26 and 28 (emerald Jaeger tree, tour order and embedding activities). A hypertree is the vector of emerald degrees minus one in an incidence spanning tree. For each hypertree there is a unique emerald Jaeger tree by the source's Theorem 24; our witness calculations directly verify the Jaeger property for the three needed trees.

## Incidence graph and ribbon
Label violet vertices `v0,…,v4` and emerald hyperedges `e0,…,e3`. The incidence sets of the four hyperedges are

| hyperedge | violet vertices |
|---|---|
| 0 | 1, 2, 3 |
| 1 | 0, 2, 3 |
| 2 | 1, 3, 4 |
| 3 | 0, 3, 4 |

The cyclic orders at violet vertices list adjacent emerald labels:

| violet | cyclic order |
|---|---|
| 0 | 3, 1 |
| 1 | 2, 0 |
| 2 | 0, 1 |
| 3 | 2, 3, 0, 1 |
| 4 | 2, 3 |

The cyclic orders at emerald nodes list adjacent violet labels:

| emerald | cyclic order |
|---|---|
| 0 | 1, 2, 3 |
| 1 | 3, 2, 0 |
| 2 | 3, 4, 1 |
| 3 | 4, 3, 0 |

Start the tour at the violet endpoint of incidence `(v3,e1)`. The incidence graph is connected (e.g. the spanning tree A below connects every node).

## Three hypertrees and transfers
Write an incidence as `(violet,emerald)`. Six spanning trees certify all needed positive transfers:

| tree | incidences | hypertree (emerald coordinate order 0,1,2,3) |
|---|---|---|
| A | (0,3),(1,2),(2,0),(2,1),(3,1),(3,2),(3,3),(4,3) | (0,1,1,2) |
| B | (0,1),(0,3),(1,0),(1,2),(2,0),(3,1),(3,2),(4,2) | (1,1,2,0) |
| C | (0,3),(1,2),(2,0),(2,1),(3,1),(3,2),(4,2),(4,3) | (0,1,2,1) |
| D | (0,3),(1,0),(1,2),(2,0),(3,1),(3,2),(3,3),(4,3) | (1,0,1,2) |
| E | (0,3),(1,0),(1,2),(2,0),(2,1),(3,1),(3,3),(4,3) | (1,1,0,2) |
| F | (0,1),(0,3),(1,0),(2,0),(3,0),(3,1),(3,2),(4,2) | (2,1,1,0) |

Each has 8 incidences on 9 nodes and is connected. The selected trees A, B, C have the following emerald first-visit positions in their 24-step tours (zero-based):

| tree | position of e0 | e1 | e2 | e3 | emerald order |
|---|---:|---:|---:|---:|---|
| A | 3 | 1 | 10 | 16 | 1,0,2,3 |
| B | 15 | 1 | 10 | 4 | 1,3,2,0 |
| C | 3 | 1 | 10 | 12 | 1,0,2,3 |

To reproduce the tours, represent each directed incidence by its endpoint and incidence. At a tree incidence cross it and take the cyclic successor at the other endpoint; at a nontree incidence stay at the endpoint and take its successor. Each of the three resulting tours visits all 24 directed incidences once and returns to the starting dart. Every nontree incidence is first seen at its emerald endpoint, so A, B, C are the emerald Jaeger representatives under Definition 22. These properties are checked directly in `Candidate.lean`.

Write `h[e→f]` for the valence transfer decreasing coordinate e and increasing f by one. The tables give these embedding inactivity witnesses:

| hypertree | inactive status | earlier hyperedge | feasible transfer |
|---|---|---|---|
| A | e0 externally inactive | e1 | A[1→0] = D |
| A | e2 internally inactive | e0 | A[2→0] = E |
| A | e3 internally inactive | e2 | A[3→2] = C |
| B | e0 externally inactive | e2 | B[2→0] = F |
| C | e3 externally inactive | e2 | C[2→3] = A |

We also need three **impossible** transfers, established without exhaustive enumeration:

* `B[1→0]=(2,0,2,0)`. Hyperedges 0 and 2 would both have degree 3 in a representing tree, so that tree must include all incidences of both. They share violet vertices 1 and 3, giving a four-cycle.
* `A[2→1]=(0,2,0,2)`. Hyperedges 1 and 3 would both have degree 3. They share violet vertices 0 and 3, giving a four-cycle.
* `C[1→3]=(0,0,2,2)`. Hyperedges 2 and 3 would both have degree 3. They share violet vertices 3 and 4, giving a four-cycle.

None can be a spanning-tree hypertree. `Negative.lean` proves the general reason: when a spanning subgraph retains the full degree of a hyperedge, it contains every incidence at that hyperedge. Two fully retained hyperedges sharing two distinct violet vertices force two distinct paths between those vertices, contradicting the acyclicity of a tree.

## No adaptive decision tree is possible
In `(ct,min)` activities, the first queried hyperedge is both internally and externally active, since there is no earlier hyperedge. The first label is a constant at the root of the computation tree.

For A, all three labels 0, 2, 3 have at least one embedding inactivity by the table. Therefore any computation tree realizing the embedding activity sets must start with label 1. But A, B and C all have coordinate 1 equal to 1, so they all take the same branch at this first decision. The second label must be identical for all three, and is one of 0, 2, 3. Consider all possibilities:

1. If the second label is 0, then on B it must be externally `(ct,min)` active: its only earlier label is 1, and `B[1→0]` is impossible. But e0 is externally embedding inactive on B.
2. If the second label is 2, then on A it must be internally `(ct,min)` active: its only earlier label is 1, and `A[2→1]` is impossible. But e2 is internally embedding inactive on A.
3. If the second label is 3, then on C it must be externally `(ct,min)` active: its only earlier label is 1, and `C[1→3]` is impossible. But e3 is externally embedding inactive on C.

Every second label yields a contradiction. The choice of later labels, or of any unused decision tree branches, is immaterial. This gives a counterexample to the full universal possibility asked in Problem 62. It is not just a failure of one proposed decision tree or a failure to reproduce the tour order exactly; it rules out every tree that could reproduce the activity sets.

## Formal statement and scope
`Model.lean` uses a finite incidence edge set and actual Mathlib `SimpleGraph` and `IsTree`. `hypertree` is the actual existential spanning-tree degree-vector definition. A ribbon is a cyclic permutation of incident darts at each vertex, a tour iterates the precise traversal rule, and the source's emerald order is the first time each emerald node is current. `TourValid` checks all darts and the first return; this is verified for the relevant witness trees. `TreeCheck.lean` proves its finite reachability and cardinal checker equivalent to `SimpleGraph.IsTree` before using kernel decision procedures to confirm the six trees. No bare finite list of purported hypertrees or activity values is assumed.

`Solution.lean` proves the stronger impossibility of any family of coordinate permutations obeying prefix consistency. `DecisionModel.lean` defines adaptive decision trees with integer-indexed children, a more permissive class than the source's finite allowed integer-coordinate range; every actual source tree embeds by padding unused branches. `DecisionBridge.lean` proves by structural induction that every such tree's order family obeys prefix consistency, hence proves `HypergraphActivities.tothmeresz_problem62_no_decision_tree`. Thus the selected conclusion rules out the original `(ct,min)` trees as well as a larger class. No unformalized decision-tree enumeration or computational completeness assumption occurs in the final proof.

## Provenance and priority
The objection was found through AI-assisted exact enumeration of spanning trees and a recursive search over adaptive decision orders. The final minimized obstruction, above, is a human-readable six-tree certificate, three structural four-cycle impossibilities, and an elementary argument for the first two adaptive decisions. The Lean theorem is independent of the search implementation. Jaime Nistal directed the research; the proof and Lean formalization were developed with OpenAI AI assistance. No human peer review or original-author endorsement is claimed.

Priority checks as of 2 December 2026 searched the exact paper title, author, Problem 62, `embedding activities`, `(ct,min)`, and decision-tree equivalence/counterexamples. The October 2026 published paper explicitly leaves this question open. Its Proposition 58 refutes a different Courtiel conjecture, Proposition 60 gives a `(ct,max)` activity not `(ct,min)`, and Proposition 61 gives embedding activity not `(ct,max)`; none settles Problem 62. The source's Conjecture 55 concerns different violet-Jaeger activities and is not claimed here. The foundational prior work of Kálmán and Tóthmérész, *Hypergraph polynomials and the Bernardi process*, Algebraic Combinatorics 3(5) (2020), [DOI:10.5802/alco.129](https://doi.org/10.5802/alco.129), provides the hypertree/Jaeger representation theory. No prior solution to Problem 62 was located by the search, not a guarantee that no unindexed proof exists.
