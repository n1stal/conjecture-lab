# A nine-vertex counterexample to the boundary Brandt–Thomassé question

**Author:** Jaime Nistal  
**AI collaborator:** Codex

## Statement and provenance

Łuczak, Polcyn, and Reiher, *Strong Brandt–Thomassé Theorems*,
[arXiv:2406.10745](https://arxiv.org/html/2406.10745), Question 5.4
(the published 2026 version retains this numbering), ask whether every
maximal triangle-free graph on n vertices whose minimum degree is at least
n/3 and which has a vertex of degree strictly greater than n/3 is a
blow-up of an Andrásfai or Vega graph. The question is repeated by Jiaao Li
and Xinyuan Li, *Bounded chromatic number of graphs with small clique
number and large minimum degree*, [arXiv:2609.24097v1](https://arxiv.org/html/2609.24097v1),
Problem 4 (21 September 2026), with maximality omitted and only Vega blow-ups named in the conclusion.
We answer both questions negatively, even with maximality imposed.

The preceding strict minimum-degree theorem (minimum degree > n/3) and
Li–Li's 4-colourability theorem at the inclusive threshold are unaffected.

## Counterexample

Take a cycle on vertices 0,1,2,3,4,5 in that cyclic order. Add vertices
6,7,8. For j=0,1,2, join 6+j to j and j+3. Add edges 6–7 and 6–8.
There are no other edges.

The complete neighborhood table is

| v | N(v) |
|---|---|
| 0 | 1,5,6 |
| 1 | 0,2,7 |
| 2 | 1,3,8 |
| 3 | 2,4,6 |
| 4 | 3,5,7 |
| 5 | 0,4,8 |
| 6 | 0,3,7,8 |
| 7 | 1,4,6 |
| 8 | 2,5,6 |

The degree is 3 for every vertex except 6, where it is 4. Thus n=9,
δ(G)=3=n/3, and there is a vertex of degree strictly greater than n/3.

The graph is triangle-free: its cycle is triangle-free; each new vertex
has two nonadjacent cycle neighbors; distinct new vertices have disjoint
cycle-neighbor sets; and the three new vertices themselves induce a path.

It is maximal triangle-free: a nonadjacent pair of cycle vertices is
either at cycle distance two, and has a common cycle neighbor, or at
distance three, and has the corresponding new vertex as common neighbor.
If 6+j and a cycle vertex v are nonadjacent, v is adjacent on the
cycle to one of j,j+3, yielding a common neighbor. Finally 7,8 share
neighbor 6. Adding any missing edge therefore creates a triangle.

## Not a blow-up

The authors define blow-ups using nonempty independent vertex classes,
with complete bipartite edges between classes exactly when the underlying
template vertices are adjacent. Distinct vertices in one class have
identical open neighborhoods. Our neighborhood table contains nine
distinct sets. Consequently any blow-up representation must have nine
singleton classes; its template must have exactly nine vertices.

An Andrásfai graph Γ_k has 3k−1 vertices, for an integer k≥1. This cannot
equal nine, since 9+1=10 is not divisible by three.

A Vega graph Υ_i^{μν} consists of an inner Γ_i (3i−1 vertices), an external
six-cycle, and two outer vertices, with μ and ν in {0,1} specifying
deletions of at most two vertices. The order is 3i+7−μ−ν with i≥2, hence
at least eleven. A nine-vertex template is therefore impossible.

This also follows independently from the paper's Theorem 1.2: each vertex
of our graph is adjacent to exactly two of the original six cycle
vertices. The sequence of those six vertices witnesses failure of
property D_2 and hence D_4, whereas all Andrásfai and Vega blow-ups satisfy
D_4.

## Infinite family

For every integer D≥3, retain cycle vertices of weight 1 and replace each
of vertices 6,7,8 by an independent class of size D−2. The resulting
blow-up has order 3D. Every vertex of the original cycle and each vertex
in classes 7,8 has degree D. Every vertex in class 6 has degree 2D−2>D.
The graph remains maximal triangle-free: a nonedge between distinct
classes has a common neighbor from the original witness; a nonedge
inside a class also has a common neighbor because every class has
positive degree.

Every vertex still sees exactly two vertices of the original cycle,
so property D_2 fails. Alternatively, since the original witness has
pairwise distinct open neighborhoods, the twin classes of this larger
graph are exactly its nine original classes. Its twin-free quotient is
the nine-vertex witness. Thus for every multiple of three of order at
least nine, the boundary classification fails. This stronger family is also checked in Lean. The general formal result
excludes all twin-free templates of either order-shape, and the authors
explicitly identify their Andrásfai and Vega graphs as twin-free. The
smaller nine-vertex theorem excludes all templates of the relevant orders,
even without assuming twin-freeness.

## Verification

The Lean file `BrandtBoundary.lean` uses Mathlib's `SimpleGraph`,
`CliqueFree`, `degree`, and order-theoretic `Maximal` predicates.
The main theorem `BrandtBoundary.brandt_thomasse_boundary_false`
proves an existential graph satisfying the exact numerical hypotheses
and rules out every possible Andrásfai and Vega template order through
a quantified, surjective class map preserving adjacency in both
directions. No graph-classification theorem is assumed. The analogous
D₂ obstruction is `BrandtBoundary.two_cycle_neighbors`.
The all-multiples family is implemented in `BrandtFamily.lean`, theorem
`BrandtBoundary.all_multiples`, with supplementary theorem
`BrandtBoundary.family_two_cycle_neighbors`. Both modules compile under
Lean 4.36.0 and the pinned Mathlib checkout.
Axiom closure: `[propext, Classical.choice, Quot.sound]`. No `sorry`,
`native_decide`, or problem-specific axioms.

## Priority audit

Literature checked 2 December 2026. The original 2026 journal version and
the September 2026 Li–Li preprint both pose this boundary question
explicitly. Searches for the authors, question number, boundary degree
condition, Vega graph counterexamples, and the combination of a C6
with opposite-pair attachments were made. No prior resolution surfaced
in those searches. The related finite D3/D4 separation (Question 5.3)
was previously solved by TrureTuring using the Clebsch graph and is
not claimed here. This is a dated bounded priority search, not an
absolute assertion that no earlier graph or argument exists.
