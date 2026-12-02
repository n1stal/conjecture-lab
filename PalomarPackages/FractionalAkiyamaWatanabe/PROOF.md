# A 12-vertex counterexample to the fractional Akiyama–Watanabe conjecture

**Source.** M. Bonamy, F. Kardoš, T. Kelly and L. Postle, *Fractional vertex-arboricity of planar graphs*, arXiv:2009.12189v1, Conjecture 1.2. It asks whether every triangle-free planar graph has fractional vertex-arboricity at most 8/5. We construct a bipartite planar graph G with fractional vertex-arboricity at least 37/23 > 8/5. This refutes the entire fractional conjecture. The ordinary unweighted 1987 Akiyama–Watanabe induced-forest conjecture is not asserted false.

## Graph and planarity

Take the tree with edges L–A, A–B, B–C, C–D, D–E, C–F. Replace each of L,A,B,C,D by a pair of nonadjacent twins, and E,F by single vertices. Replace every tree edge by all possible edges between its two corresponding groups. Explicit labels:
- A={0,9}; B={4,6}; C={5,8}; D={10,11}; L={1,3}; E={2}; F={7}.

This is a simple bipartite graph with 12 vertices and 20 edges. An oriented spherical quadrangulation is specified by the following ten faces:

```
(11,2,10,8), (3,9,1,0), (5,6,9,4), (5,11,8,6), (6,0,1,9),
(4,8,7,5), (5,7,8,10), (5,10,2,11), (4,0,6,8), (4,9,3,0).
```

Every directed edge occurs exactly once together with its reverse. The cyclic link of every vertex is a single cycle. The graph is connected and has Euler characteristic 12-20+10=2, hence the described embedding is spherical. Independently, BasePlanarCert.lean supplies exact integer coordinates for a real straight-line plane embedding and verifies directly that vertices are distinct, no nonincident vertex lies on any edge, and two edges meet only at a common endpoint. This is a stronger certificate than an abstract rotation-system assertion.

## Induced-forest weight bound

Assign weight 4 to each vertex of A and B, 5 to each vertex of C, 2 to each vertex of D,L and F, and 1 to E. In label order the weights are (4,2,1,2,4,5,4,2,5,4,2,2), totaling 37.

Let S be any induced forest and write a,b,c,d,l,e,f for its cardinalities in the seven groups. The first five satisfy 0≤a,b,c,d,l≤2, and 0≤e,f≤1. Whenever both twins of a group are selected, at most one vertex of its neighboring groups may be selected: two distinct neighbors together with the twins make a 4-cycle. Hence

- a=2 implies b+l≤1;
- b=2 implies a+c≤1;
- c=2 implies b+d+f≤1;
- d=2 implies c+e≤1;
- l=2 implies a≤1.

These inequalities already imply

    4(a+b)+5c+2(d+l+f)+e ≤ 23.

The doubled groups form an independent set in the path L-A-B-C-D. Maximizing the displayed expression under the remaining singleton constraints gives the following complete table (the empty case is included):

| Doubled groups | none | A | B | C | D | L | AC | AD | BD | BL | CL | DL | BDL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper weight |20|22|20|21|21|22|23|23|21|22|23|23|23|

For a concise mechanically verifiable certificate, split on whether each of a,b,c,d,l equals 2; in each of 32 cases the inequality follows by integer linear arithmetic (ScalarStrong.lean). BaseArithmetic.lean derives the twin count inequalities from the 22 explicit 4-cycle constraints. BaseWeight.lean proves that every actual Mathlib induced acyclic subgraph avoids all those cycles, so the displayed expression is exactly its total vertex weight, at most 23.

## Fractional vertex-arboricity

Recall the authors' literal definition: in any fractional k-arborization, each vertex v is assigned a Lebesgue-measurable subset φ(v) of (0,k) having measure one, and for each real α the set S_α of vertices whose assigned subsets contain α induces a forest.

For every α in (0,k), the weighted sum Σ_v w(v)1_{α∈φ(v)} is at most 23 by the preceding bound; outside (0,k) it is zero. Integrate this finite sum of indicators. Each has integral one, hence

    37 = Σ_v w(v) ≤ 23k.

Taking the infimum over all feasible positive k gives

    va_f(G) ≥ 37/23 > 8/5,

because 5·37=185>184=8·23. This is a counterexample to Conjecture 1.2.

The proof uses actual finite simple graphs, actual induced acyclicity, an explicit Euclidean planar drawing, integer weights and the authors' literal measurable-set definition. Although the graph was discovered through exploratory search, the argument relies only on linear integer inequalities and exact geometry, not numerical optimization nor enumeration of all induced forests.

## Prior work and scope

Conjecture 1.1 of the same paper (all planar graphs ≤2) was independently refuted via fractional balanced chromatic number in arXiv:2505.16808 / J. Graph Theory DOI 10.1002/jgt.70047. Ordinary Albertson–Berman conjecture counterexamples appeared in August 2026 (including Makarov arXiv:2608.13964 and Cames van Batenburg et al. arXiv:2608.23260). Those results concern the distinct general-planar conjectures; they do not settle the triangle-free 8/5 bound. Searches for the exact fractional Akiyama–Watanabe formulation, weights and author names, including recent papers and catalogues, found no prior resolution. See PLANARITY-PRIOR-AUDIT.md. This is a bipartite weighted/fractional disproof only. No claim is made for Conjecture 1.3 (girth≥5, 10/7) or the unweighted Akiyama–Watanabe conjecture.

## Exact value of the twelve-vertex example

The lower bound above is attained. Here are twelve induced forests, given by their vertex lists, with positive integral multiplicities:

| Vertices | Multiplicity |
|---|---:|
| 0,1,2,3,4,5,8 | 5 |
| 0,2,4,5,8,9 | 3 |
| 0,2,5,6,8,9 | 2 |
| 0,2,3,5,7,8,9 | 2 |
| 0,1,2,5,8,9,10 | 2 |
| 0,1,2,5,8,9,11 | 1 |
| 0,2,3,5,8,9,11 | 1 |
| 0,1,2,3,4,6,7,10,11 | 1 |
| 1,3,4,5,6,7,10,11 | 7 |
| 1,3,4,6,7,8,10,11 | 1 |
| 1,2,3,4,6,7,9,10,11 | 6 |
| 0,6,7,8,9,10,11 | 6 |

The total multiplicity is 37, and each vertex belongs to exactly 23 forests, counting multiplicities. Each listed set is an induced forest, verified by the explicit vertex-order certificates in ExactCoverData.lean: in each induced graph, every vertex has at most one neighbor earlier than itself in the given order. Any cycle would violate this condition at its largest vertex.

Allocate 37 consecutive open intervals of length 1/23, using one interval for each forest occurrence in the table, and assign an interval to precisely the vertices belonging to that forest. Each vertex receives measure one, every real point selects an induced forest (or no vertices at an interval endpoint), and every assigned set is contained in (0,37/23). This is a literal fractional 37/23-arborization. ExactCoverUpper.lean verifies its measure and acyclicity. Therefore the twelve-vertex example has fractional vertex-arboricity exactly 37/23.

# Stronger result: the optimal universal bound is two

The authors also explicitly asked in Section 1.1 whether some positive epsilon permits a uniform bound of 2-epsilon on the fractional vertex-arboricity of all triangle-free planar graphs. We answer that question negatively, and determine the exact supremum for the bipartite planar subclass.

## Family construction

For integers b≥1 and d≥0, start with the full rooted b-ary tree of depth d. Replace every tree vertex by a pair of nonadjacent vertices and replace every parent-child edge by a complete bipartite graph between its two pairs. Denote the resulting simple graph by G(b,d). It is bipartite, with the color determined by the parity of the level. Its vertex groups at level j have cardinality b^j; two vertices per group give 2b^j vertices at that level.

This graph is planar for all b,d. One elementary topological construction is to start with the root pair on a facial boundary, and attach each pair of children by two internally disjoint two-edge paths between the parent twins in a common face. Each child pair bounds an available face, inside which the procedure recurses. For complete source fidelity, the Lean proof gives an actual straight-line plane embedding rather than relying on a topological extension theorem. Its recursive invariant places the two root points at (0,0),(1,0) and all other vertices strictly inside the triangle
```
0<y, y<2x, y<2(1-x).
```
For child branch j (zero-indexed), put its two root points at x=1/2, with heights
```
lo_j=(2j+1)/(2b+1), hi_j=(2j+2)/(2b+1).
```
The affine map of its recursively drawn triangle into the parent drawing is
```
(x,y) -> (1/2 + y/(8(2b+1)), lo_j + x/(2b+1)).
```
The parent-root spokes run to the two child points. The image of each child's open triangle lies strictly within its own angular wedge between the rays from (1,0) to those points, and on the right of x=1/2. Distinct wedges are disjoint because hi_j<lo_(j+1); the spokes from (0,0) lie on the left of x=1/2. The affine maps preserve segments and are injective, and the transformed triangle remains within the parent's open triangle. These inequalities guarantee that distinct branches do not intersect, that parent spokes meet a branch drawing only at its appropriate endpoints, and that no nonincident vertex lies on an edge. PortGeometry, SpokeGeometry, FrameDrawing and AttachDrawing formalize these geometric assertions for all real segment points; FamilyPlanar supplies the inductive embedding of the exact FamilyModel graph, using the recursive first-branch equivalence of FamilyRec. No planarity axiom is assumed.

## Weighted forest bound for this family

Fix any induced forest S of G(b,d). At level j let D_j be the number of groups with both twins selected, O_j the number with neither selected, and X_j the total selected vertices at that level. Then exactly
```
X_j + O_j = b^j + D_j,    0 ≤ D_j ≤ b^j.
```
If both twins of a parent are selected, at most one vertex in all its child groups can be selected; two distinct selected children would give a 4-cycle with the two parent twins. In particular at least b-1 of the b child groups are empty. Summing over parent groups yields
```
O_(j+1) ≥ (b-1) D_j.
```
Give every vertex at level j integer weight W_j=b^(d-j). Assume d≤b (we eventually take b=d+1). The total vertex weight is
```
Σ_j 2 W_j b^j = 2(d+1)b^d.
```
By the first count identity,
```
Σ_j W_j X_j + Σ_j W_j O_j = (d+1)b^d + Σ_j W_j D_j.
```
For j<d we have W_j=b W_(j+1), so the child restriction gives
```
W_j D_j ≤ W_(j+1) O_(j+1) + W_(j+1) D_j.
```
The last-level double count contributes at most W_d D_d ≤ b^d. Each extra term W_(j+1) D_j, when multiplied by b, is at most W_j b^j=b^d. There are d such terms, so their sum is at most d b^d/b ≤ b^d. Summing the preceding inequality across j<d and including the last level therefore gives
```
Σ_j W_j D_j ≤ Σ_j W_j O_j + 2b^d.
```
Cancel the nonnegative empty-group sum from the count identity. Every induced forest has weight at most (d+3)b^d. The same literal measurable weighted-bound argument used for the finite example now yields
```
va_f(G(b,d)) ≥ 2(d+1)/(d+3) = 2 - 4/(d+3).
```
All these counts, including the parent-child relation and each weighted sum on actual finite Mathlib graphs, are verified in FamilyCounts, FamilyScalar and FamilyWeight.

For every ε>0, choose an integer d>4/ε and b=d+1. The graph is bipartite and planar, and its fractional vertex-arboricity strictly exceeds 2-ε. Conversely, every bipartite graph admits a fractional 2-arborization by assigning the two bipartition classes the open intervals (0,1),(1,2). Thus the supremum over finite bipartite planar graphs is exactly 2. FamilySolution verifies both the negative answer to the source's follow-up question and that exact supremum. Since the prior theorem of Raspaud and Wang (European Journal of Combinatorics 29(4), 1064–1075, 2008) bounds the ordinary vertex-arboricity of every triangle-free planar graph by 2, the same value is also the mathematically sharp supremum for the full triangle-free planar class. The formal package proves the new lower obstruction and the elementary bipartite upper bound independently; it does not claim to formalize Raspaud–Wang's external theorem.

## Extended novelty audit and limits

The exact source arXiv:2009.12189v1 Section 1.1, following Conjectures 1.1–1.3 and Theorem 1.4, explicitly identifies a uniform 2-epsilon bound for triangle-free planar graphs as interesting progress. Searches on December 2, 2026 for this exact follow-up formulation, fractional vertex-arboricity of bipartite planar graphs, twin blowups of trees, 2-degenerate/series-parallel graphs, and the sharp supremum found no prior resolution. The 2005 Yu–Zuo work establishes the invariant and computes several graph families; the 2026 signed balanced chromatic result addresses the separate general planar bound 2, not the triangle-free improvement. The prior audit is bounded literature research, not a guarantee of priority. The construction has 4-cycles; it does not resolve Conjecture 1.3 on planar girth at least five, and is a weighted/fractional result, not an unweighted induced-forest disproof.

An apparent earlier printed near-two bound must be distinguished from a
correct result: Yu–Zuo (2005), Theorem 2(2), claims a false prism lower
bound 2h/(h+1). The h−1 top-path vertices and h/2 alternating bottom leaves
of an even prism h≥6 give an induced tree of order 3h/2−1, and transitive
averaging contradicts that bound. See PLANARITY-PRIOR-AUDIT.md for the
explicit verification. The separate published general-planar disproof is
by Naserasr, Pham, Pujol and Zhou; it is not claimed here.
