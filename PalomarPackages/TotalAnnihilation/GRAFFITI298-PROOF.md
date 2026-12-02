# Full Graffiti.pc Conjecture 298, announced 1 March 2007

Source: *Written on the Wall II*, pp.174–175 of the November 6, 2026 catalogue PDF, https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175 . Entry 298 is still labeled **open**. The precise conjecture is
$$
\gamma_t(G)\le a(G)+\chi_{C_4}(G)
$$
for every connected finite simple graph of order greater than two, where the characteristic function is 1 if the graph has no 4-cycle, and 0 if it contains one (not necessarily induced). The related Desormeaux–Haynes–Henning 2013 reformulation with constant +1 is weaker. Marko Jakovac (arXiv:2609.10795v2, September 2026) previously established that weaker bound for minimum-degree-two graphs; his paper explicitly leaves graphs with pendant vertices. The catalogue's November update cites this partial resolution but still lists entry 298 as open. Targeted searches by exact invariant names, conjecture number, recent year and related AI repositories found no prior complete proof. No human endorsement yet.

## A stronger bound when a protected cycle can be two-colored

We prove a new general structural lemma. Suppose a connected graph G has a connected subgraph C with equally many edges and vertices, all its vertex degrees equal to two, and a vertex coloring with two colors such that the two neighbors of each vertex of C have different colors. If n,m,l denote the order, size and number of leaves of G, respectively, then
$$
2\gamma_t(G)\le m+l.
$$
A four-cycle satisfies the hypothesis, using color pattern red, red, blue, blue around the cycle. (In fact any cycle whose length is divisible by four satisfies it.)

### Step 1: A spanning colored extension

Starting with C, while there are unvisited vertices choose any edge between a visited vertex u and an unvisited vertex v; such a crossing edge exists by connectivity. Add v and just that edge. The resulting connected spanning subgraph H contains C, and each step adds one vertex and one edge, so it has exactly n edges. All degrees are positive.

Extend the coloring at each step. If the old parent u had degree one, color the new vertex v opposite the color of the old unique neighbor of u, so u now sees both colors. If u already had degree at least two, its old witnesses remain. All other previously nonleaf vertices keep their witnesses; v is initially a leaf. Hence every nonleaf vertex of H sees both colors among its neighbors.

We need to ensure H can be chosen with |E(H)|+l(H)≤m+l. This is addressed by the next step.

### Step 2: Preserve the protected cycle and control the leaf increase

Call an edge removable if it does not belong to the protected cycle C and its deletion leaves the graph connected. If m>n, Step 1 produces a spanning n-edge graph containing C. An edge outside that spanning subgraph is removable, because the spanning subgraph remains connected after deleting it.

We claim some removable edge is incident with a vertex of degree at least three. Suppose not. Every endpoint of a removable edge has degree at least two (otherwise its deletion isolates that endpoint), and hence exactly two.

**Degree-two propagation.** Let uv be removable, with deg(u)=2 and other neighbor w≠v. Deleting uw also leaves the graph connected. To see this, start with the connected graph G−uv, in which u has only neighbor w. Map u to w and fix all other vertices. Every edge of G−uv maps either to an identity step or to an edge of G−uw, so every path projects to a walk in G−uw. In particular all vertices different from u are reachable from v there. The omitted vertex u itself is still adjacent to v via uv. This proves connectivity. Moreover u cannot lie on C: a degree-two vertex on C has all its incident edges in C, while uv was unprotected. Therefore uw is unprotected as well, and it is another removable edge.

The set R of vertices incident with removable edges is nonempty and, under our supposition, closed under taking neighbors. Indeed if u in R has neighbor v along a removable edge, its only possible other neighbor w is covered by the propagation argument. By connectivity every vertex belongs to R. But no degree-two vertex of R lies on C, contradicting that C is nonempty. Thus the claimed removable high-degree edge exists.

Delete such an edge. Its high-degree endpoint remains a nonleaf, and the other endpoint may become a leaf but no other degrees change. So m drops by one and l increases by at most one: m+l cannot increase. Repeat if there are more than n edges. The protected cycle is retained, and connectivity is preserved. Step 1 ensures there are always at least n edges, so we reach a connected graph H with n edges. Its own spanning extension from Step 1 also has n edges and is a subgraph, so is H itself. Consequently H has the required coloring, and n+l(H)≤m+l(G).

### Step 3: Two total dominating sets

Choose one neighbor of each leaf of H and let B be their union, so |B|≤l(H). Add B to each color class. Every vertex has a neighbor in each resulting set: nonleaf vertices have both colors in their neighborhood by construction, and leaves have their chosen neighbor in B. Both sets are therefore total dominating in H and in G. Their cardinalities sum to n+|B|≤n+l(H). The smaller satisfies 2γ_t(G)≤n+l(H)≤m+l(G), proving the bound.

## Exact original conclusion

If G has no four-cycle, the full 2013 bound γ_t≤a+1 gives the required inequality. Otherwise the new bound applies. Let A be a maximum annihilating set with minimum sum of degrees, and d the smallest outside degree. The prior sections of PROOF.md establish γ_t≤a at cutoff d≥3. At d=1 and order ≥3, the proof of Conjecture 299 gives γ_t≤a as well. At d=2 all leaves belong to A and other vertices in A have degree two, so m+l≤2a+1. The new protected-cycle bound gives 2γ_t≤m+l≤2a+1, hence γ_t≤a since both are integers. This proves the exact stronger original 2007 conjecture.

## Lean verification

- TDCycleBuild.lean: protected-cycle structure, exact edge attachment and color induction, spanning count.
- TDCyclePrune.lean: degree-two switch via projected reachability, nonempty closed set contradiction proving a removable high-degree edge, leaf-count monotonicity, full pruning.
- TDCycleBound.lean: two total dominating sets, new bound, exact cutoff proof.
- TDFourCycle.lean: actual injective cyclic labeling of four vertices, exact adjacency/degree/cardinality and color witnesses, full Mathlib SimpleGraph source statement.

Selected theorem `TotalAnnihilation.graffiti298_simple` is strict Lean-verified with only propext, Classical.choice, Quot.sound. It proves both branches for all original finite connected simple graphs of order at least three, not just the C4-containing class. There is no unproved base lemma or numerical screening premise.

The supplementary strict module TDMultipleCycle.lean formalizes the general cycle-length-divisible-by-four extension, producing TotalAnnihilation.simple_multiple_cycle_bound on actual Mathlib SimpleGraph. This strengthens the C4-containing implication but is not counted as a separate original conjecture.
