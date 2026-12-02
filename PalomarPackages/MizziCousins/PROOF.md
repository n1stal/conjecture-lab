# A parity-of-orbits proof of Mizzi's two graph conjectures

Jaime Nistal, with OpenAI Codex assistance.

## Statement

Russell Mizzi's [Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins, arXiv:2603.27559v5, §7](https://arxiv.org/html/2603.27559v5#S7) asks whether non-isomorphic graphs with isomorphic canonical double covers must have two vertex-disjoint odd cycles of the same length in one graph and a cycle of twice that length in the other. It also asks whether every unstable asymmetric graph contains both an odd cycle and one of twice its length. Both assertions are true. We use the paper's standing hypotheses of connected, non-bipartite graphs, and do not need the vertex-determining assumption. The underlying two-fold formulations are proved for arbitrary finite simple graphs.

A k-cycle means an injective cyclic sequence of k≥3 vertices with adjacent successive terms. No induced-cycle condition is imposed.

## 1. Orbit coordinates

For a finite permutation p, choose a representative v_i of each orbit, of length m_i. Write v_i(x)=p^x(v_i) for x∈ℤ. Then v_i(x)=v_j(y) iff i=j and m_i divides x−y.

Suppose the symmetric loopless adjacency relation A satisfies A(pu,p⁻¹v) iff A(u,v). Iterating for all integer powers gives

\[
 A(v_i(x),v_j(y)) \iff R_{ij}(x+y),
 \qquad R_{ij}(z)=A(v_i(0),v_j(z)).
\]

Here R_ij(z) iff R_ji(z), and R_ij is invariant under shifting its argument by a multiple of either m_i or m_j.

## 2. Two-fold cousins

Suppose a,b:V(G)→V(H) give a two-fold isomorphism. Relabel H through a, write B for its adjacency, and set p=b⁻¹a. Then B(u,v) iff A(u,pv). By symmetry of A and B,

\[
\begin{aligned}
 A(pu,p^{-1}v)&\iff A(p^{-1}v,pu)\\
 &\iff B(p^{-1}v,u)\iff B(u,p^{-1}v)\iff A(u,v).
\end{aligned}
\]

Thus in orbit coordinates B(v_i(x),v_j(y)) iff R_ij(x+y+1).

There is no adjacency within an orbit. If R_ii(r) held for even r, it would give a loop of A at coordinate r/2. For odd r it would give a loop of B at coordinate (r−1)/2.

Let Q be the simple quotient graph on even-length p-orbits, joining i,j whenever some R_ij(z) holds. If Q were bipartite, choose a two-coloring, let q be an odd common multiple of all odd orbit lengths (their product suffices), and set t=(q+1)/2. Give all odd orbits and one side of Q the shift s_i=t, and the other side s_i=1−t. The relabeling v_i(x)↦v_i(x+s_i) is bijective. Every edge between even orbits has shift sum one. If an edge touches an odd orbit, the shift sum is either 1 or 1+q, which have identical effects on R_ij by periodicity. A pair with no possible edge has identically false adjacency. Consequently this relabeling is an ordinary isomorphism B→A, a contradiction.

Thus Q contains a simple odd cycle i_0,…,i_{k−1}, k≥3. Rotate it so m_{i_0} is smallest. Choose integer sums r_j with R_{i_j,i_{j+1}}(r_j), indices modulo k.

To lift this cycle, solve x_j+x_{j+1}=r_j−ε cyclically. Starting from x_0=0, the recursion x_{j+1}=r_j−x_j ends at some c∈ℤ. Because k is odd, propagation from arbitrary x_0 with all sums reduced by ε ends at c−ε−x_0. Choose ε∈{0,1} to have the same parity as c, then x_0=(c−ε)/2. The recursion closes. The labels v_{i_j}(x_j) give a simple k-cycle in A if ε=0, and in B if ε=1. Distinct quotient vertices guarantee distinct graph vertices.

A second disjoint cycle in that graph is obtained by replacing each label x_j by x_j+(-1)^j m_{i_0}/2. All internal edge sums are unchanged. At the closing edge both signs are positive, and the sum changes by precisely m_{i_0}, a period at its endpoint. Each shift is nonzero modulo its own orbit length because 0<m_{i_0}/2<m_{i_j}.

In the other graph, traverse the quotient cycle twice, adding shifts alternately 0,−1 if ε=0, or 1,0 if ε=1. Every successive sum changes by the required amount to switch between A and B. The two visits to each orbit have opposite parity since k is odd. Their labels differ by one, so the vertices are distinct. The resulting 2k vertices give a simple cycle in the other graph. This establishes the first assertion in the TF formulation.

## 3. Unstable asymmetric graphs

Given a nontrivial TF-automorphism (a,b) of an asymmetric graph, put p=ab⁻¹. Swapping the components of a TF-automorphism preserves it; hence (p,p⁻¹) is a TF-automorphism and p is nonidentity. The order of p must be odd: if its order were 2r, p^r would be a nonidentity involution, and iterating the anti-diagonal adjacency invariance would make it an ordinary automorphism.

All orbit lengths are therefore odd. No within-orbit edge is possible, because every integer is congruent to twice an integer modulo an odd period, and such an edge would give a loop.

Restrict the quotient graph to nonsingleton orbits. If it were bipartite, shifting one side by +1 and the other by −1, leaving singleton orbits fixed, would give a nontrivial ordinary automorphism. Indeed the shifts cancel across every edge between moved orbits, and an edge incident to a singleton ignores the shift because that orbit has period one. This contradicts asymmetry.

So the quotient has a simple odd cycle. Choose edge sums as in Section 2. If their alternating sum is odd, add the odd period m_{i_0} to the final edge sum; this preserves adjacency and changes its parity. Now the recursion closes with ε=0, giving a k-cycle in G. Traversing it twice, alternately shifting labels by +1,−1, preserves all edge sums. Each orbit has odd length at least three, so its two visited labels differ by two and yield distinct vertices. This gives a simple 2k-cycle in the same graph.

## 4. Canonical double cover bridge

The canonical double cover has vertex set V×{0,1} with adjacency iff the base vertices are adjacent and their sheet bits differ. For a connected non-bipartite base graph, every proper two-coloring c of the cover is the canonical coloring up to a swap. Indeed the property c(u,0)=c(u,1) propagates along each base edge, hence is constant by connectivity. If it held everywhere, the common coloring would properly two-color the base, which is impossible. Thus c(u,0)≠c(u,1) everywhere; then colors on sheet zero coincide along each base edge and are constant, with the opposite color on sheet one.

Any cover isomorphism therefore preserves or swaps both sheet classes globally. Its restrictions give two bijections forming a TF-isomorphism. Likewise a cover automorphism outside the product of base automorphisms and global sheet flips must give a TF-automorphism whose components differ: if they coincided it would be precisely a product automorphism.

Both literal cover conjectures follow.

## 5. Verification

The Lean proof builds actual finite permutation orbits using Mathlib orbit equivalence and minimal periods. It proves the quotient two-coloring or odd-cycle alternative via shortest odd closed walks, then constructs explicit injective cyclic sequences and proves disjointness by divisibility. The selected theorems are Mizzi.mizzi_cousins_conjecture and Mizzi.mizzi_unstable_conjecture; the general TF variants are Mizzi.tf_cousins and Mizzi.unstable_asymmetric. Both selected theorems use only propext, Classical.choice, Quot.sound. See verification.md. No human peer review or author endorsement is asserted.
