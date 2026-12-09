# The hypercube corner-commutativity mechanism does not extend to all K₂,₃-free bipartite graphs

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Research preprint draft · 9 December 2026.** A companion to the general subhomogeneity/nuclearity theorem in [MANUSCRIPT.md](MANUSCRIPT.md). Two independent internal mathematical and primary-scope reviews passed; no external peer review or Lean verification.

## Exact source and significance

Björn Schäfer, *Hypercube C*-algebras and an application to magic isometries*, Math. Scand. (2026), arXiv:2510.15586v1, https://arxiv.org/html/2510.15586v1, Remark 3.7 (lines361–363) says, in view of the open nuclearity Problem1.2, they would like to show that for every graph G excluding K₂,₃ each corner \(p_x C^*(G)p_x\) is commutative, but their hypercube-specific proof does not generalize easily. The general subhomogeneity theorem resolves Problem1.2 affirmatively without global corner commutativity. Here we show **the stronger proposed corner property is actually false** via an explicit finite connected K₂,₃-free bipartite graph. This explains the limit of the earlier approach and the necessity of handling nontrivial signed path holonomy instead.

This is an exact counterexample to the broad property suggested in the remark, not a refutation of their true hypercube theorem. The graph construction is a standard cube quotient and the signed Clifford cube representation is the standard cube weighing construction; the use of an intersecting even code to force anticommuting corner loops is the new step. Preliminary exact searches of Schäfer's remark, bipartite graph C*-algebra noncommutative corners, cube quotient and K₂,₃-free counterexample found no existing example, but priority provisional.

## 1. An exact 128-vertex graph

Let \(\mathbb F_2^9\) have the standard basis \(e_1,\ldots,e_9\). Define the binary linear code
\[
c_1=e_1+\cdots+e_6,\qquad
c_2=e_4+\cdots+e_9,\qquad
C=\operatorname{span}_{\mathbb F_2}\{c_1,c_2\}.
\]
There are four codewords; the three nonzero words all have weight 6, since the first two supports have overlap \(\{4,5,6\}\) of size3. In particular the code is even and has minimum nonzero Hamming weight 6.

Let \(G\) be the ordinary undirected simple graph on the quotient vector space \(\mathbb F_2^9/C\), with an edge from a coset \(v\) to \(v+e_j+C\) for each \(1\le j\le9\). The graph has \(2^9/4=128\) vertices, is connected because the images of the coordinate vectors generate the quotient, and is bipartite by the parity of any representative (well-defined because the code is even). The images of the nine coordinate vectors are nonzero and distinct: otherwise C would have a nonzero codeword of weight 1 or 2. Hence it is simple and 9-regular.

To prove K₂,₃-freeness, take any distinct vertices \(x,z\) of the same parity with a common neighbor \(y\). Then \(y-x=e_i+C\), \(z-y=e_j+C\), with \(i\ne j\) since \(x\ne z\). Thus \(z-x=e_i+e_j+C\). Any other common neighbor gives a possibly different unordered pair \(\{a,b\}\) of distinct coordinate indices with \(e_a+e_b+C=e_i+e_j+C\). If the unordered pairs differ, their sum is a nonzero codeword of weight at most 4, impossible. For the unique unordered pair the only possible common neighbors are \(x+e_i+C\) and \(x+e_j+C\), both present and distinct. Thus any distinct same-side vertices have 0 or exactly 2 common neighbors (on both sides), and G is K₂,₃-free. This is an actual rectagraph and not an abstract incidence stand-in.

## 2. A genuine representation of its two-partition universal algebra

On \(\mathcal K=\ell^2(\mathbb F_2^9)\) use orthonormal basis \(\delta_b\). Split into even and odd parity subspaces \(\mathcal K_+,\mathcal K_-\), each of dimension \(2^8=256\). For each coordinate index j define the signed coordinate flip
\[
F_j\delta_b=(-1)^{\sum_{i<j} b_i}\delta_{b+e_j}.
\]
Here b_i are binary entries, and signs are ordinary complex signs. Each \(F_j\) is a self-adjoint involution, since toggling the jth coordinate does not change its exponent, so applying twice returns the original vector with sign +. For i<j, applying \(F_i\) first changes the exponent in \(F_j\) by1, while applying \(F_j\) first does not change the exponent in \(F_i\). Thus \(F_iF_j=-F_jF_i\) for distinct indices. Each flips parity.

Consequently
\[
H=\frac{1}{3}\sum_{j=1}^9 F_j
\]
is a self-adjoint unitary (square = \(9I/9\) by anticommutation) mapping \(\mathcal K_+\) onto \(\mathcal K_-\) and vice versa.

For each coset \(v\), let \(R_v\) denote its coordinate projection on \(\mathcal K\): the span of the four actual vectors \(\delta_b\) with \(b\in v\). If v is even, define \(P_v=R_v|_{\mathcal K_+}\). If v is odd, define \(P_v=(H R_vH)|_{\mathcal K_+}\). The even projections are mutually orthogonal and sum to \(I_{\mathcal K_+}\); the odd projections also do, as the conjugates of the odd coordinate partition under the parity-exchange unitary. For even x and odd y the product
\[
P_x P_y=R_x H R_yH|_{\mathcal K_+}
\]
is zero when x,y are nonadjacent, since each \(F_j\) maps the coordinate span of y exactly onto the span of \(y+e_j+C\). Thus these are two genuine projection partitions obeying all defining relations of Schäfer's C*-algebra \(C^*(G)\). They define an actual unital *-representation \(\pi\) on \(\mathcal K_+\) with \(\pi(p_v)=P_v\); no irreducibility is assumed or needed.

If x,y are adjacent, there is a unique index j with \(x-y=e_j+C\), and exactly
\[
3 R_x H R_y=F_j R_y,\qquad 3 R_y H R_x=F_j R_x.
\tag{1}
\]
In particular \(3P_xP_y\) is the unitary from \(P_y\mathcal K_+\) onto \(P_x\mathcal K_+\) induced by this signed coordinate flip through the appropriate change of bases, as made explicit next.

## 3. Anticommuting loop operators in one actual corner

For each v define \(J_v:R_v\mathcal K\to P_v\mathcal K_+\) to be the identity if v is even and \(H|_{R_v\mathcal K}\) if v is odd. These are unitaries between the indicated subspaces. For any adjacent v,w with coordinate difference \(e_j+C\), the normalized edge operator \(L_{vw}=3P_vP_w\), restricted from \(P_w\mathcal K_+\) to \(P_v\mathcal K_+\), satisfies
\[
J_v^* L_{vw} J_w = F_j|_{R_w\mathcal K}.
\tag{2}
\]
For v even,w odd this is the first equation of (1), and for v odd,w even it is the second equation, using \(J_v^*=H\) on its range and \(H^2=I\). Thus path transport under these identifications is precisely the ordered product of signed coordinate flips along the path. This equality uses actual operator multiplication, not a presumed geometric connection.

Let \(o=C\) be the zero coset (even). The sequence of coordinate steps \(1,2,3,4,5,6\) yields a six-edge closed walk \(\gamma_1\) from o to o in G because its sum is \(c_1\in C\). Likewise steps \(4,5,6,7,8,9\) yield a six-edge closed walk \(\gamma_2\) with sum \(c_2\in C\). All consecutive edges are actual edges; no edge collapses. For either loop \(\gamma=(v_0=o,v_1,\ldots,v_6=o)\), the operator
\[
A_\gamma=
3^6 P_{v_0}P_{v_1}\cdots P_{v_6}
=L_{v_0v_1}\cdots L_{v_5v_6}
\]
belongs to the represented actual corner \(\pi(p_o C^*(G)p_o)\), because the endpoint factors are \(P_o\) and it is the image of that literal scaled word. Equation (2) and cancellation of the intermediate \(J_vJ_v^*\)'s give its restriction to \(R_o\mathcal K=P_o\mathcal K_+\) as the product of the six signed flips in the written order. In particular write
\[
B_1=F_1F_2F_3F_4F_5F_6,\qquad B_2=F_4F_5F_6F_7F_8F_9.
\]
Each \(B_i\) maps \(R_o\mathcal K\) onto itself (its unsigned bit displacement is \(c_i\in C\)), and its restriction is a unitary on this nonzero four-dimensional subspace.

Moving all six factors of \(B_1\) past all six factors of \(B_2\) contributes one minus sign for each pair of distinct coordinate indices and none for an index equal to itself. The supports have overlap of size3, so
\[
B_1B_2=(-1)^{6\cdot6-3}B_2B_1=-B_2B_1.
\]
Both products remain unitary on \(R_o\mathcal K\). Hence they are nonzero, and the two loop images do not commute. This proves that the universal corner itself is noncommutative, since a commutative C*-algebra cannot have noncommuting images under a *-representation:
\[
\boxed{p_o C^*(G)p_o\text{ is noncommutative for this connected K}_{2,3}\text{-free 128-vertex graph}.}
\]

This example does not contradict the new sharp 2^{D−1}-subhomogeneity theorem; here D=9 and the whole representation has dimension256, and a corner can be noncommutative within a finite-dimensional irreducible matrix block. It pinpoints genuine projective monodromy of signed square relations: a cube quotient can have closed bit-displacement paths whose signed lifts anticommute. Thus the proof of the general theorem legitimately uses finite square-path classes and does not silently rely on global rank-one corners/flatness. The explicit counterexample addresses the suggested Remark3.7 route rather than an additional numbered conjecture.

Native Lean verification is pending.