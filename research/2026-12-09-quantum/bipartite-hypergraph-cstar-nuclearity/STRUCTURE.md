# Appendix: explicit finite spectral fibers and a polytopal model of K₂,₃-free bipartite graph C*-algebras

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Research preprint draft · 9 December 2026.** Two independent specialist-level internal AI mathematical and primary-scope audits passed. Not externally peer reviewed; priority and correctness remain provisional. Native Lean verification is pending.

This strengthens the subhomogeneity construction in the main manuscript. Throughout, G is a finite K₂,₃-free bipartite graph with maximum degree D≥1, A(G) is exactly the universal projection-partition algebra (1), and we use the notation of Sections 2–4 of the main theorem (partial bijections φ_{xy}, central Z_k, spectral atoms, signed edge transports). The statements below describe the fibers over the central power sums and give a finite, explicit faithful continuous-matrix model. They do not claim that these variables generate the entire center, that all possible tuples give nonzero fibers, or that the model fills a direct sum of continuous-function algebras without boundary restrictions.

## A. Finite combinatorial state graph

Fix a multiset t of D nonnegative real numbers with sum one. Let \(A_t\) be the quotient of A(G) imposing the central equations
\[
Z_k=\left(\sum_{j=1}^D t_j^k\right)1,\qquad 1\le k\le D.
\]
This quotient may be zero. In the nonzero case the proof of the main theorem applies in the quotient itself, without selecting an irreducible representation: at each nonzero corner the joint spectrum of the commuting local compressions is finite, and has precisely the padded multiset t at each joint spectral atom by Newton's identities. Thus the possible tuples are known in advance.

Start with the finite list \(\mathcal S(t)\) of all X=(x,λ) where \(\lambda:N(x)\to[0,1]\) has multiset of entries t after padding with D−|N(x)| zeros. A possible vertex is allowed even if its projection in A_t will be zero. This list includes no impossible tuple with \(\sum\lambda_z\ne1\).

If λ_y>0 for an adjacent base vertex y, define the tentative tuple μ on N(y) by
\[
\mu_w=
\begin{cases}
\lambda_{\phi_{yx}(w)},&\phi_{yx}(w)\text{ defined};\\
0,&\text{otherwise}.
\end{cases}
\tag{A1}
\]
A transition \(X\to(y,\mu)\) is admitted if every unmatched entry of λ is zero. Then μ has exactly the same padded multiset; since \(\mu_x=\lambda_y>0\) and the two partial bijections are inverse, the reversed transition is admitted and returns to X. In particular the transitions form a simple bipartite graph on the list, with at most one neighbor over each neighboring base vertex. Each edge receives weight
\[
t_{XY}=\lambda_y=\mu_x>0.
\]

Mark a vertex bad if some λ_y>0 fails the admission test. Remove every connected component of the transition graph containing a bad vertex. This discards only necessarily zero spectral atoms: the transport identity (3) says that any nonzero actual spectral atom has all required transitions admitted, and has a nonzero atom at the other endpoint of each such transition. Since the transitions are reversible, nonzeroness propagates along the transition graph.

Next remove every remaining connected component that has a two-edge walk with distinct endpoints but no second common intermediate vertex. This also discards only necessarily zero atoms. Indeed any surviving actual nonzero atom implies all atoms of its component are nonzero; for such actual atoms the necessity of an alternate square was proved in Lemma 4. No component has three common intermediate vertices by the local injectivity of its projection to G. Thus the remaining finite graph R_t is bipartite, has the (0,2) property, has degree ≤D, contains every nonzero spectral atom of A_t, and satisfies
\[
\sum_{Y\sim X}t_{XY}=1
\tag{A2}
\]
because every positive slot of a remaining vertex has exactly one admitted transition and all such transitions stay in its component.

Along each square X−Y−Z−W−X, with underlying base vertices x,y,z,w, the four base vertices are distinct: the opposite equalities x=z or y=w would contradict local injectivity at Y or X. Thus φ_{xy}(w)=z and φ_{xw}(y)=z. By (A1) the weights obey the exact identity
\[
t_{XY}=t_{WZ},\qquad t_{YZ}=t_{XW}.
\tag{A3}
\]
In particular the products of weights along both length-two routes agree. All this reasoning is combinatorial in the multiset of labels; numerical magnitudes beyond equality and positivity are not needed.

## B. Finite signed-path C*-algebra

Define \(B_t\) by generators e_X for X∈R_t and directed-edge symbols l_{XY} for X∼Y. The e_X are orthogonal projections (both colors in the same partition), with sum one. The relations are
\[
l_{YX}=l_{XY}^*,\quad e_Xl_{XY}e_Y=l_{XY},\quad
l_{XY}l_{YX}=e_X,\quad
l_{XY}l_{YZ}=-l_{XW}l_{WZ}
\tag{B1}
\]
for each edge and every square X−Y−Z−W−X. Zero generators or the zero algebra are allowed. The universal C*-algebra exists: all e_X and l_{XY} have norm at most one under the relations, so take the usual bounded universal completion (zero if no nonzero representation). For empty R_t put \(B_t=0\).

It is finite dimensional. Every product of generators and their adjoints either vanishes or reduces to a walk product (including isolated e_X as length-zero products), by the support and orthogonality relations. Each backtrack removes a pair of factors and each square replacement changes sign by (B1). The finite walk-class proof of Section 4 bounds the classes starting at each X by \(2^D\). Consequently the entire *-algebra generated by these symbols is in a finite-dimensional span, hence norm closed. This gives, in particular, an explicit bound \(\dim B_t\le |R_t|2^D\). We do not assume path independence: closed paths can yield noncommuting operators. Any inconsistent signed walk relation may force a component to vanish; this is already included in the universal relations.

Let \(e_L,e_R\) be the two orthogonal sums of vertex projections belonging to the colors (not generally central), and put
\[
W=\sum_{X\in L,\ Y\in R,\ X\sim Y}\sqrt{t_{XY}}\,l_{XY}.
\]
Then \(WW^*=e_L,\ W^*W=e_R\). To see this, the diagonal term at X in WW* is \(\sum_Y t_{XY}e_X=e_X\). Off-diagonal terms between distinct left X,Z either have no common adjacent Y and vanish or have exactly two routes via Y and W' with equal coefficient by (A3) and opposite signs by (B1). The same argument on the right proves W*W=e_R. In particular e_L=0 implies e_R=0 and the algebra is zero.

## C. Exact isomorphism of central fiber with a finite-dimensional corner

In the left corner \(C_t=e_L B_t e_L\), define projections indexed by the original base vertices:
\[
q_x=\sum_{\substack{X\in L\\X\text{ over }x}} e_X,\qquad
q_y=W\left(\sum_{\substack{Y\in R\\Y\text{ over }y}}e_Y\right)W^*
\quad(x\in U,\ y\in V).
\tag{C1}
\]
They are two partitions of the left-corner identity e_L by B, and nonincident base cross-products vanish: every contributing l_{XY} must lie above an edge xy. Hence (C1) gives a homomorphism A(G)→C_t. To verify its central power sums and recover its atoms, compute
\[
q_xq_yq_x=\sum_{X\text{ over }x}\lambda_y e_X
\tag{C2}
\]
with \(\lambda_y=0\) if y is a nonneighbor. In fact expand using W from B; any cross term e_X q_y e_Z for distinct X,Z over the same x requires a common Y over y adjacent to both X,Z, impossible by local injectivity. A diagonal term contributes exactly \(t_{XY}e_X=\lambda_y e_X\). For a right base y, the reverse formula is obtained by conjugating with W* and W, giving \(\sum_{Y\text{ over }y}\mu_x e_Y\) in the right corner. Each tuple has the padded multiset t, so all central equations for A_t hold. This defines \(\Psi:A_t\to C_t\).

In the finite lists, distinct tuples above a given base vertex are distinct joint spectral values. By finite joint spectral calculus applied to (C2), the image of the actual atom \(P_X\) in A_t is exactly e_X on the left, or \(W e_Y W^*\) on the right. Here, a possibly zero atom is understood as the joint spectral projection onto the listed tuple, zero if not in the actual joint spectrum. This assertion follows by polynomial interpolation in the commuting compressions with their finite specified possible eigenvalues; for example, for each unwanted distinct tuple choose a differing coordinate and its normalized linear vanishing factor, and multiply all such factors, with p_x as the unit of its corner.

The map Ψ is onto. Every even-length walk product starting and ending on the left factors into length-two products \(l_{XY}l_{YZ}\). For each such segment,
\[
e_X(W e_Y W^*)e_Z=\sqrt{t_{XY}t_{YZ}}\,l_{XY}l_{YZ}.
\tag{C3}
\]
The strictly positive scalar can be removed. The atom images just described therefore generate every even walk, as well as each length-zero e_X, which span the left corner.

For injectivity construct a homomorphism \(\Theta:B_t\to M_2(A_t)\) as follows. Use the actual joint spectral projections in A_t, with zero at any missing tuple, and the actual normalized edge products \(V_{XY}=t_{XY}^{-1/2}P_XP_Y\) (valid also for zero atoms). Put \(e_X\mapsto E_{11}\otimes P_X\) on the left, \(e_Y\mapsto E_{22}\otimes P_Y\) on the right, and \(l_{XY}\mapsto E_{12}\otimes V_{XY}\) for left-right edges, with adjoint on reversed edges. All atoms are in the kept graph, as shown in A, and the actual atom relations (5)–(7) verify (B1), including when a component is zero. Thus Θ is a well-defined unital homomorphism if nonzero. Under Θ,
\[
W\longmapsto E_{12}\otimes
\left(\sum_{X\in L,Y\in R}P_XP_Y\right)
=E_{12}\otimes 1,
\]
since all nonzero atom products are exactly the admitted edges and each color sum is the identity. Consequently Θ restricted to the left corner maps (C1) back to \(E_{11}\otimes p_x\) or \(E_{11}\otimes p_y\). The composition with Ψ is the faithful corner inclusion of A_t. Therefore
\[
\boxed{A_t\;\cong\; e_L B_t e_L.}
\]
This also covers zero fibers: the homomorphism from A_t onto the left corner forces it to vanish if A_t=0, and the converse follows from Θ and its composition. Both colors in B_t then vanish together.

## D. A finite polytopal continuous-matrix realization

There are only finitely many equality patterns for the multiset t. Fix a pattern P specified by m_0 zero slots and m≥1 distinct ordered positive values with multiplicities m_1,...,m_m summing with m_0 to D. Let
\[
K_P=\{(a_1,\ldots,a_m):0\le a_1\le\cdots\le a_m,\ 
\textstyle\sum_{i=1}^m m_i a_i=1\},
\]
a compact polytope. Its strict region has \(0<a_1<\cdots<a_m\); every multiset of nonnegative entries summing to one determines exactly one such P and a point of the strict region. The state graph R_P and the algebra B_P of A–B are combinatorially fixed on that strict region: tuples use labels 0,1,...,m with stipulated multiplicities and padding, positivity means nonzero label and every transition, removal, and signed relation depends only on those labels.

Keep this fixed graph and algebra on the entirety of K_P, with weight \(t_{XY}(a)=a_i\) when an edge has label i. Equations (A2) and (A3) remain true on the closed polytope; an edge's weight may now be zero. Thus the finite sum W(a) of B with coefficients \(\sqrt{a_i}\) is still a unitary map between the two color corners, continuously in a. The projection functions q_x(a),q_y(a) of (C1) satisfy the original graph relations for every a including boundary. We do not assert atom recovery (C2)–(C3) for a boundary point where labels merge or disappear. The graph relations alone yield a homomorphism
\[
\Phi_P:A(G)\longrightarrow C(K_P,e_L B_Pe_L).
\]
The diagonal sum of these maps over the finitely many patterns is injective. Indeed every nonzero irreducible representation has a multiset t by (4), so factors through A_t. Its pattern P and actual positive values a belong to the strict region. There the evaluation of Φ_P is exactly the quotient to A_t followed by the isomorphism C, and hence sees every irreducible representation factoring through that quotient. Nonzero elements of a C*-algebra are separated by irreducible representations. Therefore
\[
A(G)\ \hookrightarrow\ \bigoplus_P C(K_P,e_LB_Pe_L).
\]
The image is explicitly the C*-subalgebra generated by the finitely many projection functions (C1). Every coefficient algebra is finite dimensional and determined by a finite signed walk algebra. This is an exact faithful realization by a finite family of compact polytopes and finite-dimensional C*-algebras. The construction neither identifies the boundary gluing conditions with unrestricted section data nor implies that the full original hypergraph algebra before reduction is subhomogeneous.
