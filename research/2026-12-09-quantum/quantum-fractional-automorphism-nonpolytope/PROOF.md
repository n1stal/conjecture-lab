# Quantum fractional automorphisms need not form a polytope

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proofs independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original question and priority

Pedro Baptista, Gabriel Coutinho, Chris Godsil and Simon Schmidt, *Compact graphs and quantum automorphisms*, arXiv:2606.13928v1 (June 11, 2026), https://arxiv.org/html/2606.13928v1. Definition 1 (lines 58–76) uses the universal unital graph quantum automorphism C*-algebra with magic unitary u commuting with the ordinary adjacency matrix A. Definition 2 (lines 117–124) defines
\[
QP(A)=\{(\rho(u_{xy}))_{x,y}:\rho\text{ is a state on }C(G^+_{\mathrm{aut}}(X))\}.
\]
It is compact and convex by Lemma 4. The first question in Section 5 (lines 528–532) asks whether QP(A) is always a polytope. We answer this yes/no question in the negative, by an explicit ordinary connected simple graph. The follow-up classification of exactly which graphs have polytopal QP(A), and the other questions in §5 apart from the polytopality-invariance question Q3 proved below, are not asserted solved here.

The construction uses the well-known magic-square linear system of Peres and Mermin. The use of parity assignment graphs and their quantum isomorphism via the magic-square representation is prior art: A. Atserias et al., *Quantum and non-signalling graph isomorphisms* (2019), and D.E. Roberson and S. Schmidt, *Solution group representations as quantum symmetries of graphs*, J. London Math. Soc. (2022), DOI https://doi.org/10.1112/jlms.12664, arXiv:2111.12362, §6. We supply all relevant graph, representation and operator identities directly below, rather than assuming any colored decoloring theorem or faithfulness of a finite-dimensional representation. The new point is identifying a genuine exposed face of the **universal** quantum fractional automorphism set, with a linear image exactly a Euclidean disk. Merely finding one disk-shaped subset in an image of a representation would not establish nonpolytopality.

Expanded searches for the exact question, title, author names, QP(A), quantum fractional automorphisms and nonpolytope through Dec 9, 2026 found the original paper and relevant known quantum isomorphism constructions but no matching solution. Searches restricted to public-indexed Conjectures.io, Palomar, TrueTuring, EvidencePress, Hexagon and Left to Solve showed no matching full result. Full LAIF arXiv:2612.01141v1 HTML has no occurrences of "quantum fractional" or "Baptista". This is a provisional literature screen, not a proof of priority. No compilation or external filing.

## Theorem

There is an explicitly specified uncolored ordinary connected simple graph on 216 vertices for which an exposed face of QP(A) has a two-dimensional linear image equal to the closed Euclidean unit disk. Hence QP(A) is not a polytope.

### 1. The explicit ordinary graphs

Let the nine variables be the cells (i,j), 1≤i,j≤3, of a square. The six contexts are the three rows R_1,R_2,R_3 (numbered c=1,2,3) and the three columns C_1,C_2,C_3 (numbered c=4,5,6). Two contexts of the same type are disjoint, while a row and column meet in precisely one variable.

Make two graphs H_0 and H_1. For each graph k∈{0,1} and each context c, choose signs s_c^(0)=+1 for all c, and s_c^(1)=+1 except s_6^(1)=−1. The four core vertices in context c are all triples of signs α=(α_j) indexed by that context such that \(\prod_{j\in c}\alpha_j=s_c^{(k)}\). Thus there are 24 core vertices. Connect distinct core vertices in the same context; these form K4. For core vertices (c,α),(d,β) belonging to different contexts, connect them exactly when c,d meet in one variable j and α_j≠β_j. This is a precise unweighted simple undirected graph rule.

Each core vertex has degree 3+3×2=9 in the core: each of its three opposite-type contexts has two assignments giving the opposite sign on their common variable. The core is connected, since every context is internally connected and any row and column have cross edges.

To each core vertex of context c attach exactly c private leaves, each incident just to that core vertex. There are 4(1+2+⋯+6)=84 leaves. Each H_k has 108 vertices, the core vertices in context c have degree 9+c, and leaves have degree 1. Therefore the six core contexts are distinguished by their actual ordinary degrees. No vertex colors are used.

Let X be the disjoint union H_0 ⊔ H_1, and write A=A(X). It has 216 vertices and exactly the two connected components described. The complement \(\overline X\) is connected, since it contains every edge between the two nonempty components of X. For every magic unitary u, uJ=Ju=J and uI=Iu, so u commutes with A iff it commutes with J-I-A. The two universal graph algebras with their indexed generators, and thus their QP sets, coincide. It suffices to work with X; its complement is the claimed connected witness.

### 2. A central swap projection and a true exposed face

Work in the full universal unital C*-algebra \(\mathcal A=C(G^+_{\mathrm{aut}}(X))\) with its magic unitary u. As usual, projections in each row/column are pairwise orthogonal.

Write I_0,I_1 for the two component vertex sets. For every positive integer m, \(Au=uA\) implies \(A^m u=u A^m\); multiplying an entry of this equation on the left by u_{xa} and on the right by u_{yb}, with the relevant row and column orthogonalities, gives
\[
((A^m)_{xy}-(A^m)_{ab})u_{xa}u_{yb}=0.
\]
If x,y lie in the same component and a,b in different components, some m has (A^m)_{xy}>0 and (A^m)_{ab}=0. This holds also for x=y since all vertices have a neighbor, so a length-two closed walk exists. The product is zero. Similarly, if x,y lie in different components and a,b in the same, apply the same identity with a walk from a to b. In particular, the quantum permutation preserves the connectivity equivalence relation.

For x∈I_k put \(p_{x,l}=\sum_{a\in I_l}u_{xa}\), an actual projection. For x,y∈I_k the preceding relation gives both
\(p_{x,l}(1-p_{y,l})=0\) and \((1-p_{x,l})p_{y,l}=0\). Thus the projections agree for all x∈I_k; denote the common projection by p_{kl}. Likewise the column sums \(\sum_{x\in I_k}u_{xa}\) are constant for a∈I_l, and by summing the block and using |I_k|=|I_l|=108, they equal p_{kl}. The scalar 2×2 block-sum matrix p_{kl} has projection entries with each row and column summing to 1. Hence p_{01}=p_{10}=:p and p_{00}=p_{11}=1-p.

For every u_{xa} its row-block sum is p or 1-p, so p u_{xa}=u_{xa}p equals u_{xa} for an off-component entry and 0 for a same-component entry. Hence p is a central projection of the full algebra. Its central corner pA has identity p; in this paragraph and below write \(\mathcal A\) for the C*-algebra, so the corner is \(p\mathcal A\).

Fix any x_0∈I_0. Define the real linear functional \(L(M)=\sum_{a\in I_1}M_{x_0a}\). For M=ρ(u), L(M)=ρ(p) lies in [0,1]. Section 5 constructs an actual representation with p=1, so L reaches 1. Thus
\[
F=\{M\in QP(A):L(M)=1\}
\]
is a nonempty exposed face of the exact QP(A), not a relaxation. For any state producing M∈F, one has ρ(1-p)=0, and by the C*-state Cauchy–Schwarz inequality ρ((1-p)a)=0 for every a. Therefore ρ restricts to a state on p\(\mathcal A\) and its values on every a equal those on pa. We can reason in that corner with unit p denoted 1. In the corner the entire magic matrix is off-diagonal between the components; its I_0×I_1 block V is a square magic isomorphism satisfying \(A(H_0)V=VA(H_1)\). Crucially this holds for every state in F, even infinite-dimensional universal representations.

### 3. Exact magic-square operators in every state of the face

A magic unitary commuting with adjacency preserves degree: letting d=A1 be the scalar degree vector, u d=d follows from uA=Au and u1=1. Multiplying its x-th equation by u_{xa} gives \((d_a-d_x)u_{xa}=0\). Thus in V each core→core block stays within one context c, because the ordinary degrees 9+c are distinct from each other and from leaf degree 1. Core-to-leaf entries vanish. In each context c, let V^c be the actual 4×4 magic block indexed by source assignments α with parity s_c^(0)=1 and target assignments β with parity s_c^(1). These are magic blocks with the full corner identity because the other entries in their rows and columns vanish.

For a variable j in context c define the row and column sign sums
\[
R^c_j(\alpha)=\sum_\beta \beta_j V^c_{\alpha\beta},\qquad
C^c_j(\beta)=\sum_\alpha \alpha_j V^c_{\alpha\beta}.
\]
Each is a selfadjoint involution by the orthogonal row/column projection partition.

Suppose c and d meet in the single variable j. Evaluate the intertwining equation \(V A(H_1)=A(H_0)V\) at row (c,α) and column (d,δ). All contributions from leaf indices vanish by degree. On the left the entries of V are within context c and the cross adjacency tests whether β_j≠δ_j. On the right the entries of V are within d and the cross adjacency tests whether γ_j≠α_j. Hence
\[
\sum_{\beta:\,\beta_j\ne\delta_j}V^c_{\alpha\beta}
=\sum_{\gamma:\,\gamma_j\ne\alpha_j}V^d_{\gamma\delta},
\quad
\alpha_j R^c_j(\alpha)=\delta_j C^d_j(\delta).
\]
The second equality follows from the first by expressing the indicators as \((1-\beta_j\delta_j)/2\) and \((1-\gamma_j\alpha_j)/2\) and using row/column sums 1.

It follows that \(\alpha_j R^c_j(\alpha)\) is independent of the source assignment α and equals \(\delta_j C^d_j(\delta)\) independently of δ. Call this involution T_j. These operators are also obtained from the row sign sum in d: since \(C^d_j(\delta)=\delta_j T_j\), column orthogonality gives
\[
C^d_j(\delta)V^d_{\gamma\delta}=\gamma_j V^d_{\gamma\delta},
\quad
T_j\sum_\delta\delta_j V^d_{\gamma\delta}=\gamma_j 1.
\]
Multiplication by T_j using T_j²=1 now gives \(\gamma_j R^d_j(\gamma)=T_j\). Thus the same T_j is read from either of its two contexts. In every context the three T_j commute since they are sign sums in a fixed common row partition. Their product is the ratio of the two context parities:
\[
\prod_{j\in c}T_j
=\left(\prod_{j\in c}\alpha_j\right)
 \sum_\beta\left(\prod_{j\in c}\beta_j\right)V^c_{\alpha\beta}
=s_c^{(1)}1.
\]
This proves the exact magic-square relations in the full central corner. No state-dependent operator equalities have been inferred merely from a zero expectation.

Let \(a=T_{11},b=T_{12},c=T_{21},d=T_{22}\) (the letters c,d here denote operators). The two first row products and two first column products, all +1, give
\(T_{13}=ab,T_{23}=cd,T_{31}=ac,T_{32}=bd\).
The third row product +1 gives \(T_{33}=acbd\), since row operators commute and square to 1. The third column product −1 gives \(T_{33}=-abcd\). Thus acbd=−abcd and multiplying on the left by a and on the right by d yields
\[
cb=-bc.
\]
In particular b,c are anticommuting selfadjoint involutions, an exact universal algebra identity in this corner.

### 4. A linear image contained in the disk

Read b and c from fixed all-positive source rows of contexts R_1 and R_2, respectively (the all-positive assignments have parity +1 in H_0). Let \(\ell_b(M)\) be the signed sum of entries in that R_1 source row to the target R_1 context, with coefficient β_(1,2); similarly \(\ell_c(M)\) is the signed sum in that R_2 source row, with coefficient β_(2,1). These are explicit real linear functionals on the ordinary 216×216 matrices M. For every M∈F produced by ρ, they equal ρ(b),ρ(c).

For real v,w, anticommutation gives \((vb+wc)^2=(v^2+w^2)1\). The C*-identity implies \(\|vb+wc\|=\sqrt{v^2+w^2}\). Since a state has norm 1, the expectation pair \((x,y)=(\ell_b(M),\ell_c(M))\) satisfies \(|vx+wy|\le\sqrt{v^2+w^2}\) for all v,w and thus \(x^2+y^2\le1\). This establishes containment of the full image of the face in the closed disk.

### 5. Every point of the disk is realized by a graph quantum permutation

Use the actual two-qubit Pauli observables \(X=\begin{pmatrix}0&1\\1&0\end{pmatrix}\), \(Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}\), \(Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}\). Put
\[
(T_{ij})=
\begin{pmatrix}
X\otimes I&I\otimes X&X\otimes X\\
I\otimes Z&Z\otimes I&Z\otimes Z\\
X\otimes Z&Z\otimes X&Y\otimes Y
\end{pmatrix}.
\]
All entries are selfadjoint involutions in M4(C). In each row or column the three entries commute. For the first two rows and columns their products are visibly +I. For row 3, \((X\otimes Z)(Z\otimes X)=(XZ)\otimes(ZX)=Y\otimes Y\), so its product is +I. For column 3, \((X\otimes X)(Z\otimes Z)=(XZ)\otimes(XZ)=-Y\otimes Y\), so its product is −I. These are the exact six context parities.

For each context c and each source and target assignment α,β of H_0,H_1, respectively, put
\[
W^c_{\alpha\beta}=\prod_{j\in c}\frac{I+\alpha_j\beta_j T_j}{2}.
\]
Because within c the three T_j commute, this is their joint spectral projection for the sign vector σ_j=α_jβ_j. The eight sign-pattern projections sum to I, are pairwise orthogonal, and those whose product of signs is not s_c^(1) vanish, by the product identity. Both for fixed α and for fixed β, the legitimate opposite assignments biject to the four sign patterns of parity s_c^(1). Thus W^c is magic, and its row/column marginals give exactly \(\sum_\beta\beta_j W^c_{\alpha\beta}=\alpha_j T_j\) and \(\sum_\alpha\alpha_j W^c_{\alpha\beta}=\beta_j T_j\), by elementary spectral projection identities.

Let W on the 24 core vertices be the block diagonal matrix of W^c, zero between distinct contexts. This magic isomorphism intertwines the core adjacencies: within one context each adjacency is J_4-I_4, and W^c commutes with that; between two disjoint contexts the cross adjacencies vanish; across two intersecting contexts, the equality of the two signed marginal expressions just proved is precisely the entrywise adjacency intertwining displayed in Section 3.

Extend W to the full 108×108 graph block \(\widetilde W\). On core vertices use W; for leaves label them by their parent (c,α) and number t∈{1,…,c}. Between two leaves with the same context and the same number t put the W entry of their parents, and put zero between all other leaf pairs or core/leaf pairs. This is magic because each core context and each same-context same-number leaf block is magic, with all other entries zero. It intertwines the full H_0,H_1 adjacencies: on core-core entries this is the old core intertwining; on leaf-leaf entries both products vanish; for a core of context c and a leaf of context d, the only nonzero parent/leaf adjacency contribution on each side is the corresponding W parent entry if c=d and 0 otherwise. The reverse core/leaf case follows by the same parent incidence identity. This exactly verifies the ordinary graph edges, not just the colored cores.

Since adjacency matrices are symmetric and scalar, \(\widetilde W^{\mathsf T}\) is a reverse magic isomorphism (transpose the entrywise intertwining; scalar coefficients commute with every matrix entry). Therefore the actual 216×216 magic unitary
\[
U=\begin{pmatrix}0&\widetilde W\\\widetilde W^{\mathsf T}&0\end{pmatrix}
\]
commutes with A and determines a unital *-representation \(\pi:\mathcal A\to M_4(\mathbb C)\) by universality, with π(p)=I. For any real x,y with x²+y²≤1, the density
\[
D_{x,y}=\frac{I_2}{2}\otimes\frac{I_2+xX+yZ}{2}
\]
is positive semidefinite of trace one (since \((xX+yZ)^2=(x^2+y^2)I_2\)). The state \(\rho(a)=\mathrm{Tr}(D_{x,y}\pi(a))\) gives M∈F and b=I⊗X,c=I⊗Z in this representation, so \(\rho(b)=x,\rho(c)=y\) by traces of Pauli matrices. Thus every disk point is realized in the image of F.

### 6. Conclusion

The image of the genuine exposed face F of the universal QP(A) under the real linear map \(M\mapsto(\ell_b(M),\ell_c(M))\) is exactly the closed unit disk. Every point of its boundary circle is extreme. If QP(A) were the convex hull of finitely many points, its exposed face F would be the convex hull of a subset of those finitely many points, and their linear image would also be the convex hull of finitely many points. The disk is not such a polytope. Contradiction.

This proves that QP(A) is not always a polytope, even for connected ordinary uncolored unweighted simple graphs (take the complement of X), answering the first yes/no question in §5 of the source. The proof uses the full universal state space, not merely an approximation, finite-dimensional subset or a chosen faithful model. The complete classification of polytopal cases is not part of this result.

## Companion: polytopality of QP is not invariant under quantum isomorphism

This also answers in the negative the final precise yes/no question of the same source, Section 5 lines 538–539: whether QP is a polytope for one graph if and only if for a quantum-isomorphic graph. The companion was suggested independently by IDP. We prove the stronger explicit pair statement, using the very same graphs above: Y=H_0⊔H_0 is quantum isomorphic to X=H_0⊔H_1, but QP(A(Y)) is a polytope (indeed equals the classical automorphism polytope), whereas QP(A(X)) is not. Both can be made connected by taking complements.

### 7. The homogeneous core is quantum-classical at the level of its generators

Consider any magic automorphism V of H_0, with coefficients in any unital C*-algebra B (no finite-dimensional assumption). Degrees force core vertices to stay within their exact contexts, and leaves to stay leaves. In the core the derivation of Section 3 works identically, except now both source and target context parities are all +1. The operators T_{ij} from the shared row and column sign sums are now selfadjoint involutions with all six contextual products +1 and each context pairwise commuting.

With a=T_{11},b=T_{12},c=T_{21},d=T_{22}, the first two rows and columns give T_{13}=ab,T_{23}=cd,T_{31}=ac,T_{32}=bd and known commutations [a,b]=[a,c]=[b,d]=[c,d]=0. The equality of the third row and third column products gives acbd=abcd, so cb=bc. Commutativity of the third column gives abcd=cdab. Since both b,c now commute with each other and with a,d, this equality is adbc=dabc; right multiplication by (bc)^{-1} gives ad=da. All a,b,c,d commute, and every T_{ij} is their product. For fixed α in a context, the row partition projections obey
\[
V^c_{\alpha\beta}=\prod_{j\in c}\frac{1+\alpha_j\beta_j T_j}{2},
\]
because expanding the right side in the fixed source row projection partition retains exactly the target assignment β having all three specified signs. Thus all core magic entries of V commute. Their generated unital algebra is a finite-dimensional commutative algebra, generated by finitely many projections.

Its simultaneous zero/one evaluations give ordinary core permutation matrices preserving each context and core adjacency: they are scalar magic matrices and the actual core intertwining identities hold at each evaluation. Write e_σ for the mutually orthogonal joint spectral projections indexed by these core permutations σ, discarding zero projections. They sum to 1 and \(v_{xy}:=V_{xy}=\sum_{\sigma:\sigma(x)=y}e_\sigma\) for any pair of core vertices x,y. No claim is made that the leaf generators commute; only the core entries do.

### 8. The leaf gadgets preserve classical first-moment polytopality

Write a leaf of a core vertex x as (x,t), t=1,…,c(x). Let w_{(x,t),(y,s)} be the corresponding leaf-to-leaf entries in V. Because all core-to-leaf magic entries are zero, evaluate \(VA(H_0)=A(H_0)V\) at core x and leaf (y,s), and at leaf (x,t) and core y. The unique-parent adjacency identities give respectively
\[
\sum_{t=1}^{c(x)}w_{(x,t),(y,s)}=v_{xy}
\quad\text{for each }s,
\qquad
\sum_{s=1}^{c(y)}w_{(x,t),(y,s)}=v_{xy}
\quad\text{for each }t.
\]
In particular if v_{xy}=0 each such w is zero; and if c(x)≠c(y), degree preservation gives v_{xy}=0. For c(x)=c(y), the leaf block has projection entries summing by rows and columns to v_{xy}; none of this requires cross-block commutativity.

Let ρ be any state on B. Choose a random classical core permutation σ with probabilities ρ(e_σ). Then the probability σ(x)=y is \(q_{xy}:=\rho(v_{xy})\). Whenever q_{xy}>0, the numerical matrix
\[
K^{xy}_{ts}=\frac{\rho(w_{(x,t),(y,s)})}{q_{xy}}
\]
is nonnegative and doubly stochastic of size c(x)=c(y), by the two displayed sum identities. By Birkhoff–von Neumann, it is a convex combination of bijection permutation matrices on these leaves. Conditionally on the sampled σ, for each core vertex x choose a random bijection of its private leaves to the private leaves of σ(x), with this distribution for K^{x,\sigma(x)}. The choices may be made independently for different x. Pairs q_{xy}=0 occur with probability zero and need not be sampled.

The sampled full permutation is an actual graph automorphism of H_0: it acts as a core automorphism and maps every private leaf to the leaf of its mapped parent. Its expectation matrix exactly equals (\rho(V_{xy})) on core entries, because of the distribution of σ, and on each leaf block it equals \(q_{xy}K^{xy}_{ts}=\rho(w_{(x,t),(y,s)})\) (including q=0 by the vanishing sum and positivity); cross-type entries both vanish. Thus every first-moment matrix of any magic automorphism of H_0 belongs to P(A(H_0)), even if V's leaf entries do not commute with each other or core entries. Conversely classical permutations realize every convex combination of P, so
\[
QP(A(H_0))=P(A(H_0)).
\]

### 9. The quantum-isomorphic pair and its different QP geometry

Let Y=H_0⊔H_0, with two distinct copies of the same labeled 108-vertex graph. The connected-component block argument of Section 2 applies to Y, giving the central projection p for component swapping. For any state ρ on the universal quantum automorphism algebra of Y, decompose it across the central corners p and 1-p with respective weights ρ(p) and 1−ρ(p), omitting a weight-zero corner. In the no-swap corner the two diagonal blocks of its magic unitary are arbitrary magic automorphisms of H_0 and all off-diagonal entries zero. In the swap corner the two off-diagonal blocks are arbitrary magic automorphisms of H_0 after identifying the copies, and all diagonal entries zero. Each block is unital in that corner. By Sections 7–8, in each corner the state evaluation of each allowed block is a classical convex combination of automorphism matrices of H_0. Independently sample the two classical block permutations using these two marginal distributions, and assemble the corresponding component-preserving or component-swapping actual graph automorphism of Y. Its expectation equals the quarter/block matrix of the given state in that corner. Finally mix the two sectors with the central weights. This proves \(QP(A(Y))\subseteq P(A(Y))\); the reverse inclusion is automatic, hence QP(A(Y)) is a polytope. No assertion of cross-block algebraic independence was needed.

The explicit \(\widetilde W\) of Section 5 is a magic isomorphism H_0→H_1, so an actual magic isomorphism from Y to X is the block diagonal matrix \(\operatorname{diag}(I_{108},\widetilde W)\), with scalar identities interpreted in M4(C). It intertwines the two actual adjacencies by the two block equations. This is even finite-dimensional tensor-strategy quantum isomorphism; also the paper's Definition 14 only requires a unital C*-algebra. Thus X and Y are quantum isomorphic despite one QP set being nonpolytopal and the other being a classical polytope.

Finally complement both graphs. The complements are both connected since the original graphs each consist of two nonempty connected components. The same magic isomorphism intertwines their complementary adjacencies because it intertwines the original adjacencies and satisfies UJ=JU, UI=IU. Each graph's QP set is unchanged by complement, as above. We have therefore disproved the precise polytopality-invariance question even among connected ordinary unweighted simple graphs of the same order. In particular there cannot always be an affine bijection between the two QP sets of quantum-isomorphic graphs, which is one precise obstruction to the adjoining informal preservation question. This companion uses one construction and one combined result, not a second independent filing.

Both Q1 and Q3 arguments were independently audited twice, for exact mathematics and literal primary scope.