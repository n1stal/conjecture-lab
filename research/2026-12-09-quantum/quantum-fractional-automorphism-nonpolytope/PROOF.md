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

## Optional smaller witness: 48 vertices, no leaf gadgets

This strengthens the order of the same QP nonpolytope and noninvariance result, not a separate result. The main self-contained 216-vertex proof already suffices. This smaller version uses the previously dual-audited uncolored magic-square fiber-Walsh argument, restated explicitly for cross-parity quantum isomorphism below.

Take the unmarked 24-vertex cores G_0,G_1 of the two graphs in Section 1 of the main proof above, with all context parities positive in G_0 and just last column negative in G_1. Put X'=G_0⊔G_1, Y'=G_0⊔G_0. Both have order 48. Core connectivity and exact quantum isomorphism W from the main proof give an actual magic isomorphism diag(I,W) Y'→X'.

## 1. Unmarked context-block sums are central for the cross-parity isomorphism

Let V be any magic isomorphism G_0→G_1 over a unital C*-algebra, and B the algebra generated by its entries. Both graphs have 6 fibers of four assignment vertices. For an adjacent pair in either same fiber the number of common neighbors is exactly four (the other two fiber vertices, plus two inconsistent assignments at the unique opposite context where their signs agree); for an adjacent pair in opposite fibers it is exactly two (one in each of the two fibers). Thus the fiber relation matrix F is determined by adjacency and its square: F_{uv}=1 iff u=v or A_{uv}=1 and (A²)_{uv}=4. Magic row/column sandwiching of the scalar equations A_0 V=VA_1, A_0² V=VA_1² preserves the relation, implying \(F_0V=VF_1\). Consequently for source and target contexts c,d the common row and column sum on the 4×4 block is a single projection p_cd; P=(p_cd) is magic on the six contexts. Every entry of the block is supported on p_cd.

The Walsh basis on each context has normalized vectors 1/2 times the constant and its three sign-coordinate functions χ_ce for e an opposite context. The three characters are pairwise orthogonal and each balanced for either parity of assignments. V is block diagonal on the constant and nonconstant spans (by the two block sums). The constants see matrix 3I+2A_{K3,3}, so P commutes with the ordinary K3,3 adjacency. The nonconstant directed-incidence basis sees −I−2S, where S switches (c,e) with (e,c); this follows by summing the sign function over each actual neighborhood, independently of the parity signs. Let w_ce,df be the nonconstant coefficients of V, with e∼c,f∼d. Each w is selfadjoint, supported on p_cd, and the intertwining gives
\[
w_{ce,df}=w_{ec,fd}.
\]
So this coefficient is also supported on p_ef.

For each local 3×3 block w, the *-homomorphism of sign functions given by a magic row partition has coefficient expansion Σ_i χ_i w_if for target sign f. The transpose-block column partition gives the analogous expansion. Squaring these images (each sign square is the local p_cd) gives both row and column square sum equal to p_cd, and anticommutation of distinct entries in the same column or row. Indeed the product χ_iχ_j of two distinct local signs is the third sign times the fixed source parity; each unordered pair gives a distinct nonconstant basis coefficient. This uses either parity. For distinct local rows i,j and columns f,h, commutativity of input signs gives on the χ_iχ_j coefficient
\[
w_{if}w_{jh}+w_{jf}w_{ih}
=w_{ih}w_{jf}+w_{jh}w_{if}.
\]
The transpose-block homomorphism gives
\[
w_{if}w_{jh}+w_{ih}w_{jf}
=w_{jf}w_{ih}+w_{jh}w_{if}.
\]
Parity signs cancel on both sides of each equality, so subtracting and adding show that distinct-row-and-column entries commute. Therefore every square of an entry commutes with every entry in that local block.

For fixed c,d and g∼c, the row square sum says
\(p_{cd}=\sum_{h\sim d}w_{cg,dh}^2\).
By the swap identity each summand is supported in p_gh. Multiplying by this latter projection on either side and using orthogonality in its row gives
\[
p_{cd}p_{gh}=w_{cg,dh}^2=p_{gh}p_{cd}.
\]
If h is not adjacent to d these products instead vanish by adjacency mismatch of the magic P. Every local coefficient w in the (c,d) block commutes with each p_gh for g∼c: when h∼d, both products can be computed using p_cd and the displayed local square which commutes with w; for h not adjacent both products vanish. When g lies on the same side as c, the swap identity rewrites w in its (e,f) block with e∼c, so g∼e and the previous argument applies. Thus all w commute with all p; the square-sum identities give the same for pairs of p. Finally the inverse Walsh transform writes each original V_{xy} as
\[
\tfrac14\left(p_{cd}+\sum_{e\sim c,\ f\sim d}\chi_{ce}(x)\chi_{df}(y)w_{ce,df}\right)
\]
for x in c,y in d. Therefore all p_cd are central in B. This restates the earlier own-graph proof for the uncolored magic-square graphs, where it was independently audited twice; all identities just shown remain valid for two different parity signs.

## 2. The 48-vertex exact exposed face

The universal magic automorphism of X' has the central component-swap projection p by Section 2 of the main proof, now with component sizes 24. For each context c choose any fixed source assignment α_c in its G_0 fiber. Define
\[
L'(M)=\sum_{c=1}^{6}\ \sum_{\beta\in c\text{ in }G_1}
M_{(G_0,c,\alpha_c),(G_1,c,\beta)} .
\]
Each of the six summands is a partial row sum of a doubly stochastic matrix and lies in [0,1]. Hence L'≤6, and the explicit fixed-context Pauli magic W of the main proof, in the full component-swapping matrix with W^T reverse, attains 6. The nonempty level set L'=6 is an exposed face.

For any state ρ producing M in that face, each of its six summands equals 1. Each row sum is supported on the central swap projection p, so ρ(p)=1. Restrict the state to the p corner, where the G_0→G_1 block V is a unital magic isomorphism. Restrict further to B=C*(V), with the same unit p. The six row sums are exactly p_cc in this subalgebra by §1, so ρ(p_cc)=1 for every c. These are central in B; their product e is a central projection with ρ(e)=1 (use \(0\le1-e\le\sum_c(1-p_{cc})\) for commuting projections). Restrict to eB, unit e, which leaves all state values unchanged. In that corner p_cc=1 and all off-context p_cd=0 by row orthogonality. Thus V is precisely a context-preserving magic isomorphism as in Section 3 of the main proof, obtained by an actual central spectral restriction, not by assuming a zero state value forces a generator to vanish universally.

The shared sign-sum argument and parity relations of the main proof now give anticommuting selfadjoint involutions b=T_12,c=T_21 in eB. Their state expectations are linear functions of M given by signed sums in fixed source rows. The same norm inequality gives disk containment. Conversely the actual Pauli W blocks realize every disk point by the same density matrices, with L'=6. Hence QP(A(X')) has an exposed face whose linear image is exactly the disk, and cannot be a polytope.

## 3. Quantum isomorphism fails to preserve polytopality at order 48

The previously audited full theorem for the original uncolored 24-vertex magic-square graphs establishes that every magic automorphism of G_0 has commuting entries (it is exactly the homogeneous case of §1, followed by decomposition into central base-permutation sectors and the all-positive parity argument). For completeness, in each permutation sector c↦σ(c), the local Walsh coefficients reduce to nine edge operators T_ce=T_ec with squares 1. Local products equal the parity ratio s_c s_σ(c)=+1 for G_0. The all-positive argument of Section 7 of the main proof shows these nine operators commute. Inverse Walsh then gives commuting original entries globally because the sectors are central. Hence \(QP(A(G_0))=P(A(G_0))\).

For Y'=G_0⊔G_0, its two-component central projection splits swap/no-swap; each allowed block is an actual magic automorphism of G_0 in the corresponding corner. State first moments on each block are ordinary convex combinations of permutations, so sampling the two block permutations independently within each sector, then mixing sectors by their state weights, realizes every QP matrix by classical graph automorphisms. Thus QP(A(Y'))=P(A(Y')) is a polytope. The actual block diagonal W isomorphism from G_0⊔G_0 to G_0⊔G_1 gives QI as before.

Complementing both graphs gives connected ordinary graphs of order 48, still QI and with unchanged QP sets. This is a smaller witness of the same two original negative answers. No numeric computation or compilation.

Two independent mathematical audits passed on December 9, 2026. Both explicitly checked the cross-parity Walsh coefficients and centrality, correct state restriction to the forward-block generated algebra, exact L'=6 exposed face, disk equality, homogeneous Y' classical moments, actual QI and complement. No gap; no claim of minimality of the witness order.

## Pseudo quantum compactness is invariant under quantum isomorphism without regularity

A second question in Baptista, Coutinho, Godsil and Schmidt, *Compact graphs and quantum automorphisms*, arXiv:2606.13928v1 (2026), https://arxiv.org/html/2606.13928v1, asks after Theorem 15 (lines 305–313) whether the regularity hypothesis on the two quantum-isomorphic graphs can be dropped. We prove yes for all ordinary finite graphs. Lemma 10 of that paper uses regularity to equate pseudo quantum compactness with QO(X)=P_J(X); this equality is not always true for irregular graphs, e.g. K_{2,3}. The corrected exact characterization uses the diagonals of the coarsest equitable partition. This gives a direct extension of the authors' Theorem 15, not an assumption that their regular argument already works. Expanded exact searches found no primary prior resolution; original question is explicit. This is an optional companion to the QP nonpolytope paper, not a separate count.

## 1. The spaces

For a finite simple graph X with real adjacency A, let P_J=alg(A,J) be the unital real *-algebra generated by A and the all-ones matrix J. Let QO be the quantum orbital algebra, a real coherent *-algebra containing A, I, J, closed under usual matrix and Schur multiplication (source §1.2). Write primes for commutants in the full real matrix algebra and DS(B) for the set of nonnegative doubly stochastic matrices in a matrix algebra B.

The original set S(A) is all doubly stochastic matrices commuting with A, equivalently DS(P_J'). The graph is pseudo quantum compact by definition iff
\[
DS(QO')=S(A).
\]

Let \(\mathcal P\) be the stable partition of color refinement (the coarsest equitable partition), obtained from the trivial partition by successively splitting vertices according to their counts of neighbors in every current cell. For each cell C denote by \(E_C\) its diagonal indicator matrix (1 on vertices of C, zero otherwise), and put
\[
\mathcal B_X=\operatorname{alg}(A,J,(E_C)_{C\in\mathcal P}).
\]
These are real unital finite-dimensional *-algebras, since the given generators are real symmetric and transposition reverses products.

## 2. Any doubly stochastic matrix commuting with A respects color refinement

First, for any real vector v with Mv=v and M doubly stochastic, every positive entry M_{ij} implies v_i=v_j. Indeed
\[
\sum_{i,j}M_{ij}(v_i-v_j)^2
=\sum_i v_i^2+\sum_j v_j^2-2\sum_i v_i(Mv)_i=0.
\]
The sum is nonnegative termwise. Thus support of M respects every level partition of such v.

Now M in S(A) fixes the constant vector 1. Suppose its support respects a current color-refinement partition, so M fixes each cell-indicator vector \(\mathbf1_C\). Because M commutes with A it fixes each \(A\mathbf1_C\). The preceding lemma forces M support to respect the value of every such count vector and hence the next refinement partition (which is obtained by intersecting these level sets with the current cells). By induction M is supported only between vertices within the same stable cell; equivalently it commutes with every E_C. Therefore
\[
S(A)=DS(\mathcal B_X').
\]
The reverse inclusion is immediate since A belongs to B_X.

The stable partition is equitable, so the span of the cell indicators is invariant under A. As A is symmetric, its orthogonal complement is invariant as well. The orthogonal projector onto that span is the block average matrix
\[
H=\sum_{C\in\mathcal P}\frac1{|C|}E_C J E_C .
\]
It is doubly stochastic and commutes with A, J and every E_C. Its entries are strictly positive on every allowed same-cell pair, zero outside.

## 3. The exact irregular characterization

Each stable cell diagonal E_C lies in the coherent algebra generated by A. To see this constructively, start with E=I for the trivial cell. Given the current cell diagonals, the diagonal matrix of counts of neighbors in C is
\[
D_C=I\circ(AE_CJ).
\]
This is in the coherent algebra by multiplication and Schur closure. The spectral projections of each real diagonal D_C are polynomials in D_C by finite Lagrange interpolation. Intersections with the old cells and other count values are products of diagonal projections. Thus every refined cell diagonal again lies in the coherent algebra. Induct to the stable partition. In particular \(\mathcal B_X\subseteq QO\), since QO is coherent and contains A.

We claim
\[
X\text{ pseudo quantum compact}\quad\Longleftrightarrow\quad QO(X)=\mathcal B_X.             \tag{1}
\]
If equality holds, the conclusion follows from Section 2. For the converse suppose DS(QO')=S(A)=DS(B_X'). Given any real N∈B_X', the equation NJ=JN says that all row and column sums of N equal a single scalar λ. Put \(N_0=N-\lambda I\), which has row and column sums zero, remains in B_X', and is supported within stable cells (commutes with each E_C). For a sufficiently small positive real ε, \(H+\varepsilon N_0\) is nonnegative because H is strictly positive on the common support, and it is doubly stochastic. It lies in B_X' and hence in S(A). By the assumed equality both H and H+εN_0 belong to QO'. Subtract and divide, then add λI, to conclude N∈QO'. Thus B_X'⊂QO'; the other inclusion follows from B_X⊂QO. Equality of commutants implies equality of the original real *-algebras by the finite-dimensional double centralizer theorem (the same theorem used by the original paper). This proves (1).

In the regular case the stable partition has just one cell, so B_X=P_J(X) and (1) recovers the regular form of Lemma 10. In the irregular case the stable cell diagonals are the extra generators needed to replace the full-support J/n perturbation by a support-correct H perturbation.

## 4. Quantum isomorphism preserves the augmented algebra

For quantum-isomorphic ordinary graphs X,Y with adjacency A,B, use the actual prior theorem of Lupini, Mančinska and Roberson, *Nonlocal games and quantum permutation groups*, JFA279 (2020), 108592, arXiv:1712.01820, https://arxiv.org/pdf/1712.01820, Theorem 4.6 (and the coherent-isomorphism definition immediately before it, printed p23). It supplies an isomorphism \(\Phi:QO(X)\to QO(Y)\) sending A→B and preserving linear combinations, multiplication, adjoints, Schur product, I and J. The theorem holds for quantum commuting isomorphisms, equivalent to existence of the nontrivial C*-algebra magic isomorphism of the original paper by Theorem 4.4 of the same source. The isomorphism maps the 0/1 quantum orbital basis bijectively, so it restricts to the real coherent algebras used here.

Under Φ all the color-refinement operations of Section 3 are preserved. Initially I maps to I. If corresponding current-cell diagonals map to one another, then the count diagonal \(I\circ(AE_CJ)\) maps to \(I\circ(B\Phi(E_C)J)\). Each spectral projection polynomial maps to the same polynomial in the image count diagonal. Their scalar value sets coincide, because for a finite-dimensional algebra isomorphism an element has the same minimal polynomial, and a nonzero diagonal count-value projection maps to a nonzero projection. Thus the nonzero common-refinement diagonal projections (products of old and count-value projections) map bijectively to the corresponding nonzero products on Y. Inductively the entire sequence of refinement partitions corresponds. Stabilization occurs at the same step because the number of cells and whether a split occurs are preserved. The stable diagonals of X therefore map bijectively to those of Y.

It follows directly from the generating description that \(\Phi(\mathcal B_X)=\mathcal B_Y\). Applying (1),
\[
X\text{ pseudo quantum compact}
\iff QO(X)=\mathcal B_X
\iff QO(Y)=\mathcal B_Y
\iff Y\text{ pseudo quantum compact}.
\]
No regularity or vertex-transitivity assumption was used. The empty-graph case n=0, if allowed, is immediate since both quantum-isomorphic graphs have order zero and all sets correspond; for n≥1 the proof above applies.

This is the full affirmative extension of the first question after Theorem 15. It does not assert invariance of (non-pseudo) quantum compactness itself, which is a different adjacent question, and does not use or settle the classification of which QP sets are polytopal. Proof is mathematical, no compilation.

The full argument was independently audited twice, including primary scope, mathematical correctness, and transport of stable equitable cells under quantum isomorphism.

## Quantum compactness itself is not preserved by quantum isomorphism
## Baptista–Coutinho–Godsil–Schmidt 2026, the second question after Theorem 15

This companion settles a further exact yes/no question of *Compact graphs and quantum automorphisms*, arXiv:2606.13928v1 (2026), https://arxiv.org/html/2606.13928v1, §3.4 immediately after Theorem 15 (line 313), asking whether quantum compactness itself is invariant under quantum isomorphism. We give a negative answer even for connected ordinary uncolored graphs of order 54. The separate question about dropping regularity for PSEUDO quantum compactness is distinct (affirmative in the companion proof above). The source's Theorem 16 (lines317–319) proves that quantum compactness \(QP(A)=S(A)\) implies classical compactness \(P(A)=S(A)\); the converse follows from \(P(A)\subseteq QP(A)\subseteq S(A)\). We may therefore prove the actual graph compactness distinction by classical fractional automorphism polytopes.

We use the same Mermin–Peres parity-core construction as the preceding companion on nonpolytopal QP, but mark contexts with only three vertices (27 vertices per component, rather than 108). The essential new proof is that each individual marked parity graph is compact, via the integrality of a small cycle-code parity polytope, and that compactness behaves differently on their disjoint unions. Half-integrality and fractional cycle structure of LP decoding for cycle codes are established background (N. Axvig, *LP Pseudocodewords of Cycle Codes are Half-Integral*, arXiv:1212.2953, 2012; Feldman's fundamental polytope), which we credit. We give the full elementary K3,3 integrality argument here, not rely on a classification or numerical LP. Mermin–Peres magic-square quantum isomorphisms are prior (Atserias et al., JCTB 2019; Roberson–Schmidt, JLMS 2022). Expanded direct exact question/author, compact graphs quantum-isomorphic nonisomorphic, marked magic-square compactness and registry searches (Conjectures.io, Palomar, TrureTuring, LTS, Hexagon) located no prior exact noninvariance counterexample. Provisional novelty. No claim of efficient QI decision algorithm for compact graphs, which remains separate source §5 question.

### 1. Actual 27-vertex connected marked graphs

Let G_0,G_1 be the ordinary 24-vertex inconsistent-assignment cores of the magic square described in APPT's main proof. Explicitly six contexts c=1,…,6 are the three row and three column contexts of a 3×3 variable array. In G_k the vertices of context c are the four sign triples α on its three incident variables with prescribed product s_c^(k), with all s_c^(0)=+1 and s_c^(1)=+1 except s_6^(1)=−1. Two distinct vertices are adjacent if in the same context, or if their contexts share a variable and their signs on it differ. Two distinct same-side contexts are disjoint, opposite sides meet in one variable. Every core vertex has degree 3+3·2=9. Both cores connected, as contexts are cliques and all opposite-context pairs joined by some edges.

Create H_k from G_k as follows. Assign six distinct binary codes, one per context in the displayed order,
\[
010,\quad011,\quad100,\quad101,\quad110,\quad111.
\]
Add three marker vertices b_0,b_1,b_2. Join b_j to all four vertices of context c iff its code has bit j equal to 1 (least significant bit 0). Join the single pair b_0,b_1; no other marker edges. These are ordinary uncolored simple graphs, connected since every marker has core neighbors. Core degrees are 9 plus code Hamming weight, hence 10,11,12 only. Markers have respective degrees 4·3+1=13, 4·4+1=17, 4·4=16, all distinct from each other and the core degrees. Thus each marker is individually determined by degree, and each context is then distinguished by its three marker adjacency bits. Each graph has 27 vertices.

These two marked graphs are not ordinarily isomorphic. Any graph isomorphism would fix the corresponding markers by degree and map each context to its corresponding context by the bits. The six all-positive assignments, one per context of G_0, are vertices and any two opposite contexts' all-positive assignments are nonadjacent. Their image assignments in G_1 must therefore agree on every shared variable (inconsistent signs would be adjacent). They would define a common scalar choice of all nine signs with the six contradictory prescribed products: multiplying all six products gives −1, but each variable occurs twice, giving +1. Impossible.

Nevertheless H_0,H_1 are quantum isomorphic. Use the exactly specified two-qubit Pauli matrices of the magic square APPT proof:
\[
(T_{ij})=\begin{pmatrix}
X\otimes I&I\otimes X&X\otimes X\\
I\otimes Z&Z\otimes I&Z\otimes Z\\
X\otimes Z&Z\otimes X&Y\otimes Y
\end{pmatrix}.
\]
The three observables in each context commute and products are +I except last column −I. For source α at c in G_0 and target β at c in G_1, define
\[
W^c_{\alpha\beta}=\prod_{j\in c}(I+\alpha_j\beta_jT_j)/2.
\]
The joint spectral projections vanish for wrong parity, sum to I along every row and column by the parity conditions, and are orthogonal there. Their sign marginals encode the same T_j in its two contexts: \(\sum_\beta\beta_j W^c_{\alpha\beta}=\alpha_j T_j\), \(\sum_\alpha\alpha_j W^c_{\alpha\beta}=\beta_j T_j\). Hence the core block diagonal W built from W^c intertwines the core adjacencies. Indeed within a context J_4-I_4 commutes with a magic block; opposite contexts' mismatch indicators are \((1-\alpha_j\beta_j)/2\), so the two intertwining sums are equal by the sign marginal identities. Same-side distinct contexts have zero edges. Extend W by the marker identity matrix (entries I or 0). Every marker adjacency is constant on each core context and the marker subgraphs identical, so the extended actual 27×27 magic matrix, denoted \(\widetilde W\), intertwines H_0,H_1. This is a genuine finite-dimensional quantum isomorphism, not merely a fractional isomorphism.

### 2. Scalar fractional automorphisms fix all contexts

Take either H=H_0 or H_1 with adjacency A. Let M be any real nonnegative doubly stochastic matrix with MA=AM, i.e. M∈S(A). We recall an elementary support fact: if Mv=v for any real vector v, then
\[
\sum_{x,y} M_{xy}(v_x-v_y)^2
=2\sum_xv_x^2-2\sum_x v_x(Mv)_x=0.
\]
It follows from nonnegativity that M_{xy}=0 whenever v_x≠v_y. Since M1=1 and commutes A, it fixes d=A1, the degree vector. Each distinct marker degree forces its marker row and column to be the corresponding unit coordinate, with no other nonzero entries. Thus M fixes the three marker indicator vectors and, by commuting A, their adjacency column vectors. The support fact then forces nonzero entries between core vertices only when all three marker bits agree. Those bits distinguish the contexts. Consequently M restricts to the identity on markers and a block diagonal matrix C=⊕_c C^c on the core, where each C^c is 4×4 doubly stochastic. Its core block commutes with the actual core adjacency (the cross-type terms vanish in the core-core equation).

### 3. Exact Walsh reduction of the fractional polytope

Identify the contexts with the vertices of the complete bipartite graph K3,3, its nine edges being the variables; write e∼c for an opposite context. On the four assignments of any context c, use normalized Walsh basis consisting of constant vector 1/2 and the three sign coordinates \(\chi_{ce}(\alpha)/2\) (e∼c). For either sign parity, signs are balanced and pairwise orthogonal, giving an orthonormal basis. The scalar DS block C^c fixes the constant and its transpose fixes the constant, so it preserves the mean-zero space too; it is 1⊕T^c in this basis, with a real 3×3 matrix T^c.

In the same basis core adjacency on constants is \(3I+2A_{K3,3}\). On nonconstant space, indexed by directed incidences (c,e), it is exactly \(-I-2S\), where S swaps (c,e) with (e,c). To see this, within each clique J−I gives eigenvalue −1 on mean-zero basis. Across adjacent contexts the mismatch matrix has entries \((1-\chi_{ce}(\alpha)\chi_{ec}(\beta))/2\), so it sends the corresponding normalized sign vector to −2 times the shared sign vector and sends the other two to zero by Walsh orthogonality. This remains true at the negative parity context.

Since the block matrix T=⊕_cT^c commutes with this nonconstant adjacency, it commutes with S. Therefore
\(T_{(c,e),(d,f)}=T_{(e,c),(f,d)}\).
In particular if c=d but e≠f, the RHS is in a zero off-context block, so T^c is diagonal. Its diagonal values at (c,e) and (e,c) agree; denote their common value by t_{ce}=t_{ec}. The inverse Walsh transform of the actual C^c is
\[
 C^c_{\alpha\beta}=\frac14\left(1+\sum_{e\sim c}t_{ce}\alpha_e\beta_e\right).             \tag{1}
\]
There is no quantum or operator assumption here; this is the exact scalar fractional automorphism parameterization after marker support.

For two assignments α,β of the SAME parity at c, σ_e=α_eβ_e has product +1, and every even sign pattern σ occurs. Thus nonnegative entries in (1) are equivalent to saying the three local t's form a convex combination of the four even sign patterns: the weights \((1+\sum t_e\sigma_e)/4\) are their normalized distribution and reconstruct the t coordinates by Walsh orthogonality. Equivalently set \(x_{ce}=(1-t_{ce})/2\). At every context vertex c of K3,3, the incident three x variables belong to the tetrahedron \(\operatorname{conv}\{000,011,101,110\}\). This is the local even-parity (cycle-code) polytope, with one variable per actual edge shared by its two endpoints. Conversely any such x gives the blocks (1) which are DS by their Walsh constants and nonnegative by the tetrahedra, commute with the core adjacency, and extend by marker identity since each marker bit is constant on each context. Therefore this polytope is affinely identical to S(A(H_k)).

### 4. Integrality of this exact K3,3 cycle-code polytope

We supply a short full vertex argument, also illustrating the prior half-integral cycle-code mechanism.

Write F for the set of edges with nonintegral coordinates \(0<x_e<1\) at a hypothetical extreme point. At each vertex of K3,3, either zero, two or three incident edges lie in F: if exactly one were fractional while two fixed integral, the even-parity tetrahedron forces the third integral, contradiction. Thus the graph induced by these fractional edges has minimum degree ≥2 among its incident vertices.

Fix all integral coordinates and consider active linear constraints on the remaining |F| fractional variables. Bounds 0≤x≤1 are strict there. The tetrahedron for three local variables is given by their bounds and
\[
        x+y+z\le2,\quad x\le y+z,\quad y\le x+z,\quad z\le x+y .
\]
At a vertex with two fractional coordinates and the third fixed a∈{0,1}, its local permitted segment is x=y (if a=0) or x+y=1 (if a=1); its fractional point is interior to that segment, so at most ONE independent active affine constraint in these two variable coordinates. At a vertex with three fractional coordinates, at most ONE tetrahedron facet can be active: two different facets intersect at an edge or vertex, and every tetrahedron edge joins two of the four listed even patterns and fixes at least one coordinate at 0 or 1. Thus every incident vertex of F contributes at most one independent active constraint.

If any such graph vertex had degree 3, then |F|>|V(F)| by the degree sum and minimum degree 2. There would be a nonzero vector in the nullspace of all active constraints on the fractional variables; adding and subtracting a sufficiently small multiple preserves the finitely many strict inactive inequalities as well as all equalities and fixed integral coordinates. This would express the original point as a nontrivial midpoint, contradicting extremality. Hence every vertex of F has degree exactly 2. A finite simple graph with degree 2 everywhere is a disjoint union of vertex-disjoint simple cycles.

Along one such cycle, the only fractional constraints are successive equations of the form x=y or x+y=1, depending whether the integral third edge at that vertex is 0 or 1. If there are an even number of complements x+y=1, one free parameter remains around the cycle; perturbing it slightly (all entries strictly between 0 and1) again contradicts extremality. Thus each cycle at an extreme point must have an odd number of complements, forcing all its fractional entries 1/2.

But the number of complements over ALL cycles is even. Sum mod 2 the values of all integral edge incidences at all vertices: each integral edge occurs twice, so sum 0 mod 2. At vertices not incident to F, their three integral values have even parity by the tetrahedron. At vertices incident to F only the third integral edge contributes, which is exactly the complement indicator. Hence the total number of such complements is even. Since each fractional cycle contributes an odd number, there must be an even number of fractional cycles. A nonempty collection would require at least two vertex-disjoint cycles. K3,3 has six vertices and girth four, so no two disjoint cycles exist. Contradiction.

Thus every extreme point has F empty, i.e. all nine coordinates 0 or1. The compact polytope is the convex hull of its extreme points, so it is exactly the convex hull of global even-parity sign solutions (edge variables σ=1−2x). For each such global sign choice, the actual ordinary permutation on H_k is α↦ασ coordinatewise in every context, fixing the markers. It preserves parity, shared-sign mismatch adjacency, and marker bits. And formula (1) for its integral t=σ is exactly that permutation matrix, by the local four-pattern character orthogonality. Therefore every element of S(A(H_k)) is a convex combination of actual graph automorphisms. Both H_0 and H_1 are classically compact, hence also quantum compact. In particular they themselves provide nonisomorphic but quantum-isomorphic compact graphs; this is not a decision-algorithm result.

### 5. A 54-vertex compactness distinction

Set \(X=H_0\sqcup H_1\), \(Y=H_0\sqcup H_0\), each on 54 vertices. The two graphs are quantum isomorphic via the actual block diagonal magic matrix \(\operatorname{diag}(I_{27},\widetilde W)\) from Y to X (scalar identity entries interpreted in M_4(C)). 
* X is NOT classically compact. Using the block off-diagonal magic matrix with \(\widetilde W\) and \(\widetilde W^{\mathsf T}\) from the quantum isomorphism gives an actual quantum automorphism of X. Applying any state yields a real nonnegative doubly stochastic matrix commuting A(X), with all mass swapping the two components. Yet each ordinary automorphism preserves both connected components since H_0,H_1 are nonisomorphic. Thus this matrix is not in P(A(X)); S≠P. By the source Theorem16 quantum compactness would imply classical compactness, so X is not quantum compact either. (This argument does not assert that the particular state evaluation lies outside QP; it lies inside QP by construction. We use the theorem to conclude QP≠S.)
* Y IS classically compact. For any M∈S(A(Y)), the degree-support lemma of §2 implies it commutes the diagonal degree matrix and hence the ordinary graph Laplacian L=D−A. In 2×2 component blocks M_{rs} of size27, each block satisfies \(L_{H_0}M_{rs}=M_{rs}L_{H_0}\). The connected graph H_0 has Laplacian kernel exactly constant vectors (the real quadratic form is the sum of edge squared differences). Therefore each block's row-sum vector \(M_{rs}1\) is a scalar multiple \(t_{rs}1\), and its column-sum vector similarly is a scalar multiple of 1 by transpose; the two scalars equal by total sum since the blocks are square. The 2×2 numerical matrix t=(t_{rs}) is nonnegative and doubly stochastic by the full M sums. If t_{rs}>0 the normalized block M_{rs}/t_{rs} belongs to S(A(H_0)), so is a convex combination of actual automorphisms of that compact graph. If t_{rs}=0 the nonnegative block is zero. Choose a random classical component permutation according to a Birkhoff decomposition of the 2×2 t, and conditionally independently choose each selected block's ordinary automorphism according to a decomposition of the normalized block. This is an actual random ordinary automorphism of Y whose expectation matrix is exactly M. Thus S(A(Y))=P(A(Y)); Y compact and hence quantum compact.

To obtain CONNECTED witnesses, complement both graphs. Their complements are connected because each original has exactly two nonempty components. Any (scalar or magic) doubly stochastic matrix commutes with J, so commuting A is equivalent to commuting J−I−A; ordinary automorphism sets also unchanged. Quantum isomorphism likewise preserves complement, by the same intertwining calculation for J−I−A. Thus the connected pair \(\overline X,\overline Y\) of order 54 is quantum isomorphic, yet one is quantum compact and the other is not. This is the full negative answer to the actual quantum compactness invariance question, and also classical compactness noninvariance. The witness is ordinary, uncolored, finite, unweighted and uses a true finite-dimensional magic isomorphism.

No assertion about the minimum order of counterexamples, native Lean verification is pending. This is a companion to the nonpolytopality and pseudo-compactness proofs in the same paper. Independently audited twice.

### Compact combined 54-vertex witness

The actual compactness companion above uses only three fixed marker vertices per parity core, rather than private leaves. Its two 27-vertex graphs H_0,H_1 are individually classically compact, nonisomorphic but quantum isomorphic; X=H_0⊔H_1 is noncompact whereas Y=H_0⊔H_0 is compact. The very same proof of QP nonpolytopality also works for X. In the central component swap corner, degrees force each of the three uniquely graded markers to map to its counterpart with magic coefficient 1 and all marker-to-core coefficients vanish. Their adjacency columns (the three marker bits) are then preserved by the core magic block: for row x and marker column b_j, intertwining gives the source bit as the sum of target bits times that row's projections; multiplying by an individual row projection forces equal bits. Thus the six exact core contexts are preserved, just as the private-leaf degree markings did in Section 3. The entire shared sign-sum anticommutation and disk upper proof applies unchanged. The actual Pauli W of Section 5 extends by marker identity, so its states again realize all disk points on the p=1 face. Since Y is compact, P(A(Y))=S(A(Y)) and the general inclusions give QP(A(Y))=P(A(Y)), already a polytope without any leaf argument. Complement both to obtain connected ordinary graphs of order 54 that simultaneously distinguish actual compactness and QP polytopality. This combines the strongest endpoints with one explicit pair; the 48-vertex appendix remains a smaller witness of QP nonpolytopality alone and no minimum order is claimed. The actual compactness proof was independently audited twice on 9 December 2026.
