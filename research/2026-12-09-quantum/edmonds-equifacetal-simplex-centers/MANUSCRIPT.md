# Separating simplex centers and a counterexample to the perimeter-center conjecture

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Research preprint draft · 9 December 2026.** Two independent internal AI mathematical/certificate reviews passed; external peer review and native Lean verification remain pending.


## Abstract

Allan Edmonds proposed three versions of a conjecture characterizing equifacetal Euclidean simplices by coincidence of centers. The pointwise existence version follows from Kuchment's 1972 theorem on invariant points of convex bodies. We give an explicit finite family of continuous centers which answers Edmonds's second version in every dimension. His specific proposal that vertex-uniformity together with coincidence of the incenter and centroid forces equifacetality is false: a concrete 11-simplex with only two edge lengths gives a counterexample. The construction identifies a general spectral criterion: throughout the family of two-length simplices obtained from a fixed regular graph, coincidence of incenter and centroid for every sufficiently small deformation is equivalent to walk-regularity. Finally, the separate question of a single continuous center detecting equifacetality by coincidence with the centroid has a negative answer already for 4-simplices. More generally, for an odd prime $m$ of vertices, any such finite detecting family requires at least $(m+1)/2$ centers. We distinguish the genuine-simplex domain from a later proposed enlargement to affinely dependent point sets.

## 1. Exact scope and prior work

For $1\le d\le n$, a simplex means the convex hull of $m=d+1$ affinely independent points of $\mathbb R^n$. A center function here is defined on all such ordered tuples, is continuous, takes values in the affine span, is invariant under permuting the vertices, and commutes with Euclidean isometries. It may be defined on a larger domain. These are precisely the requirements in Edmonds [2, Definition 1]; similarity equivariance was explicitly not required, although our constructions can also have it. A simplex is equifacetal when all opposite facets are congruent, and vertex-uniform when all vertices have the same multiset of incident edge lengths.

Edmonds [1, 2] proved that equifacetality is equivalent to transitivity of the symmetry group on the vertices. It implies that all center values coincide with the centroid. He left three questions: whether uniqueness of the center is sufficient (Version 1); whether a finite universal list of continuous centers has simultaneous coincidence exactly at the equifacetal simplices (Version 2); and whether vertex-uniformity and coincidence of centroid and incenter suffice (Version 3). The last had been proved in dimensions at most six [2, Sections 6–7], and the author explicitly left the higher-dimensional assertion unresolved.

**Prior theorem and priority.** Version 1 is in fact a direct consequence of Kuchment [3], Theorem 3(2), first published in 1972, whose English translation appeared in 2016. For every compact subgroup $G\le GL(d)$, the translation-plus-$G$ group acts on the Hausdorff metric space of full-dimensional compact convex bodies. Kuchment proves that every point of a body’s ambient space fixed by its stabilizer is the value at that body of a continuous equivariant invariant-point map on that space. Apply this to $G=O(d)$ and compose with the convex hull of an affinely independent tuple. A center on simplices in a larger ambient dimension is obtained by identifying their affine spans isometrically with $\mathbb R^d$ and transferring the value back; the result is independent of the isometry chosen and continuous, as can be seen by choosing local continuous orthonormal frames of the difference-vector span. Thus the pointwise existence assertion and full fixed-point characterization predate Edmonds's formulation. We claim no novelty for them. The construction in Section 2 provides explicit centers and a finite universal detecting family, which do not follow merely from having a separate center for each prescribed fixed point. Existence of some such finite family is also a short application of classical finite-group invariant theory [12]: the stabilizer of a distinguished vertex acts on the space of labeled squared-distance arrays, its invariant ring has finitely many generators, and these separate its finite orbits. Evaluating them on rooted arrays and using them as centered barycentric weights gives a finite family. Our contribution here is the explicit elementary moment list and its geometric application, not a new invariant-theoretic existence theorem.

Prieto-Martínez [4, Section 5] gave a noncontinuous equivariant-map analogue and explicitly left the original continuous question open, as well as the stronger single-center question. The recent discussion [5, Section 4] also distinguishes continuity from the set-theoretic orbit-extension argument. We resolve the single-center question in Section 4; the literal enlarged degenerate domain in [4] needs the qualification in Section 5 below.

The classical fact that equal facet areas are equivalent to coincidence of incenter and centroid is used in [2] and discussed in [6]. Equiareal and equiradial nonequifacetal simplices were already constructed in [7]; their examples do not establish vertex-uniformity, which is the additional requirement in Version 3. The walk-regular graphs used in our disproof are established graph-theoretic objects: Godsil and McKay [8] gave a nontransitive walk-regular graph on twelve vertices, and their switching method [9] supplies the elementary matrix construction below. Further work [10] computationally establishes twelve as the minimum order of a nontransitive walk-regular graph. Our claim concerns the geometric use of such graphs, not their discovery, and does not claim eleven as the minimum possible dimension for a Version 3 counterexample.

## 2. A finite universal family of polynomially specified centers

Fix $m=d+1$. Write $D_{ij}=\|v_i-v_j\|^2$ and let $L=\binom m2$. For each distinguished vertex $i$, consider the multiset of vectors in $\mathbb R^L$
\[
\mathcal D_i=\left\{(D_{\pi(a),\pi(b)})_{a<b}:\ \pi\in S_m,\ \pi(1)=i\right\},
\]
with multiplicities inherited from the $(m-1)!$ labelings. Put $N=(m-1)!$. For every multi-index $\alpha\in\mathbb N^L$ of degree at most $2N$, set
\[
s_{i,\alpha}=\sum_{z\in\mathcal D_i}\prod_{\ell=1}^L z_\ell^{\alpha_\ell}.
\]
These form a fixed finite signature vector $s_i$ consisting of nonnegative polynomial functions of the squared distances. They are invariant under isometries, and a relabeling of the simplex permutes the signatures along with the vertices.

We claim that $s_i=s_j$ precisely when the vertices $i,j$ belong to the same orbit of the symmetry group. The forward implication uses only finite polynomial interpolation. If the support of $\mathcal D_i$ contains a vector absent from $\mathcal D_j$, the polynomial
\[
f(z)=\prod_{w\in\mathcal D_j}\|z-w\|^2
\]
has degree at most $2N$, is zero on $\mathcal D_j$, nonnegative everywhere, and strictly positive on the missing vector. Its sums over the two multisets differ, contradicting equality of all the listed moments. Thus the two supports agree (interchange $i,j$). In particular some rooted labelings have exactly the same distance arrays, inducing a distance-preserving bijection of the actual vertices carrying $i$ to $j$. It extends to an isometry of the affine span: choose one vertex as origin and use the polarization identity to see that the difference-vector Gram matrices coincide. An orthogonal map on the normal complement extends it to an ambient isometry. Conversely any symmetry carrying $i$ to $j$ pairs their labelings and hence their signatures.

Let $c=m^{-1}\sum_i v_i$. For each listed $\alpha$ define
\[
C_\alpha=\frac{\sum_i(1+s_{i,\alpha})v_i}{\sum_i(1+s_{i,\alpha})}.
\tag{1}
\]
The denominator is at least $m$; these centers are globally continuous, lie in the simplex, and obey the stipulated invariances. Whenever every $C_\alpha=c$, uniqueness of barycentric coordinates forces $s_{i,\alpha}$ to be independent of $i$, for every $\alpha$. All vertices are then in one symmetry orbit, so the simplex is equifacetal. Conversely transitivity makes every signature and every normalized weight constant. The centroid and the finitely many $C_\alpha$ therefore prove Version 2 in all dimensions.

For completeness the same signatures give a direct pointwise construction of the known fixed-point characterization. For a given simplex let $z=\sum_i\lambda_i v_i$, $\sum_i\lambda_i=1$, be fixed by its symmetry group. The coefficients $\lambda_i$ are constant on vertex orbits. Thus on the finitely many distinct signature values $s^a$ there is a well-defined value $\lambda^a-1/m$. Interpolate those values by the polynomial
\[
h(y)=\sum_a(\lambda^a-1/m)\prod_{b\ne a}
\frac{\|y-s^b\|^2}{\|s^a-s^b\|^2}.
\]
The products over empty index sets are one, and all fixed denominators are positive. On any tuple of $m$ points define
\[
F(v_1,\ldots,v_m)=\sum_i\left[\frac1m+h(s_i)-\frac1m\sum_jh(s_j)\right]v_i.
\tag{2}
\]
The weights sum to one, so $F$ is a continuous center on the desired domain; at the prescribed simplex it equals $z$. Every center is symmetry-fixed by equivariance. This recovers Kuchment's applicable conclusion directly and explicitly. The space of center values is an affine space of dimension one less than the number of vertex orbits. Normalizing all $D_{ij}$ by their positive total on genuine simplices makes (1) and (2) similarity-equivariant as well.

## 3. A spectral disproof of Version 3

### 3.1. The two-length realization of a regular graph

Let $A$ be the adjacency matrix of a simple $q$-regular graph on $m\ge2$ vertices. Write $J$ for the all-ones matrix, $P=I-J/m$, and $W=\mathbf1^\perp$. For $0<\delta<1/q$ if $q>0$, define the hollow squared-distance array and its centered Gram matrix by
\[
D=J-I+\delta A,\qquad G=-\tfrac12 PDP=\tfrac12 P(I-\delta A)P.
\tag{3}
\]
Because $A$ is symmetric and $A\mathbf1=q\mathbf1$, it commutes with $P$. Also $\|A\|_{\mathrm{op}}\le q$ by the elementary row Cauchy–Schwarz bound or spectral estimate. Hence $G$ is positive definite on $W$, zero on $\mathbf1$. The columns $v_i=G^{1/2}e_i$ in $W$ are affinely independent: their only linear relation is the all-ones relation, which has nonzero coefficient sum. Their centroid is zero. Since the diagonal of $D$ vanishes, the calculation
\[
\|v_i-v_j\|^2=(e_i-e_j)^T G(e_i-e_j)=D_{ij}
\]
gives exactly the proposed squared distances. This is an actual Euclidean $(m-1)$-simplex. Its edges have lengths $1$ and $\sqrt{1+\delta}$ according to the graph, so every vertex is uniform. Its symmetries are precisely the graph automorphisms.

Let $H$ be the inverse of $G$ on $W$, extended as zero on the constants. With $R=(I-\delta A)^{-1}$,
\[
H=2PRP=2\left[R-\frac{1}{m(1-q\delta)}J\right].
\tag{4}
\]
We now derive the exact geometric inradius condition rather than infer it from a numerical test. The barycentric affine function on $W$ for vertex $i$ is
\[
\lambda_i(x)=\frac1m+u_i\cdot x,\qquad u_i=G^{1/2}H e_i.
\]
Indeed $\sum_i u_i=0$ and $u_i\cdot v_j=(HG)_{ij}=\delta_{ij}-1/m$. The hyperplane of the opposite facet is $\lambda_i=0$ and $\|u_i\|^2=H_{ii}>0$. Thus the distance from centroid to facet $i$ is $1/(m\sqrt{H_{ii}})$. The centroid is the incenter exactly when these distances agree, as is also the standard equal-altitudes characterization [6]. For direct sufficiency, when their common gradient norm is $L$, any inscribed ball centered at $x$ has radius at most $\min_i\lambda_i(x)/L\le1/(mL)$. At zero equality holds, and equality forces all the $\lambda_i$ to be $1/m$, so the incenter is unique. Conversely, if the gradient norms $L_i$ are unequal, take the point with barycentric coordinates $L_i/\sum_j L_j$. Its distance to every facet is $1/\sum_j L_j>1/(m\max_iL_i)$, so the centroid was not the incenter.

By (4) the centroid and incenter coincide exactly when the diagonal of $R$ is constant. A walk-regular graph has constant diagonal of every $A^j$ (the diagonal counts closed walks at each vertex). The geometric series for $R$ proves constant diagonal for all $\delta$ in the indicated interval. Conversely, if the diagonal of $R$ is constant for every sufficiently small positive $\delta$, uniqueness of power series implies constant diagonals of every $A^j$. This yields the promised exact spectral characterization throughout these deformation families. Any nontransitive walk-regular graph produces an entire family of counterexamples.

### 3.2. A concrete eleven-dimensional witness

The following is an explicit four-regular graph on the vertices $0,\ldots,11$, represented by its adjacency lists:
| Vertex | Neighbors |
|---|---|
|0|6,7,8,11|
|1|2,6,9,10|
|2|1,5,8,10|
|3|4,7,9,10|
|4|3,5,8,9|
|5|2,4,8,11|
|6|0,1,10,11|
|7|0,3,9,11|
|8|0,2,4,5|
|9|1,3,4,7|
|10|1,2,3,6|
|11|0,5,6,7|

Denote its adjacency matrix by $B$. Every row has four neighbors. Every induced neighborhood has precisely two edges, as is verified directly from the table. The induced neighborhood at vertex 0 has the edges $6$--$11$, $7$--$11$ (a three-vertex path and an isolated vertex); at vertex 2 it has $1$--$10$, $5$--$8$ (two disjoint edges). Thus the graph is not vertex-transitive, and deleting vertices 0 and 2 produces nonisomorphic graphs. Indeed in each deleted graph the four degree-three vertices are exactly the former neighbors of the deleted vertex, so their induced graphs distinguish the deletions.

There is a short exact spectral check. Start with the line graph of the binary cube with vertices $0,\ldots,7$ and edges differing in one binary digit. Label its twelve edges in this order:
\[
(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),
(4,5),(4,6),(5,7),(6,7).
\]
The four edges with labels $0,5,9,10$ form a perfect matching of the cube. Their vertices in the line graph are independent, and each remaining vertex has two neighbors among the four. Replace those two neighbors by the other two. The resulting graph is exactly the displayed table. This elementary Godsil–McKay switch [9] is orthogonal similarity of adjacency matrices: the block on the four chosen vertices is the orthogonal matrix $Q=J_4/2-I_4$, the identity acts on the other eight, and multiplication by $Q$ on a column with two ones complements it. The zero block on the chosen vertices and all other within-block entries are unchanged under conjugation.

For the unsigned vertex-edge incidence matrix $M$ of the cube, the original line graph adjacency matrix is $M^T M-2I$. The matrix $MM^T$ equals $3I+A_{\rm cube}$; the cube has eigenvalues $3,1,-1,-3$, directly by its Walsh character eigenvectors on $\{0,1\}^3$. The nonzero eigenvalues of $M^T M$ and $MM^T$ coincide. Therefore all eigenvalues of $B$ lie in $\{4,2,0,-2\}$, and
\[
B^4=4B^3+4B^2-16B.
\tag{5}
\]
Equivalently, (5) is a finite integer-matrix identity immediately verifiable from the adjacency table. We also have $\operatorname{diag}B=0$, $\operatorname{diag}B^2=4\mathbf1$, $\operatorname{diag}B^3=4\mathbf1$ (the last uses twice the number of edges in each neighborhood). Thus $B$ is walk-regular by (5).

Take $\delta=1/8$, so $m=12$, $q=4$. From (5), direct multiplication gives
\[
(I-B/8)^{-1}=I+\frac7{60}B+\frac1{60}B^2+\frac1{240}B^3.
\]
Its diagonal is $13/12$. The matrix $H$ in (4) therefore has constant diagonal $11/6$. The actual simplex of (3) has dimension eleven, lengths $1$ and $\sqrt{9/8}$, and the exact inradius
\[
r=\frac1{12\sqrt{11/6}}=\frac1{\sqrt{264}}.
\]
Its centroid is its unique incenter. Yet the two facets obtained by deleting vertices 0 and 2 cannot be congruent, since congruence would induce an isomorphism of their longer-edge graphs, which the degree-three induced-subgraph test excludes. This refutes the specific Version 3 in its full original Euclidean setting. Repeating this regular graph on disjoint components yields more examples; the result does not assert a minimum possible dimension.

## 4. How many continuous centers are needed?

On genuine simplices one noncontinuous detector exists: order the coordinates of the finite signature once and for all, choose the lexicographically least signature among the vertices, and take the centroid of all vertices with that signature. This selects one symmetry orbit. On an equifacetal simplex it is the entire vertex set; otherwise it is a proper subset, whose centroid differs from the full centroid by uniqueness of barycentric coordinates. The map is equivariant and globally defined, but no continuity is claimed.

For continuous centers the situation differs.

**Theorem.** Let $m\ge5$ be an odd prime. If $r$ continuous center functions have simultaneous coincidence exactly on the equifacetal $(m-1)$-simplices, then
\[
r\ge\frac{m+1}{2}.
\tag{6}
\]
In particular a single continuous detector by coincidence with the centroid is impossible already in dimension four.

**Proof.** Use the Euclidean space $E=\mathbb R^{\binom m2}$ of hollow symmetric squared-distance arrays on the labeled vertex set $\mathbb Z/m$. Permutations act orthogonally by relabeling. The cycle rotation subgroup $C_m$ has $(m-1)/2$ edge orbits, determined by the unoriented cyclic separation. Consequently its invariant subspace $E^{C_m}$ has that dimension, and its orthogonal complement $U$ has dimension $(m-1)^2/2$. Every nonidentity element of the prime cyclic group generates it, so $U$ has no nonzero vector fixed by any such element. Its unit sphere has a free action of $C_m$.

Choose the base squared-distance array $D_0$ with off-diagonal value $1+1/8$ for the cycle edges, $1$ otherwise. Its actual distance-array stabilizer is the dihedral group of this cycle, since it has exactly two distinct edge values. Its centered Gram matrix is positive definite on $W=\mathbf1^\perp$ by (3) with degree two. Positive definiteness on $W$ remains true on a sufficiently small neighborhood of $D_0$. Further, no permutation outside the stabilizer of $D_0$ can stabilize an array sufficiently near $D_0$: the finitely many distances $\|\pi D_0-D_0\|$ for permutations outside that stabilizer have a positive minimum, and permutation isometries preserve the norm. Thus we can choose $\eta>0$ such that for every unit $u\in U$, $D=D_0+\eta u$ is a genuine Euclidean simplex array, with stabilizer contained in the dihedral group.

None of these arrays is equifacetal. Otherwise its stabilizer would act transitively on the vertices. A subgroup of the dihedral group with no nonidentity rotation has order at most two (two distinct reflections multiply to a nonidentity rotation); it cannot be transitive for $m\ge5$. A nonidentity rotation would fix $u$ since it fixes $D_0$, contradicting the freeness on $S(U)$.

Realize the simplex continuously as $v_i(D)=G(D)^{1/2}e_i$, where $G(D)=-PDP/2$. These are actual points in $W$. Continuity of the positive square root and its covariance under orthogonal conjugation imply, for a permutation matrix $M_\pi$,
\[
v_i(M_\pi D M_\pi^T)=M_\pi v_{\pi^{-1}(i)}(D).
\]
Thus evaluation of any continuous center on this realization is a continuous $C_m$-equivariant map into $W$, using both of the original center invariances. For the supposed detecting family $X_1,\ldots,X_r$, the difference vector
\[
(X_2-X_1,\ldots,X_r-X_1)\in W^{r-1}
\]
is nonzero everywhere on the sphere of arrays just constructed. On normalizing it we obtain a continuous $C_m$-equivariant map
\[
S(U)\longrightarrow S(W^{r-1}).
\]
Both actions are free, because a nonidentity rotation of prime order fixes only the constant vectors of $\mathbb R^m$, none nonzero in $W$. Dold's generalized Borsuk–Ulam theorem [11] precludes an equivariant map from a higher-dimensional free-action sphere to a lower-dimensional one (the domain would be at least as connected as the target dimension). Thus
\[
\frac{(m-1)^2}{2}-1\le (r-1)(m-1)-1,
\]
which is (6). For $m=5$ and $r=2$, this would be a prohibited map $S^7\to S^3$. Taking the two centers to be a purported detector and the centroid proves the stated negative answer. $\square$

## 5. The enlarged domain in Prieto-Martínez's formulation

The 2023 paper [4, Section 4] explicitly enlarges the objects to arbitrary sets of $d+1$ distinct points of $\mathbb R^d$, no longer requiring affine independence, and defines each facet as a $d$-point subset. On this literal enlarged domain, even the noncontinuous single-center assertion is false. Take the four collinear points
\[
\{-2e_1,-e_1,e_1,2e_1\}\subset\mathbb R^3.
\]
The central inversion fixes the set and has only one ambient fixed point, zero. Hence every equivariant center equals zero on this set. But deleting $-2e_1$ or deleting $-e_1$ gives triple distance multisets $\{1,2,3\}$ and $\{1,3,4\}$ respectively. The set is not equifacetal. This also corrects the literal degenerate extension in [4, Theorem 5]. The proof there for dependent tuples uses coincidence of weighted averages to infer equality of the weights, which is not justified without affine independence; the assertion that some vertex must be the centroid of the others is false as well. The set-theoretic orbit-extension argument, when the required common stabilizer-fixed points exist, is valid and useful on genuine simplices. On that genuine domain our finite-list and single-center conclusions above apply without this degeneration issue.

## References

[1] A. L. Edmonds, *The Geometry of an Equifacetal Simplex*, Mathematika 52 (2005), 31–45, https://arxiv.org/abs/math/0408132 .

[2] A. L. Edmonds, *The center conjecture for equifacetal simplices*, Advances in Geometry 9 (2009), 563–576, https://doi.org/10.1515/ADVGEOM.2009.027 ; open copy https://doi.org/10.18452/10840 .

[3] P. Kuchment, *On the question of the affine-invariant points of convex bodies* (Russian), Optimizacija 8(25) (1972), 48–51, 127, MR0350621. English translation *On a problem concerning affine-invariant points of convex sets*, Theorem 3(2), https://arxiv.org/abs/1602.04377v3 .

[4] L. F. Prieto-Martínez, *The concept of center as an equivariant map and a proof of an analogue of the center conjecture for equifacetal simplices*, 2023, https://arxiv.org/abs/2301.09945v2 .

[5] Martínez-Rico, Prieto-Martínez and Sánchez-Cauce, *On the concept of center for geometric objects and related problems*, 2025, https://arxiv.org/abs/2501.11444 .

[6] P. McMullen, *Simplices with Equiareal Faces*, Discrete & Computational Geometry 24 (2000), 397–411, https://doi.org/10.1007/s004540010044 .

[7] A. L. Edmonds, M. Hajja and H. Martini, *Coincidences of simplex centers and related facial structures*, Beiträge zur Algebra und Geometrie 46 (2005), 491–512. Open copy https://eudml.org/serve/126304/accessibleLayeredPdf/0 .

[8] C. D. Godsil and B. D. McKay, *Feasibility conditions for the existence of walk-regular graphs*, Linear Algebra and its Applications 30 (1980), 51–61, Figure 2, https://doi.org/10.1016/0024-3795(80)90180-9 .

[9] C. D. Godsil and B. D. McKay, *Constructing cospectral graphs*, Aequationes Mathematicae 25 (1982), 257–268, https://doi.org/10.1007/BF02189621 .

[10] S.-L. Kong, E. L. Wyman and Y. Xi, *Cospectral vertices, walk-regular planar graphs and the echolocation problem*, Advances in Mathematics 482 (2025), 110626, https://arxiv.org/abs/2401.06022v2 ; https://doi.org/10.1016/j.aim.2025.110626 .

[11] A. Dold, *Simple proofs of some Borsuk-Ulam results*, Proceedings of the Northwestern Homotopy Theory Conference, Contemporary Mathematics 19 (1983), 65–69.

[12] For a modern explanation of the classical invariant-polynomial finite-generation and equivariant-generator method, see B. Blum-Smith and S. Villar, *Machine Learning and Invariant Theory*, Notices of the American Mathematical Society (2023), https://doi.org/10.1090/noti2760 ; https://arxiv.org/abs/2209.14991 .

## Status and verification

Version 1 and pointwise realization have explicit 1972 prior credit. Version 2's finite existence also follows from classical invariant finite-generation; the explicit moment formula is an elementary geometric application. The main contributions asserted here are the explicit finite separating family, geometric spectral disproof of Version 3 and detecting-family lower bound, with priority provisional. This is a mathematical manuscript; no machine-checked Lean endpoint or external peer-review claim is made. The finite graph calculations can be independently checked directly from the adjacency table and polynomial identities, without search, numerical geometry, or a graph-isomorphism solver.

Exact finite certificate: [edmonds-eleven-simplex-certificate.js](edmonds-eleven-simplex-certificate.js). The longer initial proof is retained as [PROOF.md](PROOF.md).
