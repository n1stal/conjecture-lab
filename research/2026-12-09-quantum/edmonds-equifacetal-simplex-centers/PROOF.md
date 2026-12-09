# Continuous centers of simplices: all three Edmonds conjecture versions, and a single-center obstruction

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Explicit separating continuous centers; a counterexample to the perimeter/incenter characterization; no universal single continuous detector



### Prior-art clarification (9 December 2026)

Version 1 and the assertion that every symmetry-fixed point is the value of a continuous equivariant center are direct consequences of Peter Kuchment, *On the question of the affine-invariant points of convex bodies*, Optimizacija 8(25) (1972), 48–51,127; English translation [arXiv:1602.04377v3](https://arxiv.org/pdf/1602.04377), Theorem 3(2), pp. 2–4. His result applies to compact convex bodies with nonempty interior and any compact subgroup G of GL(d), together with translations: take G=O(d) for Euclidean isometries and restrict to full-dimensional simplices. In larger ambient dimension, transport through an isometry of the affine span; equivariance makes this well-defined and local orthonormal frames give continuity. We include our explicit polynomial construction because it also yields the finite universal list required in Version 2, which does not follow merely from pointwise realization. We claim no novelty for Version 1 or pointwise existence itself. The finite-list result of Version 2 can alternatively be viewed as an application of the classical finite-group invariant-ring finite-generation and orbit-separation theorems to the distance arrays with one distinguished vertex. The explicit polynomial construction below provides a concrete list of positive barycentric-weight centers; it does not claim new invariant theory. The Version 3 counterexample and distinct single-center obstruction remain provisional independent results.

### Exact original questions and why the later analogue is different
A. L. Edmonds, *The Geometry of an Equifacetal Simplex*, Mathematika 52 (2005), 31–45, arXiv:math/0408132, first posed the center conjecture in 2004. His follow-up *The center conjecture for equifacetal simplices*, Advances in Geometry 9 (2009), 563–576, DOI https://doi.org/10.1515/ADVGEOM.2009.027, open full paper https://edoc.hu-berlin.de/items/d03a8dcd-aec3-40f9-b72a-241ec9d37675 (PDF https://edoc.hu-berlin.de/server/api/core/bitstreams/6bca1115-db49-44fb-ba48-2d8c445d309d/content), formulates three versions. Definition 1, pp565–566, requires a center function continuous on at least every affinely independent (d+1)-tuple in an ambient Euclidean space R^n, n≥d; its values lie in the affine span, are invariant under permuting vertices, and equivariant under ambient isometries. A center of a simplex is a value of some such globally defined function. Equifacetal means all d+1 opposite facets are congruent; the author already proved that this is equivalent to a transitive isometry group on vertices, and that every equifacetal simplex has a unique center, its centroid.

The three exact conjectures are:
* Version 1 (p567, lines157–160): uniqueness of center implies equifacetality.
* Version 2, Strong Center Conjecture (p567, lines162–167): in each dimension there should be a finite list of globally defined center functions whose values coincide exactly on equifacetal simplices.
* Version 3, Precise version (p569, lines288–301): every vertex-uniform simplex (each vertex has the same multiset of edge lengths to the other vertices) whose incenter is its centroid is equifacetal. The author proved this last version through dimension 6 by lengthy determinant computations; it was open in higher dimensions. His version 2 merely asks for some finite list, not necessarily the perimeter centers and incenter of Version 3.

We answer Versions 1 and 2 affirmatively in every dimension, in a stronger form that **all symmetry-fixed points in the affine span are realizable by globally continuous center functions**. We disprove Version 3 by an explicit genuine Euclidean simplex in dimension 31 (in fact infinitely many dimensions). We additionally answer the separate stronger *single-center* question posed by L. F. Prieto-Martínez, arXiv:2301.09945v2 https://arxiv.org/pdf/2301.09945, §5 p5: it is impossible to choose one continuous center which differs from the centroid on every nonequifacetal simplex; this already fails in dimension 4. If continuity is dropped, such a single center does exist on genuine nondegenerate simplices, explicitly constructed below.

Mandatory prior distinction: Prieto-Martínez's 2023 Theorem 5 uses arbitrary equivariant maps, not continuous ones. Its §5 explicitly says the original continuous problem remains unresolved, and the single-center question remains unresolved. The 2025 review Martínez-Rico–Prieto-Martínez–Sánchez-Cauce, arXiv:2501.11444 https://arxiv.org/pdf/2501.11444, pp12–14, likewise discusses the open continuous-center problem. We do not claim the abstract noncontinuous orbit-extension principle as new; it is in their work. Our finite polynomial constructions address the exact continuity and finite-list requirements. We also distinguish their enlarged degenerate-point-set setting from Edmonds's original genuine simplex; see a precise correction at the end.

Targeted searches for the exact conjecture, continuous centers, vertex-uniform/equiareal simplices, nontransitive walk-regular and strongly regular graphs, rook/Shrikhande constructions, and indexed 2025–2026 arXiv, aiXiv, Conjectures.io, EvidencePress, Hexagon, TrureTuring, Palomar, MathDB, LTS and related catalogues found no direct prior solution of these exact remaining versions. The Open Problems Library OPL-000078 (updated November 26, 2026) calls the 2023 paper a possibly related analogue, and leaves the relation to the original uncertain; its primary §5 confirms continuity was left open. Priority is provisional. The main tools below (unique factorization, Gram matrices, classical Dold theorem) are established and explicitly credited.

## I. Explicit finite continuous centers and the complete fixed-point theorem

### 1. Finite rooted distance signature
Fix d≥1 and write m=d+1. Let V=(v_1,...,v_m) be an actual ordered affinely independent m-tuple in R^n. Write D_{ij}=||v_i−v_j||² for squared distances, also meaningful for arbitrary tuples. Introduce indeterminates t and y_{ab} for 1≤a<b≤m. For each distinguished vertex i define the following polynomial:
 P_i(t,y;V) =
 ∏_{π∈S_m : π(1)=i} [ t + Σ_{a<b} y_{ab} D_{π(a),π(b)} ].        (1)
The product has degree (m−1)!, a finite number depending only on d. Its list s_i(V) of coefficients (in any fixed ordering of all monomials of this degree) is a finite real vector; include zero coefficients. Every entry is a polynomial with nonnegative coefficients in squared distances, hence continuous and nonnegative. It is invariant under isometries and transforms with the distinguished index under a relabeling of the tuple: reindexing permutes the factors with the new root. No explicit choice of ordering of unlabelled facets or vertices is involved.

The key equivalence for a genuine simplex is
 s_i(V)=s_j(V)  ⇔  some isometry of the simplex sends vertex i to vertex j.      (2)
For the forward direction, equality of signatures means equality of the polynomials (1) over the field of real numbers. Each factor is a nonconstant linear polynomial with coefficient of t equal to 1, hence irreducible and monic in t. Unique factorization of the polynomial ring R[t,y] implies equality of the multisets of these factors, since their monic normalization fixes scalar associates. In particular, there exist permutations π,σ with π(1)=i, σ(1)=j and equality
 D_{π(a),π(b)}=D_{σ(a),σ(b)} for every a<b.
The resulting bijection between actual vertices preserves all distances and sends i to j. It extends to an isometry of their affine span: take one vertex as origin, the Gram matrices of all difference vectors are equal by the polarization identity for distances, so the induced linear map on their basis is orthogonal. Extend the span isometry to the ambient Euclidean space by an orthogonal map on the normal complements. Conversely any vertex-permuting isometry carrying i to j gives an exact bijection of the factors in (1), proving (2). Thus the finite signatures distinguish exactly the stabilizer's vertex orbits.

### 2. A universal finite list of continuous centers
Let C(V)=m^(-1)Σ_i v_i be the ordinary centroid. For each coefficient coordinate a of the signature vector, define a center function
 C_a(V) = [Σ_i (1+s_{i,a}(V)) v_i] / [Σ_i (1+s_{i,a}(V))].       (3)
The denominator is always ≥m>0. These functions are continuous even on all (possibly degenerate) tuples, are permutation-invariant, isometry-equivariant, and lie in the convex hull of the vertices by positivity. Hence they satisfy all exact requirements of Edmonds Definition 1, not merely the noncontinuous extension of the later work. There are finitely many C_a, depending only on d, not the simplex.

Suppose C(V)=C_a(V) for every a. By affine independence, barycentric coordinates relative to the vertices are unique; equality of (3) to the centroid means all its normalized weights equal 1/m. Therefore all s_{i,a}(V) are equal across i for every a, so all signature vectors s_i agree. By (2) the isometry group is transitive on vertices. It sends each opposite facet isometrically to each other facet, hence the simplex is equifacetal.

Conversely, Edmonds's previously proved transitivity theorem for equifacetal simplices implies all signatures agree and every C_a=C, or one can invoke his general unique-center proposition. The list consisting of C and all the C_a therefore has coincident values if and only if the simplex is equifacetal. This proves original Version 2 in every dimension; Version 1 follows immediately since a unique center forces every function in the list to have that value. The reverse implication was already Edmonds's theorem.

### 3. Every symmetry-fixed affine point is a continuous center
The method proves more than uniqueness. For a fixed actual simplex S with coordinates V, let z be any point in its affine span fixed by every simplex isometry. Express z uniquely as Σ_i λ_i v_i with Σ_i λ_i=1. Since vertex permutations induced by isometries preserve z, uniqueness of barycentric coordinates implies λ_i is constant on each stabilizer orbit. By (2) it is a function of the finite distinct signature values s^1,...,s^r on this particular simplex, say λ^a for the orbit with signature s^a.

Choose the following polynomial function on the entire finite signature-coordinate space (coefficients are constants depending on the given target S,z):
 f(y)=Σ_{a=1}^r (λ^a−1/m) ∏_{b≠a} [||y−s^b||² / ||s^a−s^b||²].
Every denominator is a nonzero fixed real, since these are distinct signatures; empty products are 1. By interpolation, f(s^a)=λ^a−1/m. On *any* ordered tuple W=(w_1,...,w_m), define
 F(W)=Σ_i [1/m + f(s_i(W)) − (1/m)Σ_j f(s_j(W))] w_i.      (4)
The bracket weights sum to one for every W, without any variable denominators and regardless of sign. Formula (4) is continuous, permutation-invariant, isometry-equivariant, and in the affine span. It is therefore a genuine global center function in Edmonds's sense. At S, the average of f(s_i) is zero since Σ_i λ_i=1, so F(V)=Σ_i λ_i v_i=z.

Every center must conversely be fixed by all simplex isometries by permutation invariance and isometry equivariance (Edmonds Lemma 3.2). We have proved equality of these two sets:
 {values at S of globally continuous simplex center functions}
 = {points in aff(S) fixed by every isometry of S}.              (5)
Their affine dimension is the number of vertex orbits minus 1, directly by the orbit-constant barycentric characterization. In particular the original 2004 unique-center question is settled exactly, with a stronger constructive fixed-point result. If one additionally requires similarity equivariance, normalize the squared distance arrays in (1) by their positive total for nondegenerate tuples; then the same constructions work continuously on nondegenerate tuples with unchanged separation and scale invariance of weights. This extra requirement is not imposed by the original source.

## II. Counterexample to the precise perimeter/incenter conjecture (Version 3)

We first build an explicit symmetric squared-distance matrix with a walk-regular, nontransitive graph, then verify actual Euclidean simplex admissibility and its incenter exactly. No numerical approximation.

### 1. Two explicit nonisomorphic regular graphs with common resolvent diagonals
On the additive group (Z/4Z)^2 define two Cayley graphs R and H. In both, vertices are the 16 group elements, and an undirected edge connects two vertices when their difference lies in the indicated symmetric set:
 S_R={(a,0): a=1,2,3} ∪ {(0,b): b=1,2,3},
 S_H={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}.
These are respectively the 4×4 rook and Shrikhande graphs, classical strongly regular examples. Here all needed properties can be verified directly. Both are simple degree-6 and connected (the coordinate basis differences are included). For every nonzero h in the group, the number of ordered pairs (a,b) within either connection set with a−b=h is exactly 2. For S_R, if both coordinates of h are nonzero, there is one horizontal-to-vertical and one vertical-to-horizontal pair; if exactly one coordinate is nonzero, there are two pairs of nonzero elements along that axis. For S_H, the complete difference-count table with rows h_1=0,1,2,3 and columns h_2=0,1,2,3 is
 [ [6,2,2,2],
   [2,2,2,2],
   [2,2,2,2],
   [2,2,2,2] ],
obtained by subtracting the six listed elements from each of the six listed elements modulo4. Thus if A_R,A_H are the two adjacency matrices, each satisfies
 A_T²=4I_{16}+2J_{16},  A_T J_{16}=6J_{16}.             (6)
Here J is the all-ones matrix. Their vertex neighborhoods are not isomorphic. In R the neighbors of 0 induce two disjoint triangles, horizontal and vertical. In H label its six neighbors in the displayed order 1,...,6. Their induced edges are exactly {2,3}, {1,4}, {1,5}, {3,5}, {2,6}, {4,6}, a 6-cycle (1,4,6,2,3,5,1). Translation gives the same local structure at every vertex in each graph. Therefore R and H are nonisomorphic.

Let A=diag(A_R,A_H) be the adjacency matrix of their disjoint union on m=32 vertices. It is simple degree6, but not vertex-transitive because a graph automorphism cannot exchange nonisomorphic connected components. Write K=diag(J_{16},J_{16}). By (6),
 A²=4I+2K, AK=KA=6K.
Set δ=1/12. The matrix I−δA is positive definite: ||A||_op≤6 (e.g. by Cauchy–Schwarz on each row of a 6-regular symmetric adjacency matrix, summing gives ||Ax||²≤36||x||²). Its inverse has the exact identity
 (I−δA)^−1 = (I+δA)/(1−4δ²)
              + [2δ²/((1−4δ²)(1−6δ))] K.              (7)
This follows on multiplying by I−δA and using (6). Since A has zero diagonal and K has unit diagonal, the inverse in (7) has constant diagonal across all 32 vertices, despite the two components having different isomorphism types.

### 2. Actual squared distances and full-dimensional simplex
Let P=I−J_m/m be the orthogonal projection onto the sum-zero space W=1^⊥ in R^m. Define the hollow symmetric squared-distance matrix
 D=J_m−I+δA .
Its off-diagonal entries are 1 or 13/12, positive. The centered Gram matrix is
 G=−(1/2)PDP=(1/2) P(I−δA)P.
Because A1=6·1 and A is symmetric, it commutes with P. The positive definiteness established in (7) implies G is positive definite on W and has kernel exactly span(1). Thus G is positive semidefinite of rank 31.

Use the actual vectors v_i=G^{1/2}e_i in W, identified isometrically with R^{31}. They sum to zero, and their only linear dependence is the all-ones vector; any affine dependence would also have zero coefficient sum, hence is zero. The 32 points are affinely independent, forming a genuine 31-dimensional simplex. Their Gram matrix is G. For i≠j, e_i−e_j∈W, so
 ||v_i−v_j||²=(e_i−e_j)^T G(e_i−e_j)
            =−(1/2)(e_i−e_j)^T D(e_i−e_j)=D_{ij}
using D_ii=D_jj=0. Thus the longer-distance edge graph is exactly the given disjoint union, not an abstract stand-in.

Because every row of A has degree6, each vertex has exactly six incident lengths sqrt(13/12) and twenty-five incident lengths 1. This is exactly vertex-uniformity in the original terminology. The centroid is zero.

### 3. Exact incenter equals centroid via constant inverse diagonal
The inverse of G on W, extended as zero on span(1), is
 G^+ = 2P(I−δA)^−1P
     = 2[(I−δA)^−1 − (1−6δ)^−1 J_m/m].
Its diagonal is constant by (7). Each diagonal value is positive since G^+ is positive definite on W and e_i has nonzero projection onto W.

To verify the actual geometric incenter, let V be the linear coordinate matrix with columns v_i, interpreted as a map R^m→W. It has rank m−1 and VV^T is positive definite on W. For a point x∈W, its affine barycentric coordinates relative to the simplex are
 λ_i(x)=1/m + [V^T(VV^T)^−1 x]_i .                     (8)
Indeed the coefficients sum to one since V1=0, and applying V to the coefficient vector gives x. Hence the affine supporting hyperplane of facet opposite vertex i is λ_i(x)=0. The squared norm of its linear gradient equals
 ||∇λ_i||² = [V^T(VV^T)^−2 V]_{ii} = (G^+)_{ii}.       (9)
For the last identity, V^T V=G, and singular value decomposition (or restriction to W) shows V^T(VV^T)^−2 V is the inverse of G on its nonzero eigenspaces and zero on its kernel. Thus all gradient norms are one same positive number L.

The simplex is the intersection λ_i(x)≥0. For an interior point x, the largest radius of a ball centered at x contained in the simplex is min_i λ_i(x)/L, since these are the distances to its actual supporting facet hyperplanes. The coefficients sum to one, so the radius is ≤1/(mL). At x=0 all coefficients equal1/m by (8), and this radius is attained. Equality requires all coefficients to equal1/m, so the center x=0 is the unique incenter. It equals the centroid, exactly as required by Version 3.

### 4. Not equifacetal
Delete a vertex from R versus from H. The respective remaining longer-distance edge graphs each have one intact connected component of size16, and all other connected components have ≤15 vertices. In the first deletion the unique size16 component is H; in the second it is R. These are nonisomorphic as shown above. Therefore the two induced graphs are not isomorphic. Any congruence of opposite facets would preserve the two distinct edge lengths, and hence induce such a graph isomorphism, impossible. Two actual facets are noncongruent: the simplex is not equifacetal.

We have a true full-dimensional 31-simplex satisfying every hypothesis of original precise Version 3 and violating its conclusion. This fully disproves the universal statement. Moreover the same construction works for a disjoint union of any positive number of copies of R and H with at least one of each, since (6),(7) retain the same block form, equal diagonal and regular degree; deleting from the different component types changes the count of intact components of each nonisomorphic type. This yields counterexamples in dimensions 16r−1 for every r≥2. We do not claim minimal dimension.

## III. A topological obstruction to a single continuous detector, and an explicit noncontinuous one

Prieto-Martínez's 2023 paper §5 asks the still stronger question whether one center Z satisfies Z(S)=C(S) if and only if S is equifacetal, and distinguishes continuous from arbitrary maps. This is stronger than Edmonds Version 2, which permits a finite list. For genuine nondegenerate simplices the noncontinuous variant is positive: choose the lexicographically least rooted signature value among s_i(V) from (1), and let Z(V) be the average of precisely the vertices having that signature. The choice of coefficient ordering is fixed once in the definition. By (2) these are exactly the vertices of one isometry orbit. The map is globally defined, permutation-invariant, isometry-equivariant, and lies in the simplex; if equivariance under similarity is desired, use normalized distance arrays, which preserve the same orbit equivalence. For equifacetal simplices all vertices have the same signature, and the result is the centroid. Otherwise this is the centroid of a proper vertex subset, distinct from the whole centroid by affine independence. Continuity is not claimed for this choice.

In sharp contrast no single continuous detector exists in general. More quantitatively, for a prime number m≥5 of vertices, any finite family of r globally continuous centers whose values all coincide exactly on the equifacetal (m−1)-simplices must have
 r−1 ≥ (m−1)/2.                                       (10)
This gives a substantive reason a list is necessary, beyond failure to find a particular formula.

### 1. Sphere of nonequifacetal actual simplices
Let m≥5 be prime. Work in the real vector space E=R^{binom(m,2)} of symmetric hollow arrays of squared distances on the labeled vertex set Z/mZ. Permutations act orthogonally by relabeling the unordered pairs. Write ρ for the cyclic shift and C_m for the cyclic subgroup. The space E^{C_m} fixed by rotations has dimension (m−1)/2, since each unordered edge orbit is determined by the unoriented cyclic separation 1,...,(m−1)/2, and has m elements. Its orthogonal complement U has dimension
 N=binom(m,2)−(m−1)/2=(m−1)²/2 .
It is C_m-invariant. Because m is prime, any nonidentity rotation generates C_m, so no nonzero vector of U is fixed by any nonidentity rotation: the action on its unit sphere S(U) is free.

Choose a base squared-distance array D_0 having value 1+1/8 on the edges of the cycle C_m and value 1 on all other edges, zero diagonal. This is rotation invariant. Its symmetric automorphism group is exactly the dihedral group D_m of the actual cycle graph, since the longer distances are exactly the cycle edges. Its centered Gram G_0=−P D_0 P/2 on the sum-zero space W=1^⊥ is positive definite on W: as before G_0=P(I−A_cycle/8)P/2 and ||A_cycle||≤2. Therefore it is a genuine Euclidean simplex.

For every D sufficiently close to D_0, the centered Gram G(D)=−PDP/2 remains positive definite on W. This is an open condition by the positive minimum eigenvalue on W; all off-diagonal squared distances stay positive too. Also for all such D, its stabilizer is a subgroup of the stabilizer of D_0: for each permutation π outside D_m, ||πD_0−D_0||>0, and finitely many such π have a positive minimum separation. Choosing the perturbation norm smaller than half this minimum excludes πD=D, by the triangle inequality and permutation isometry of E. Choose one fixed positive scale η sufficiently small for both conclusions.

For every unit u∈U, consider D=D_0+ηu. It remains an actual nondegenerate simplex, realized continuously by the columns of G(D)^{1/2} in W as in section II. Its stabilizer is a subgroup of D_m. If transitive on the m vertices, that subgroup would contain a nontrivial rotation: a subgroup of a dihedral group with no nonidentity rotation contains at most one reflection (product of two distinct reflections is a nonidentity rotation), thus has order at most2, and cannot be transitive when m≥5. As m is prime, a nontrivial rotation generates C_m. Invariance of D under it, together with invariance of D_0, would force u∈E^{C_m}, contradicting its unit norm in U. Hence every simplex in this perturbation sphere is nonequifacetal; we use the exact previously established equivalence of equifacetality and vertex transitivity.

### 2. Equivariance of evaluating real center functions on this sphere
Realize each D by actual columns x_i(D)=G(D)^{1/2} e_i in W (orthogonally identify W with R^{m−1}); all x_i sum to zero, so their centroid is zero. The positive-semidefinite matrix square root is continuous, so these ordered tuples vary continuously with u. If π is a permutation with orthogonal permutation matrix M_π, the relabeled array is D'=M_π D M_π^T, and because P commutes with permutations,
 G(D')^{1/2}=M_π G(D)^{1/2}M_π^T
by uniqueness of the positive square root. Thus x_i(D')=M_π x_{π^−1(i)}(D). The actual center definition's permutation invariance and isometry equivariance therefore imply that the value X(D) of any such center function obeys X(D')=M_π X(D). On the perturbation sphere this applies in particular to the cyclic group. The values are in W, as all simplex spans are W.

Suppose r continuous center functions X_1,...,X_r have the coincidence characterization. For every u∈S(U), the corresponding simplex is nonequifacetal, so the vector of actual point differences
 F(u)=(X_2(D)−X_1(D), ..., X_r(D)−X_1(D)) ∈ W^{r−1}
is nonzero. (For r=1 a coincidence characterization is already impossible.) Normalization F/||F|| defines a continuous C_m-equivariant map
 S(U) → S(W^{r−1}).
The action on the target sphere is free: a nonidentity rotation in the prime cyclic group fixes precisely the constant vectors in R^m, and W contains no nonzero constant vector; hence it fixes no nonzero vector in any finite direct sum of copies of W.

### 3. Classical equivariant obstruction and conclusion
Use A. Dold's established generalized Borsuk–Ulam theorem, *Simple proofs of some Borsuk-Ulam results*, Proceedings of the Northwestern Homotopy Theory Conference, Contemporary Mathematics 19 (1983), pp65–69. For a nontrivial finite group acting freely on two spheres, a continuous equivariant map from the first sphere to the second requires the domain dimension to be at most the target dimension. Equivalently an n-connected free G-space cannot map continuously equivariantly to a free G-space of dimension ≤n. The linear sphere actions here are continuous free actions on compact finite-dimensional manifolds, so all hypotheses hold.

Our domain dimension is N−1 and target dimension (r−1)(m−1)−1. Therefore N≤(r−1)(m−1), exactly (10). In particular when m=5 (d=4), N=8 and r=2 would give a forbidden map S^7→S^3 with free C_5 actions. Taking a supposed single detector and the centroid as the two functions produces this contradiction. Thus the proposed single continuous center cannot exist already in dimension4, or in every dimension p−1 for primes p≥5. This does not contradict the affirmative finite-list Version2 proved above.

## IV. Precise scope caveat concerning the 2023 noncontinuous analogue on degenerate point sets

The original Edmonds problem only concerns affinely independent genuine simplices. Prieto-Martínez's Theorem5 in arXiv:2301.09945v2 explicitly enlarges "simplices" (p4 lines176–192) to arbitrary subsets of n+1 distinct points in R^n, not required affinely independent; facets are the n-point subsets and equifacetal means all facets congruent. Its literal enlargement of the noncontinuous unique-center statement has a counterexample quite separate from the original conjecture.

Take n=3 and the actual four-point set S={−2e_1,−e_1,e_1,2e_1} in R³. The isometry −I fixes S and fixes only 0 in the ambient space. Consequently any equivariant center map, continuous or not, must assign 0 to S. The ordinary centroid is 0 as well. But the three-point facets S\{−2e_1} and S\{−e_1} have respectively unordered distance multisets {1,2,3} and {1,3,4}, so are noncongruent. Thus all centers coincide despite non-equifacetality on this enlarged degenerate class. The orbit-extension construction with a point fixed by the entire stabilizer remains valid, and this is the only extension principle used for *nondegenerate* genuine simplices; the issue is only this explicit extension of the domain. This also explains why the noncontinuous single-detector construction in section III is stated precisely for the original nondegenerate simplices, not arbitrary degenerate point sets.

The full original Edmonds Versions1/2 (affirmative) and Version3 (negative), and the genuine-simplex stronger single-center question (noncontinuous affirmative, continuous negative), are resolved above. No claim is made about the unrelated 2025 general center questions on arbitrary Borel measurable sets, whose topology and null-set symmetries require separate treatment.

Mathematical proof only; native Lean verification is pending. Priority provisional.