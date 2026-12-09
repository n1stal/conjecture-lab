# Complete-edge frame inequality for every d-polytope with d+2 vertices: Ledford–Rivera-Ayala–Schroeder Conjecture 5.13

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Scope and source

Jeff Ledford, Kevin Rivera-Ayala, Emma Schroeder, *A note concerning frames and geometric inequalities*, arXiv:2509.05611v1 (September 2025), https://arxiv.org/pdf/2509.05611, §5.1–5.3 derive quadrilateral, square-based pyramid and bipyramid instances, then Conjecture 5.13 (§5, p.12) asks for the all-dimensional inequality with c_d=2(d+2)^{d−1}. The added segments Q^o are defined on p.6 as completing the edge frame, and their squared lengths appear as ||vol_1(Q^o)||² in equations (5), (7), (8), (10), (12), and the general formula on p.11. The conjecture's displayed numerator instead prints vol_d(Q^o), which is a typographical inconsistency: Q^o consists of synthetic edges, not d-dimensional content. Read with the definition and every preceding formula, the intended numerator is the sum of squared lengths of all actual edges plus all added segments. The independent EmergentMind problem index https://www.emergentmind.com/open-problems/conjectured-inequality-polytopes-d-plus-2-vertices makes exactly that interpretation while reproducing the printed typo in its reference. The proof below proves the meaningful intended conjecture and its explicit quadratic correction, not merely a typographical counterexample. A note on the literal misprint and a strict interior-point interpretation follows.

We prove a translation- and scale-invariant stronger theorem for every full-dimensional convex d-polytope Q in R^d with exactly d+2 vertices, not necessarily inscribed or containing the origin. Let V=vol_d(Q) and let E_L=Σ_{i<j}||v_i−v_j||² be the sum of squared lengths of the complete edge frame, consisting of all actual edges and all missing chords. There is a canonical simplicial subdivision Q=⋃ T_{ij} with simplex volume vector t=(t_{ij}) such that
  ||t||_2² + ε(t) ≤ E_L^d/[2(d+2)^{d−1}(d!)² d^d],
  0≤ε(t)≤V²/2.
Here ε is an explicit fixed quadratic form in the cell volumes, depending only on the Radon-partition combinatorial type, not on the vertex coordinates. In fact it gives an exact determinant identity, exactly generalizing the low-dimensional matrices in §5 and resolving the determinant-bookkeeping issue. We also show an interior-point subdivision meeting the conjecture if that condition is read strictly even for pyramids.

## 1. Unique affine dependence and the canonical Radon subdivision

Set n=d+2. Since Q is full-dimensional, the homogeneous (d+1)×n matrix of columns (v_i,1) has rank d+1 and a one-dimensional nullspace. Pick a nonzero affine relation; since its coefficients sum to zero, split the index set into nonempty positive and negative parts A,B and the zero part C. Normalize the positive coefficients α_i>0 on A and negative coefficients −β_j<0 on B to satisfy Σ_{i∈A}α_i=Σ_{j∈B}β_j=1. There is then a unique Radon point
  p=Σ_{i∈A}α_i v_i = Σ_{j∈B}β_j v_j.
Both |A|, |B| are at least two: if one part were a singleton, its vertex would be a convex combination of other vertices, contrary to the exact vertex assumption. Thus d≥2 automatically. Removing any i from A∪B kills the unique affine relation, so the remaining d+1 vertices are affinely independent. Denote by Δ_i the full-dimensional simplex omitting vertex i, with d-volume D_i. If i∈C, the remaining vertices are affinely dependent because the original relation is supported on A∪B, so put D_i=0.

The simplices Δ_i, i∈A, triangulate Q with disjoint interiors. For coverage, every x∈Q has some nonnegative barycentric coefficient list t with Σ t=1, and all other lists giving x differ by a scalar multiple of the unique relation c=(α on A, −β on B, 0 on C). Shift the list along c by λ= max_{i∈A} (−t_i/α_i)≤0. This makes at least one A-coordinate zero and keeps all coordinates nonnegative: all A remain nonnegative by construction, B can only increase, C unchanged. Hence x belongs to at least one Δ_i, i∈A. Moreover, the endpoint list with at least one zero A-coordinate is uniquely determined by x: starting from any feasible list, the smallest feasible scalar shift is exactly this endpoint, independent of the starting list. If x lies in the interior of Δ_i, its corresponding list has exactly one zero at i, with every other coefficient positive. Then it cannot lie in the interior of Δ_l for another l∈A by endpoint uniqueness. Intersections similarly are common faces: membership in both Δ_i and Δ_l forces the common endpoint list to have both coordinates zero, so the intersection is the convex hull omitting both indices. This proves triangulation. By reversing the dependence the simplices Δ_j, j∈B, likewise triangulate Q.

For each i∈A and j∈B, define
  T_{ij} = conv({p} ∪ {v_l : l≠i,j}).
These are d-simplices of strictly positive volume. Indeed within Δ_i, p is the relative-interior point of the B-face with positive barycentric coordinates β_j there. Inserting p in that face gives the stellar subdivision of Δ_i into the simplices T_{ij}, j∈B; the volume of T_{ij} is β_j D_i by determinant linearity in the replaced column (the only nonzero term comes from the omitted vertex j). To see coverage and disjoint interiors explicitly, for any barycentric weights t of a point of Δ_i, subtract from B-weights the vector θβ with θ=min_{j∈B} t_j/β_j, assign coefficient θ to p, and keep other weights. One B-coordinate vanishes, all coefficients stay nonnegative with the same sum, and the point is unchanged. This maximal θ is unique; the same argument as for Δ_i gives disjoint cell interiors. The subdivision is compatible across different Δ_i because the same B-face point is inserted in common faces. Thus all T_{ij}, i∈A,j∈B, form a simplicial subdivision of Q whose simplex vertices share p. The symmetric construction in Δ_j, j∈B, gives the identical cells T_{ij}, i∈A. In particular, if t_{ij}=vol_d(T_{ij}), then
  D_i = Σ_{j∈B} t_{ij} (i∈A),
  D_j = Σ_{i∈A} t_{ij} (j∈B),
  V = Σ_{i∈A,j∈B} t_{ij},
  D_l = 0 (l∈C).
All volumes and identities are exact, including pyramidal and iterated-pyramidal types with C nonempty.

## 2. Exact determinant identity for the complete edge frame

Let ̄v=(1/n)Σ_i v_i and let X be the d×n matrix with columns x_i=v_i−̄v, so Σ_i x_i=0. The frame operator for the complete edge frame is
  S = Σ_{i<j}(v_i−v_j)(v_i−v_j)^T = n XX^T.
Indeed the expansion of the double sum over all ordered i,j, divided by two, gives nΣ_i x_ix_i^T−(Σ_i x_i)(Σ_j x_j)^T = nXX^T. Its trace is E_L and it is positive definite because the vertex differences span R^d.

Stack the all-ones row beneath X to make the (d+1)×n matrix Y. Then
  YY^T = diag(XX^T,n),
  det(YY^T)=n det(XX^T).
By Cauchy–Binet,
  n det(XX^T)=Σ_{i=1}^n det(Y_{omit i})²=(d!)² Σ_{i=1}^n D_i².
Each square minor is the affine Euclidean simplex volume squared times (d!)²: subtract one column from each other column, expand the determinant by the last row, and use the standard edge-determinant volume formula (translation by ̄v is immaterial). This equality also holds for degenerate zero D_i. There are exactly n minors since n=d+2.
Multiplying by n^{d−1} gives the exact completed-edge determinant identity
  det S = n^{d−1}(d!)² Σ_{i=1}^n D_i²
        = n^{d−1}(d!)² [Σ_{i∈A}(Σ_{j∈B}t_{ij})² + Σ_{j∈B}(Σ_{i∈A}t_{ij})²].
This is the required generalization of the source's frame determinants for d=2,3. It avoids any graph-tree enumeration entirely, although the original constant's tree-count interpretation is consistent with it.

## 3. Explicit correction and proof of the conjectural bound

Define
  ε(t)= Σ_{i∈A} Σ_{j<j' in B} t_{ij}t_{ij'} + Σ_{j∈B} Σ_{i<i' in A} t_{ij}t_{i'j}.
Choose arbitrary label orders for the unordered pairs. This is the sum of products of cell volumes sharing exactly a row or a column. Then
  (1/2)[Σ_i(Σ_j t_{ij})² + Σ_j(Σ_i t_{ij})²] = Σ_{ij}t_{ij}² + ε(t).
Since distinct cells cannot share both a row and a column, ε is a sum over a subset of all unordered distinct cell pairs. Thus nonnegativity of the simplex volumes gives
  0≤ε(t)≤Σ_{a<b}t_a t_b=(V²−||t||_2²)/2≤V²/2.
The underlying Z-matrix, before dividing by two and subtracting identity, is M^TM for the row-and-column incidence matrix M of the rectangular cell array: diagonal entries 2, off-diagonal entries 1 when row or column is shared and zero otherwise. It is symmetric positive semidefinite, with nonnegative entries and constant row sum |A|+|B|, matching the structural conditions in §5. The correction ε itself need not be PSD on arbitrary real t; the conjecture only demands nonnegativity for actual volume vectors. For the 2×2 case it is exactly (T1+T3)(T2+T4) with cells labeled cyclically; for the 2×3 case it gives the source's bipyramid Z-matrix; for the square pyramid the zero-affine-coefficient apex gives the same 2×2 pattern.

The arithmetic-geometric mean inequality applied to the positive eigenvalues of S gives det S≤(tr S/d)^d=(E_L/d)^d. Combining the exact determinant identity with the displayed expansion yields
  ||t||_2² + ε(t) = det S/[2n^{d−1}(d!)²]
                  ≤ E_L^d/[2(d+2)^{d−1}(d!)²d^d].
This proves the conjectural inequality with its precise constant and an explicit universal bound C=1/2, in every dimension and every combinatorial type. Equality holds exactly when the complete edge frame is tight, i.e. S is a scalar multiple of identity.

## 4. If the conjecture requires the common subdivision point to be strictly interior

The source's general discussion p.11 says choose p∈int(Q), but its square-pyramid example chooses the intersection of the base diagonals (on the boundary). The canonical Radon point above is interior whenever C is empty, and otherwise can be on the boundary. The exact identity above uses the point the source's low-dimensional constructions choose. If one insists on a strictly interior insertion point for every Q, we now show the inequality still holds with a slightly smaller explicit correction on an interior cone triangulation.

First characterize facets. For i∈A,j∈B, the d vertices other than i,j are affinely independent, because removing even one nonzero-coordinate vertex kills the unique relation. Their hyperplane is a supporting hyperplane: if ℓ is a nonzero affine linear functional vanishing on these d vertices, the relation gives α_iℓ(v_i)=β_jℓ(v_j). Neither value can be zero, as that would force both zero, contradicting full-dimensionality. They therefore have the same sign, and the hyperplane supports Q. Thus F_{ij}=conv{v_l:l≠i,j} is a simplicial facet. For l∈C, all vertices other than l retain the unique affine relation and have affine rank d−1 (d+1 columns with rank d), so they span a supporting facet F_l (only v_l lies outside the hyperplane).

These are all facets. A facet has dimension d−1 and hence contains at least d affinely independent vertices; it omits at least one vertex by full-dimensionality, and with n=d+2 can omit only one or two. If it omits one active index i∈A∪B, the remaining vertices are full-dimensional, impossible. If it omits two active indices of the same sign, any affine functional vanishing on the facet and strictly positive on the omitted vertices contradicts the affine relation. If it omits a neutral and an active index, the relation has only one nonzero term off the supposed facet, again contradictory. If it omits two neutral indices, the remaining d vertices still satisfy a nontrivial affine dependence and therefore cannot span a (d−1)-facet. This proves the facet list. The Radon point p is strictly on the inner side of each F_{ij} since ℓ(p)=α_iℓ(v_i)>0 after choosing the positive sign, and lies on each F_l for l∈C. Hence p is interior when C is empty.

For C nonempty, triangulate the boundary into (d−1)-simplices using its vertices, compatibly across facets (e.g. apply the standard pulling triangulation obtained by a fixed vertex order, whose restriction to a face is the pulling triangulation in that same order). The F_{ij} remain unchanged because they already are simplices. Cone each boundary simplex to an arbitrary interior point p' to obtain a subdivision into d-simplices with disjoint interiors and common vertex p'; every other vertex is absent from some boundary facet, so p' is the sole common vertex. This standard coning fact also follows from intersecting the ray from p' to any other point through the boundary exactly once.

Let p' approach p along an interior segment, for instance p'=(1−δ)p+δ ̄v with δ↓0; ̄v interior because it is a strictly positive convex combination of all vertices. The cone volumes over the F_{ij} converge to the canonical t_{ij}, and every other cone volume tends to zero: those boundary simplices belong to neutral facets F_l containing p. This is just continuity of affine simplex determinants. Define ε'(t') as one half of the correction in §3 evaluated only on the cone cells corresponding to F_{ij}; equivalently zero coefficients involving any of the additional cells. Thus 0≤ε'≤V²/2 for every such interior subdivision. At the limiting p, the total squared cell volumes plus ε' tend to ||t||²+ε(t)/2, which is strictly smaller than the bound in §3, since ε(t)>0: both A,B have at least two elements and all t_{ij}>0. By continuity, sufficiently close strictly interior p' satisfies the desired inequality, with the same exact denominator and explicit ε'. This proves the stated all-dimensional existence of a subdivision with common interior point even under that stricter reading. The original construction uses the canonical p and the sharper exact determinant identity.

## 5. The printed synthetic-content typo is genuinely false if taken literally

If the numerator literally uses d-dimensional content of the added individual synthetic edges, then each such edge has d-content 0 for d≥2, and the statement is not the one motivated by the preceding equations. Already an inscribed unit-radius square in d=2 shows failure independent of the choice of interior insertion point in its four-edge cone partition. Its actual edge-length square sum is 8, and its area is 2. Any four triangular cells dividing it have sum of squared areas ≥2²/4=1 by Cauchy–Schwarz, whereas the printed numerator with zero 2-content for synthetic diagonals gives 8²/[2·4·(2!)²·2²]=1/2. The additional nonnegative correction cannot help. If "Q^o" is instead read as its convex hull rather than a list of added edges, it contradicts the source's definition of ||vol_1(Q^o)||² as sum of squares of edge lengths and does not define the required volume vector. We prove the intended statement rather than claiming novelty for this elementary typo.

## Novelty and context

The full source is arXiv:2509.05611v1; no newer version appeared in the current arXiv record. Lead author's later 2026 arXiv:2608.04392v2 concerns the distinct maximal-volume nine-vertex inscribed 3-polytope problem, not Conjecture 5.13. Exact title, Conjecture 5.13, author names and Radon+frame, arXiv ID, registry-index (Conjectures.io, Palomar, TrureTuring, Hexagon, LTS, ProofAtlas, aiXiv, EulerSolve) and LAIF December 2026 PDF arXiv:2612.01141 (no source ID hit) searches produced no full proof of this conjecture. EmergentMind currently lists it as an open problem. A machine review on Pith dated Aug15 2026 https://pith.science/paper/2509.05611 identifies missing completed-edge determinant bookkeeping in d=2,3; the above covariance/minor identity fills exactly that gap in all dimensions, without depending on the machine review as mathematical evidence. The standard identity is Cauchy–Binet plus centered covariance, not a new linear algebra theorem. No claim that polytope volume bounds or Radon geometry themselves are new. Priority remains provisional, not exhaustive.

Mathematical proof only, no machine compilation. Two independent mathematical and primary-scope audits passed.