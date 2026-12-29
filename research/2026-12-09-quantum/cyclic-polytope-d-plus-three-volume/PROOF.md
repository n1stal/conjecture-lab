# Sharp cyclic volume with d+3 spherical vertices and exclusion of cyclic global maximizers

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

**Correction (30 December 2026).** We withdraw our claim to have established the unrestricted maximum volume and all its equality cases for every even dimension at d+3 vertices. That conclusion relied on Theorem 3 of Horváth–Lángi (2016). Gabriel Jarry-Bolduc identified a gap; the authors’ [corrigendum](https://arxiv.org/html/2612.43501v1) proves the stated three-simplex structure for triangular contracted Gale diagrams, not in general. Their seven-dimensional counterexample is a local but not a global maximum (Theorem 2.2 and Remark 2.3); it does not refute the proposed global value. The sharp bound and uniqueness **within the cyclic class**, the cyclic Property Z result below, and the explicit comparison which excludes cyclic global maximizers for even d≥4 do not use that theorem. The comparison answers the original Problem 2 without determining the unrestricted maximum.

## Statement and original questions

For every even integer d=2m≥2, set n=d+3. Among all convex d-dimensional polytopes with exactly n vertices on the unit sphere S^{d−1} that are combinatorially equivalent to the ordinary cyclic d-polytope, the largest d-volume is
  V_cyc(d,n) = [√n (n/d)^{d/2}]/[2 d! sin(π/n)].
It is attained exactly, up to orthogonal transformations and vertex relabeling, by the standard regular trigonometric moment-curve polytope
  H_d(n)=conv{ sqrt(2/d) (cos(2πri/n), sin(2πri/n))_{r=1}^m : i=0,…,n−1 }.
For every even d≥4, this sharp cyclic volume is strictly less than the volume of a polytope in the same sphere with d+3 vertices. Consequently no unrestricted maximum-volume d-polytope with d+3 sphere vertices is cyclic. In d=2 every convex pentagon has cyclic type, and the regular pentagon is optimal.

These settle the maximum within the cyclic class asked for in Problem 1 and all substantive remaining dimensions of Problem 2 in Ákos G. Horváth and Zsolt Lángi, *Maximum volume polytopes inscribed in the unit sphere*, arXiv:1402.6496v3 (2014), Monatshefte für Mathematik 181 (2016), 341–354, DOI 10.1007/s00605-016-0949-2, §5 (PDF pp.9–10), https://arxiv.org/pdf/1402.6496. Problem 1 also separately asks whether every cyclic polytope satisfying their local coordinate-extremality condition Property Z is congruent to the regular trigonometric polytope. The present proof solves the within-class maximum question (including the explicitly highlighted d=4 case), not that additional local-stationarity question.

Notation issue: the arXiv PDF's Remark 5 (also author-hosted preprint's Remark 3) prints iπ/n instead of 2πi/n as first frequency, with the same missing factor throughout. As printed, it gives only half a turn and cannot have the claimed D_n symmetry (already in d=2). The conventional regular full-turn trigonometric cyclic model H_d(n) above is the intended one, consistent with the source's numerical volume for C_4(7), symmetry, and regular pentagon cases. We prove the sharp maximum within the cyclic class, not a counterexample exploiting this typographical issue.

Contemporary evidence of the remaining open scope: Csaba Medgyes, *Inscribed 4-polytopes of maximal volume with seven and eight vertices*, [arXiv:2610.26886v1](https://arxiv.org/abs/2610.26886v1) (12 October 2026), Theorem 4.1 gives only the exact SOS upper bound 2/5 for cyclic 4-polytopes with seven vertices; Remark 4.4 explicitly does not claim sharpness (numerical candidate about 0.3891) and says Problem 2 remains open for even d≥6. Corollary 4.2 excludes cyclic maximizers for d=4. Its Corollary 4.3 on the unrestricted value used the subsequently corrected 2016 theorem and is not an independent justification of that value. The [28 December revision, v2](https://arxiv.org/abs/2610.26886v2), gives an independent route for this particular unrestricted case: [Corollary 5.2](https://arxiv.org/html/2610.26886v2#S5) gives the triangle–square join optimum and its equality case, and [§11, Tables 1–2](https://arxiv.org/html/2610.26886v2#S11) reports exact certificates bounding each of the other four simplicial types by 41/100 < √3/4. Maximizers are simplicial (v2, Remark 2.4 and Lemma 2.5). Thus the unrestricted four-dimensional seven-vertex result stands by this route, although [the displayed proof of v2 Corollary 7.5](https://arxiv.org/html/2610.26886v2#S7) still invokes the old structural theorem. This is a result of Medgyes, not a new unrestricted classification here. Our formula gives the sharp within-cyclic value for d=4 and the comparison answers Problem 2 in every even d≥4. Medgyes's later arXiv:2611.14674 (November 2026) addresses d=4,n=10 and refers to d=4,n=7 prior, not arbitrary even d. Hoehner–Ledford arXiv:2608.04392v2 concerns nine vertices in dimension three and notes the cyclic case in higher even dimensions was open. The 2026 result on projective inscribability of few-facet polytopes is a distinct realizability question, not a volume bound.

## 1. Rank-two Gale ordering of any cyclic realization

Let Q=conv{v_0,…,v_{n−1}} be any cyclic d-polytope in the theorem. Write ̄v=(1/n)Σv_i and let X be the d×n matrix with columns v_i−̄v. Let Y be the (d+1)×n matrix stacking the all-ones row beneath X. Since Q is full-dimensional, rank Y=d+1=n−2. Choose an orthonormal basis a,b∈R^n of ker Y, and write g_i=(a_i,b_i)∈R² (the rows of the n×2 matrix G). Then Σg_i=0, because the last row of Y is all ones, and these vectors span R² because G has rank two.

Let h=(n−1)/2=m+1. Every open half-plane H bounded by a line through the origin contains at least h of the vectors g_i, counting indices. To prove this, suppose one contains at most m. Because the cyclic d-polytope is m-neighborly (Gale's classical neighborliness theorem for the moment curve), every set of at most m vertices is a face. The number of vectors in H is nonzero: if none were strictly positive in a chosen normal direction, their sum zero would force every vector onto the boundary line, contradicting rank two. Thus the corresponding vertex subset S is a proper nonempty face, and there is an affine linear functional ℓ vanishing there and strictly positive on all other vertices. The vector (ℓ(v_i)) lies in the row space of Y and is orthogonal to both a,b, so Σ_i ℓ(v_i)g_i=0. But the complement of H has nonpositive normal component and at least one strictly negative (since their total component sum is zero and H has a positive one), all with strictly positive ℓ(v_i). Taking normal components gives a contradiction. Hence the half-plane claim.

Every line through a nonzero Gale vector has at least h vectors strictly on either side and at least one on the line. As n=2h+1, exactly one lies on the line. In particular no g_i is zero, no two are collinear, and their angular directions are all distinct and never antipodal. Relabel vertices by counterclockwise angular order of g_i. For each i, the next h indices in this cyclic order are exactly the vectors whose oriented angle from g_i is strictly between 0 and π:
  det(g_i,g_{i+r})>0 for r=1,…,h,
with all indices taken modulo n. Every unordered pair appears exactly once as one of these positively oriented pairs. No geometric uniform-spacing assumption is made here: it follows only for an actual optimizer.

## 2. Volume from the complementary Gale minors

For any pair of distinct indices i,j, let Δ_{ij} be the convex hull of the d+1 vertices omitting i and j. The complementary minor identity is
  d! vol_d(Δ_{ij}) = |det Y_{omit i,j}| = √det(YY^T) · |det(g_i,g_j)|.    (1)
To verify it, put W=(YY^T)^(−1/2)Y, whose d+1 rows form an orthonormal basis of row space Y. Stacking the two rows a^T,b^T beneath W gives a square orthogonal n×n matrix. Complementary minors of an orthogonal matrix agree in absolute value (Jacobi's complementary-minor identity, using inverse equal to transpose and determinant ±1, or the orthogonal Hodge dual of the row exterior product). This identifies |det W_{omit i,j}|=|det G_{rows i,j}|. Multiplying the first d+1 rows by (YY^T)^(1/2) multiplies the minor by √det(YY^T). The affine Euclidean simplex determinant formula gives the first equality of (1), since column translation by ̄v and appending ones is the usual homogeneous-coordinate formula. Thus all Δ_{ij} are full-dimensional by §1.

We next establish the needed volume sum directly using barycentric fibers. Fix a nonzero direction c∈R² not parallel to any g_i. Call a pair {i,j} selected if c lies in the interior of the positive cone generated by g_i,g_j. Its generators are independent and the cone's angular aperture is strictly less than π. Then
  vol_d(Q) = Σ_{selected {i,j}} vol_d(Δ_{ij}).                    (2)

Here is a proof of (2) without assuming a triangulation in advance. For x∈Q the feasible barycentric lists t∈R^n obey t_i≥0 and Yt=(x−̄v,1). This set is compact (inside the probability simplex); after choosing any one feasible t_0, every other feasible t has the unique form t=t_0+Gz, z∈R², since the columns of G span ker Y. Minimize c·z on its feasible compact polygon. The additive coordinate origin t_0 does not matter. For x in the interior of Q, a strictly positive barycentric list exists: the arithmetic centroid ̄v is interior (otherwise a supporting hyperplane would contain all vertices), so for sufficiently small ε>0, express x=(1−ε)y+ε̄v with y∈Q, and mix any barycentric list for y with the uniformly positive list for ̄v. Therefore the feasible z polygon is two-dimensional.

Exclude the finite union of convex hulls of any d or fewer vertices, a set of d-dimensional measure zero. For any remaining interior x, no feasible barycentric list has three or more zeros (otherwise at most n−3=d vertices represent x). A minimum of the nonconstant linear functional on the two-dimensional feasible polygon occurs at an extreme point, hence at least two constraints are active. Exactly two, say i and j, are active here. Their normal vectors g_i,g_j are independent. Near this point the local feasible displacement cone is precisely g_i·z'≥0, g_j·z'≥0 (other weights strictly positive). The minimum condition is equivalent to c being a nonnegative linear combination of g_i,g_j: transform to the coordinates (g_i·z',g_j·z') and test each positive coordinate axis. By the generic c choice both coefficients are strictly positive. Thus the pair is selected, and the minimizing barycentric list shows x∈Δ_{ij}.

Conversely, for any x∈Δ_{ij} from a selected pair, take its representation t having weights i,j zero. Any other feasible representation differs by Gz' with g_i·z',g_j·z'≥0. Since c is a strictly positive linear combination of those rows, c·z'>0 unless both dot products vanish, which by independence forces z'=0. Thus this is the unique minimizing list. Distinct selected Δ_{ij} cannot have overlapping interiors, because in its interior the corresponding list has precisely those two zeros and all other weights positive, contradicting uniqueness for another pair. They lie inside Q and cover it up to a set of measure zero, giving exact volume additivity (2).

For each of the n open angular gaps between consecutive Gale rays, select one generic direction c in that gap, not parallel to any g_i. A positively oriented pair (i,i+r), 1≤r≤h, has its positive cone containing exactly r of these angular gaps, regardless of their widths. Combining (1) and (2) and averaging over the n choices of direction therefore yields the exact formula
  d! vol_d(Q) = √det(YY^T) · (1/n) Σ_{i=0}^{n−1} Σ_{r=1}^h r det(g_i,g_{i+r}).       (3)
All signed minors on this right side are positive by the angular order. No external combinatorial determinant enumeration is required.

## 3. Sharp circulant skew bound

Define a real skew-symmetric n×n matrix K by K_{i,i+r}=r/n and K_{i+r,i}=−r/n for r=1,…,h and indices modulo n. These specify each unordered pair once, with diagonal zero. The final factor in (3) is exactly a^T K b, because
  a^T K b = (1/n)Σ_{i,r} r(a_i b_{i+r}−a_{i+r} b_i).
The vectors a,b are orthonormal. Hence a^T K b≤||K||_{op}, with equality possible only if b is in a top singular subspace and a=Kb/||K||_{op}.

K is circulant: for the complex Fourier vector e_l=(exp(2πi l j/n))_{j=0}^{n−1}, its eigenvalue is
  κ_l=(2i/n)Σ_{r=1}^h r sin(2πlr/n).
At l=0 this is zero. For 1≤l≤n−1 use the Dirichlet kernel
  D(θ)=1+2Σ_{r=1}^h cos(rθ)=sin(nθ/2)/sin(θ/2)
to differentiate at θ=2πl/n:
  −2Σ_{r=1}^h r sin(2πlr/n)=D'(2πl/n)=(n/2)(−1)^l/sin(πl/n).
Thus
  κ_l=−i(−1)^l/[2 sin(πl/n)].
The Fourier vectors form an orthogonal basis, so K is unitarily diagonalized and
  ||K||_{op}=1/[2 sin(π/n)].
Because n≥5 odd, the maximizing absolute eigenvalues occur exactly at l=1,n−1 (the minimum of sin(πl/n) over the nonzero residues). The corresponding real singular subspace is exactly the two-dimensional plane E_1 spanned by (cos(2πj/n))_j and (sin(2πj/n))_j. Equality in the bound for a^T K b forces both a,b to lie in E_1, and, since they are orthonormal, span{a,b}=E_1. This is the sharp geometric Gale plane condition.

## 4. Determinant normalization, global bound, and equality

Since the columns of X sum to zero, the rows of Y satisfy YY^T=diag(XX^T,n). Also, because all v_i are unit vectors,
  tr(XX^T)=Σ_i||v_i−̄v||²=n−n||̄v||²≤n.
The matrix XX^T is positive definite (full affine dimension). AM–GM for its d positive eigenvalues gives
  det(YY^T)=n det(XX^T) ≤ n(n/d)^d.
Equality occurs exactly when ̄v=0 and XX^T=(n/d)I_d. Substitute this and §3 into (3):
  vol_d(Q) ≤ √n (n/d)^{d/2}/[2 d! sin(π/n)].

We must check actual attainment and uniqueness. For the candidate H_d(n) in the theorem, its coordinates lie on the unit sphere because each of the m cosine/sine pairs has squared length 1 and the scaling is sqrt(2/d). The first harmonic makes the n vertices distinct; the real Fourier rows have rank d. The rows are orthogonal, each with squared norm n/d, and sum to zero by finite Fourier orthogonality. Thus equality holds in the determinant bound. Its homogeneous nullspace is exactly the real plane of the remaining harmonic h=m+1 (since n=2h+1 and all lower nonzero real harmonics r=1,…,h−1 are used). An orthonormal basis of this plane has rows sqrt(2/n)(cos(2πhi/n),sin(2πhi/n)). Since gcd(h,n)=1, these Gale rays run through every regular n-gon direction, and relabeling them by angular order makes their plane exactly E_1 with positive orientation. Taking a_i=sqrt(2/n)cos(2πi/n), b_i=sqrt(2/n)sin(2πi/n) in that order gives Kb=||K||a (this also follows from the l=1 eigenvalue i||K|| and real/imaginary parts). Thus equality holds in §3.

For completeness H_d(n) is genuinely cyclic in the source's combinatorial sense, not just a set of Fourier vectors. The even-dimensional trigonometric moment curve is projectively equivalent, on any full-turn open interval missing one parameter point, to the ordinary degree-d moment curve. Indeed rotate the angles by a common offset so none equals π mod 2π, and choose representatives in (−π,π); this rotation is an orthogonal transformation on each frequency plane. The change t=tan(θ/2) is strictly increasing on this interval. The homogeneous coordinates 1, cos θ, sin θ, …, cos(mθ), sin(mθ), after multiplication by (1+t²)^m, are polynomials in t of degree at most 2m=d, by the elementary half-angle formulas and de Moivre's identity. They form a basis of the space of such polynomials: linear dependence would give a trigonometric polynomial of degree ≤m vanishing identically, contradicting Fourier basis independence. Thus an invertible row transformation takes the homogeneous column list, with positive individual column scalings (1+t_i²)^m, to the homogeneous list of the ordinary moment curve (1,t_i,…,t_i^d). Invertible row transformation plus positive column scalings preserve the subsets exposed by a nonnegative linear functional with prescribed zeros, hence preserve the convex polytope face lattice. This proves cyclicity directly.

If an arbitrary cyclic Q attains the upper bound, both positive factors in (3) must attain their own upper bounds. Hence ̄v=0, XX^T=(n/d)I_d, and ker Y=E_1 in Gale-sorted label order. Its row space is the orthogonal complement of span{1}⊕E_1. The Gram matrix of actual vertices is therefore exactly (n/d) times the orthogonal projector onto that common d-dimensional subspace. The similarly Gale-sorted H_d(n) has the identical Gram matrix. Equality of Gram matrices of two spanning families gives an orthogonal transformation between them: send a linear combination of the first family to the same combination of the second, which is well defined and isometric by the Gram equality, and extends to all R^d since they span. Thus the only maximizing polytopes are the claimed congruent copies.

For d=4,n=7, the formula is √7(7/4)^2/[2·4! sin(π/7)]≈0.38905, matching Horváth–Lángi's conjectured symmetric value and improving on the October 2026 bound 2/5. The general proof is exact and computation-free.

## 5. Strict comparison excluding cyclic global maxima (Problem 2)

Let even d≥4 and n=d+3≥7. Choose positive integers r_1,r_2,r_3 as balanced as possible with sum d; thus each is floor or ceil d/3. In mutually orthogonal linear subspaces of dimensions r_1,r_2,r_3 spanning R^d, take centered regular simplices Δ_{r_i} with circumradius 1, and set P=conv(Δ_{r_1}∪Δ_{r_2}∪Δ_{r_3}). Its vertices are exactly the distinct d+3 unit points (any distinct point of the sphere is extreme in their hull, by the strictly convex Euclidean ball). Its volume is
  d! vol_d(P)= ∏_{i=1}^3 r_i! vol_{r_i}(Δ_{r_i})
             = ∏_{i=1}^3 √(r_i+1) ((r_i+1)/r_i)^{r_i/2}.           (4)
The first identity follows by subdividing each factor simplex into cones from zero to its facets; each combined d-simplex uses the origin and the corresponding r_i edge vectors in each orthogonal factor. These combined cells partition P: each point of P decomposes in the orthogonal subspaces with each component a nonnegative scaled point of that factor and total scale ≤1; selecting the factor cones covering each component gives the combined simplex. Their interiors are disjoint since each nonzero factor component lies in a uniquely determined facet cone except on lower-dimensional boundaries. The determinant is block diagonal, so summing d! times each volume gives the product of the sums of r_i! times cone volumes, namely the first identity. The second identity is the familiar regular unit-circumradius simplex volume formula: any r+1 unit vertices of a centered regular r-simplex have distinct inner products −1/r, and the Gram matrix of r edge differences based at one vertex has diagonal 2(1+1/r) and off-diagonal 1+1/r, i.e. (1+1/r)(I+J). Its determinant is (r+1)(1+1/r)^r, yielding r!V=√(r+1)(1+1/r)^{r/2}.

We prove (4) strictly exceeds the sharp cyclic bound, uniformly in d. Put A_i=r_i+1, so A_i are positive balanced integers summing n, each at least 2. The squared ratio of (4) to d!V_cyc is exactly
  R² = [4 sin²(π/n)/n] · (∏ A_i) · exp[Σ f(r_i) − d log(n/d)],
where f(x)=x log(1+1/x). The product of the balanced integers is exactly n³/27 for n≡0 mod3, (n³−3n+2)/27 for n≡1, and (n³−3n−2)/27 for n≡2. Hence
  ∏ A_i ≥ (n³/27)(320/343)
for n≥7, since 1−3/n²−2/n³≥1−3/49−2/343=320/343.

We bound the exponent loss exactly. The second derivative is f''(x)=−1/[x(x+1)²]≥−1/4 for x≥1. Taylor's inequality about x=d/3 gives
  f(r_i) ≥ f(d/3)+f'(d/3)(r_i−d/3)−(1/8)(r_i−d/3)².
Since the deviations sum to zero and their sum of squares is at most 2/3 for three balanced integers,
  Σ f(r_i) − 3 f(d/3) ≥ −1/12.
And 3f(d/3)=d log(n/d). Thus the exponential factor is at least exp(−1/12)≥11/12.

Finally sin x≥x−x³/6 for x≥0 in this range, by the elementary Taylor inequality (or integrate cos x≥1−x²/2). Since 3<π and π²<10,
  n sin(π/n) ≥ π(1−π²/(6n²)) > 3(1−10/(6·49))=142/49.
Combining,
  R² > (4/27)(142/49)²(320/343)(11/12)
      = 283909120/266827932 >1.
The inequality is exact, all n≥7, not a limiting or numerical argument.

Therefore for every even d≥4 the explicit P has strictly greater volume than every cyclic competitor. Any unrestricted maximizer is noncyclic, answering Problem 2 in every substantive dimension, including the ranges d≥6 explicitly open in October 2026. Existence of an unrestricted maximizer follows by compactness of the n-tuple sphere product and continuity of convex-hull volume. It has full affine dimension (positive feasible volumes exist), and all n points are distinct: otherwise add a new distinct sphere point in place of a duplicate; strict convexity of the sphere ensures it lies outside the existing hull and its addition strictly increases volume for a full-dimensional hull. Every global maximizer satisfies the source's Property Z by definition (a single vertex movement cannot improve it). For reference, among orthogonal free sums of three centered regular simplices the best dimensions are the balanced ones: the logarithm of each squared factor in (4) is (r+1)log(r+1)−r log r, strictly concave in r>0. This optimizes only within that family. By the corrected Corollary 1.3, the family covers Property Z when the contracted Gale diagram is triangular. We do not infer triangularity, the unrestricted maximum, or a full equality classification from the cyclic exclusion.

## Prior-art and verification statement

Current targeted searches of the exact title and arXiv identifier, Problem 1/2, Horváth–Lángi + cyclic + Fourier/Gale, 2026 papers and author lists, indexed Conjectures.io/Palomar/Delphi/LTS/Hexagon/TrureTuring/ProofAtlas/aiXiv and the December LAIF arXiv:2612.01141v1 PDF (no source ID or Horváth hit) reveal no previous full all-even-dimensional answer. The direct recent Medgyes primary citation is affirmative evidence of the remaining open scope in October 2026, and his November follow-up remains confined to four dimensions. The broad 2026 mathematical exploration at scale concerns the Fejes Tóth original three-dimensional problem, not the cyclic d+3 question. Priority remains provisional. The argument uses standard neighborliness, Gale transform/complementary minors, finite Fourier diagonalization, AM–GM, and an explicit competing orthogonal free sum; no claim that these individual tools are new. The proof is mathematical, not yet machine-verified. Two internal AI audits preceded the original release; neither caught the now-corrected dependency.

---

## Property Z cyclic realizations are global maximizers

This supplements the sharp within-cyclic theorem and strict comparison proved in the companion manuscript. It answers the additional local-extremality question in their Problem 1, arXiv:1402.6496v3 §5: every cyclic even-dimensional d-polytope with n=d+3 vertices on the unit sphere that satisfies their Property Z is orthogonally congruent to the regular trigonometric cyclic polytope H_d(n). Together with the companion theorem this resolves every part of the intended Problem 1. The source's half-angle typographical issue in its displayed regular model is discussed there.

Use d=2m≥2, n=d+3=2h+1, h=m+1, and the notation, rank-two Gale ordering, and volume formula of the companion proof. We prove that every Property Z cyclic polytope is a global maximizer in its cyclic combinatorial class, so that the already established uniqueness identifies it.

### 1. Property Z yields a strictly positive weighted tight frame

Let V be the d×n matrix of the actual unit vertices v_i, and denote F(V)=d! vol_d(conv{v_i}). We use F as a differentiable function on an ambient neighborhood of the given matrix (not only on the product of spheres). This is legitimate as follows. The companion proof shows every (d+1)-vertex affine minor is nonzero for any cyclic realization with n=d+3. Their signs stay unchanged in a sufficiently small open neighborhood of the original matrix. In that neighborhood the combinatorial type is unchanged: for any d-subset, the signs of the affine determinants formed by appending each remaining vertex determine whether its affine hyperplane supports the hull, and these signs stay unchanged. (The d-subset is affinely independent as a consequence of every (d+1)-subset's independence.) Thus the simplicial facets and all extreme vertices remain the same. Gale bases can be chosen continuously locally, by projecting and orthonormalizing the original basis onto the nearby two-dimensional kernels. Since no two Gale vectors are collinear or zero, their angular label order is locally unchanged as well. The companion volume formula, equivalently its sum of absolute homogeneous affine minors with fixed weights r/n, therefore equals a polynomial on this neighborhood: the signs of the minors are fixed. Each such minor is affine in each individual vertex column, using the appended constant row of ones. Hence F is locally multi-affine in the actual vertices.

By Property Z, each column v_i is a local maximizer of F with the other columns fixed and the given column restricted to the sphere. Its ambient gradient therefore has the form ∇_{v_i}F=λ_i v_i. In fact λ_i>0. First show the gradient is not zero. The other n−1 vertices have a full-dimensional hull because every (d+1)-subset is affinely independent. Let p be an interior point of that hull. Move v_i a small distance outward along the line from p, to v_i'=(1+t)v_i−t p, t>0. The old hull is contained in the new because v_i is a convex combination of p and v_i'. The containment strictly increases d-volume: the new point lies outside the old hull, since ⟨v_i,v_i'⟩=1+t(1−⟨v_i,p⟩)>1, whereas the old hull lies in the unit ball. A full-dimensional convex polytope gains positive volume when an exterior point is added, e.g. the pyramid over any visible facet has positive volume outside it. All these perturbations can be taken in the ambient neighborhood above. If the gradient in that column were zero, the locally affine dependence on it would make F constant under this movement, contradiction. Finally, a nonconstant affine function restricted to a sphere has its local maxima only in the direction of its gradient: the antipodal critical point is a strict local minimum (along any great-circle variation, d≥2). Thus λ_i>0.

Write D=diag(λ_i). Translation invariance of volume gives Σ_i λ_i v_i=0, i.e.
  V D 1=0.                                                     (1)
To see the second identity, vary all vertices by the common linear map I+tA with A any real d×d matrix. For t small its determinant is positive, so the volume scales by det(I+tA). The derivative at t=0 is F(V) tr A. On the other hand it is Σ_i ⟨λ_i v_i, A v_i⟩=tr(A V D V^T). Since this holds for every A,
  V D V^T=F(V) I_d.                                            (2)
Taking traces and using unit vertex norms yields
  s:=Σ_i λ_i=dF(V)>0.                                          (3)
These weighted first-order constraints include all Property Z cases, with no assumption of unweighted centering or isotropy.

### 2. A weighted version of the sharp Gale bound

Fix the positive diagonal D from §1 once and for all. Let e be the all-ones vector, l=D^{1/2}e, and P_l the orthogonal projector onto l^⊥. Let K be the fixed skew circulant n×n matrix from the companion manuscript in the counterclockwise Gale-sorted vertex labels:
  K_{i,i+r}=r/n, K_{i+r,i}=−r/n, 1≤r≤h,
with cyclic indices. Define the weighted restricted skew matrix
  A_D = P_l D^{1/2} K D^{1/2} P_l.
We view it either on all R^n (zero on l) or on l^⊥.

For an arbitrary cyclic competitor matrix V' with n unit columns, relabel those columns by its own counterclockwise Gale order, using the same index set as the current matrix. This does not change its geometric volume. Put Z'=V'D^{1/2}, U'=[Z';l^T], the latter stacking the row l^T below Z'. Its homogeneous matrix before weighting is Y'=[V';e^T]=U'D^{−1/2}. Choose an orthonormal basis a',b' for ker U' with the orientation that makes its Gale rays have the same counterclockwise label order. This is possible because ker U'=D^{−1/2}ker Y', so any basis of it is obtained from the unweighted Gale rows by positive row rescalings and one common invertible 2×2 matrix; choose its orientation positive. Ray angular order is preserved by orientation-preserving invertible transformations of the plane and positive row rescaling, and the signs of all two-row determinants are preserved.

The companion barycentric gap-average formula uses the same positively oriented pairs (i,i+r) and coefficients r/n. Apply its complementary-minor identity instead to U', and use the identity
  |det Y'_{omit i,j}|=(det D)^{−1/2}√(λ_iλ_j) |det U'_{omit i,j}|.
This follows simply by multiplying each retained column by λ_k^{−1/2}. We obtain exactly
  F(V') = (det D)^{−1/2} √det(U'U'^T) · (a'^T A_D b').           (4)
Here projection P_l does not change the bilinear pairing because a',b'∈l^⊥. The weighted angular factor is positive, being the gap average of positive determinants with positive weights.

The determinant factor has the universal bound
  det(U'U'^T) = ||l||² det(Z'P_l Z'^T) ≤ s (s/d)^d.              (5)
For the identity, subtract from each row of Z' its l-component by adding a multiple of the bottom row of U'; this row operation has determinant one and yields an orthogonal bottom row. Moreover ||l||²=s by (3). The trace of Z'P_l Z'^T is at most tr(Z'Z'^T)=Σ_i λ_i||v_i'||²=s, so AM–GM of its positive eigenvalues gives (5). Full affine span ensures Z'P_l has rank d. For the current matrix V, put Z=VD^{1/2}, U=[Z;l^T]. By (1)–(3), Zl=0 and ZZ^T=F(V)I_d=(s/d)I_d. Hence the current determinant factor attains (5).

The other factor satisfies a'^T A_D b'≤||A_D||_{op}. If we can show the current a,b of ker U attain this bound, then (4)–(5) show the current V is global optimal among all cyclic competitors, even with their arbitrary relabeling. We prove precisely this next.

### 3. Stationarity selects an eigenplane of the weighted skew matrix

The current F, expressed locally in the weighted coordinate Z via V=ZD^{−1/2}, has ambient gradient
  ∇_Z F = (∇_V F)D^{−1/2}=VD D^{−1/2}=Z.
Therefore its first derivative vanishes along every smooth variation of Z with constant Frobenius norm, since the derivative is the Frobenius inner product with Z. This observation uses only the stationarity established in §1, not any assumption that the variation keeps all columns individually unit.

Choose an oriented orthonormal basis a,b of ker U with the same Gale angular order as above. For an orthogonal n×n matrix R near identity fixing l, vary Z to ZR^T (the corresponding ambient variation of V is small). Its Frobenius norm stays constant and U becomes UR^T, so its kernel plane basis may be taken as Ra,Rb. The local combinatorial type stays cyclic and the local order unchanged by §1. The determinant factor in (4) is constant under this variation. Thus the first derivative of (Ra)^T A_D(Rb) must vanish for every such smooth orthogonal variation through identity.

For any unit w perpendicular to l,a,b, choose R(t) rotating a towards w and fixing b,l. Then derivative at zero gives w^T A_D b=0. Rotating b towards w instead and fixing a,l gives a^T A_D w=0. Since A_D sends l^⊥ into itself and is skew-symmetric, these identities for every w show that span{a,b} is invariant. Write κ=a^T A_D b. By the positive weighted factor in (4), κ>0, and
  A_D b=κ a,   A_D a=−κ b.                                    (6)
It remains to show that this eigenplane is the TOP singular plane of A_D, not a smaller eigenplane. For that the cyclic Gale angular order is decisive.

### 4. The inverse weighted skew matrix is a cycle difference operator

For cyclic shifts (P_r f)_i=f_{i+r}, put L=P_{−h}−P_h. The Fourier calculation in the companion proof gives K eigenvalue κ_l=−i(−1)^l/[2 sin(πl/n)] on the nonconstant harmonic l=1,…,n−1. On the same harmonic, L has eigenvalue
  −2i sin(2πhl/n)=−2i(−1)^{l+1} sin(πl/n),
since 2h=n−1. Their product is 1. On the constant vector both matrices vanish. Consequently
  L K=K L=I−ee^T/n.                                           (7)
Define
  L_D=D^{−1/2} L D^{−1/2}.
It is real skew-symmetric with kernel exactly span{l}. It inverts A_D on l^⊥: indeed L_D l=0, and for any z∈l^⊥,
  L_D A_D z
  = D^{−1/2} L K D^{1/2} z
  = z−D^{−1/2}e(l^T z)/n
  = z.
The projection factors cause no change here because L_D kills l and z∈l^⊥. Thus A_D restricted to l^⊥ is invertible, with inverse L_D.

For the current eigenplane, set z=a+i b∈C^n. Equation (6) says A_D z=iκ z. Hence
  L_D z=−iω z,  ω=1/κ>0.                                      (8)
Reindex the Gale-sorted labels along the h-step cyclic order i=i_0+jh mod n (possible because gcd(h,n)=1). In this order L acts by (Lf)_j=f_{j−1}−f_{j+1}. Write λ_j for the positive diagonal entries in this order, and ζ_j=z_j/√λ_j. Then (8) is exactly
  ζ_{j+1}−ζ_{j−1}=iω λ_j ζ_j,                                  (9)
with period n. The directions of the complex numbers ζ_j, viewed as planar vectors, are the same as the weighted Gale rows (positive rescaling). Those are obtained by orientation-preserving common linear transformation and positive row rescaling of the unweighted Gale rows, as established in §2, and retain the original angular cyclic order.

### 5. A winding invariant identifies the smallest positive frequency

We give a self-contained argument valid for every positive diagonal D, not only the current one. The real skew matrix L_D has rank n−1 by (7), so its complex eigenvalues consist of one zero and h opposite pairs ±iω with ω>0. Each eigenvalue is simple. To see this for the eigenvalue −iω, use the recurrence (9) which holds for any corresponding eigenvector (with ω allowed to be zero or negative as well). A solution is determined by two consecutive complex values. The transfer from (ζ_j,ζ_{j−1}) to (ζ_{j+1},ζ_j) is the 2×2 matrix with rows (iωλ_j,1),(1,0), of determinant −1. The product over a full period n is the monodromy matrix and has determinant (−1)^n=−1. A periodic eigenvector corresponds to its eigenvalue 1; the other eigenvalue is then −1. Therefore the eigenspace of periodic solutions is one-dimensional over C, so the eigenspace of L_D is one-dimensional. Since real skew matrices are normal over C and unitarily diagonalizable, algebraic multiplicity also equals one.

For any nonzero periodic solution of (9), put
  w_j=i^{−j}ζ_j.
Then
  w_{j+1}+w_{j−1}=ω λ_j w_j,        w_{j+n}=i^{−n} w_j.         (10)
The first recurrence has REAL coefficients and the second is a nonreal twist, since n is odd and i^{−n}=±i. Its Wronskian
  W_j=Im(conj(w_j)w_{j+1})
is independent of j: using w_{j+1}=ωλ_j w_j−w_{j−1}, its value is −Im(conj(w_j)w_{j−1})=Im(conj(w_{j−1})w_j). Moreover this constant is nonzero. If it were zero, some consecutive pair (not both zero, as the solution is nonzero) could be multiplied by one complex phase to be both real. The real recurrence would propagate reality to every j, both forward and backward. But the twist in (10) maps any nonzero real entry to a nonreal one after n steps, contradiction. In particular every w_j and ζ_j is nonzero, and every ratio w_{j+1}/w_j has nonzero imaginary part, of the same sign.

For each such eigenvector define
  T = Σ_{j=0}^{n−1} Arg(w_{j+1}/w_j),                           (11)
with principal arguments in (−π,π). These arguments are all strictly inside either (0,π) or (−π,0), by the nonzero Wronskian. The sum is unchanged by the arbitrary global complex phase or scaling of the eigenvector. The product of the ratios telescopes to i^{−n}; therefore T belongs to a fixed discrete set consisting of one lift of the argument of i^{−n} plus all multiples of 2π.

Now continuously deform D from the identity to the current positive diagonal, for example λ_j(t)=1+t(λ_j−1), 0≤t≤1. The matrices L_{D(t)} vary continuously and have all eigenvalues simple by the above argument. Their h positive frequencies can be followed continuously in increasing order and cannot cross. More explicitly, L_{D(t)} multiplied by i is Hermitian with continuous entries, so its ordered eigenvalues are continuous; the simple eigenvalues allow local continuous choices of normalized complex eigenvectors (apply the continuous spectral projection onto the simple eigenline to a fixed nonorthogonal vector, then normalize). Consecutive arguments in (11) are continuous for each local choice, since their ratios avoid the real axis by the Wronskian. The phase-independent number T therefore varies locally continuously along each ordered positive-frequency branch. As it lies in a discrete set, it is constant along that branch throughout the interval.

At D=I, the negative-imaginary eigenvalues of L in the h-step order correspond to eigenvectors ζ_j=exp(2πi r j/n), r=1,…,h. Their positive frequencies are
  ω_r=2 sin(2πr/n)>0.
For each, w_{j+1}/w_j=exp(i(2πr/n−π/2)), whose angle is strictly inside (−π/2,π/2), and is nonzero because n odd. Thus its invariant (11) is
  T_r=2πr−nπ/2,
which takes distinct values for each r.

For the current cyclic Gale eigenvector in (8), the angular increment θ_j from ζ_j to ζ_{j+1} in the h-step order is positively oriented and strictly between 0 and π: consecutive in this order are precisely distance h apart in the counterclockwise Gale-sorted order, and the latter has the half-plane property of §1 of the companion manuscript. The sum of these n increments is exactly 2πh. Indeed every increment is the sum of h consecutive positive elementary Gale angular gaps, and over the h-step cyclic order each gap occurs exactly h times (the start indices run through all n). The w-ratio argument is θ_j−π/2, already strictly inside (−π/2,π/2). Consequently its invariant equals
  T=2πh−nπ/2=T_h.
It is therefore the ordered positive-frequency branch originating at r=h, uniquely identified by this invariant. At D=I this branch has the SMALLEST positive frequency, because 2πh/n=π−π/n and for all 1≤r<h the angle 2πr/n is farther from both endpoints 0,π (distance at least 2π/n). Hence ω_h=2 sin(π/n) is strictly smaller than all the other positive frequencies. Simplicity and no crossings imply that the current ω is likewise the smallest positive frequency of L_D.

Since A_D on l^⊥ is its inverse, the largest singular value of A_D is exactly the reciprocal of that smallest positive frequency. Equations (6) and (8) now give
  κ=1/ω=||A_D||_{op}.                                         (12)
This is the required top-plane assertion. It is valid even when the stationary polytope's individual Gale magnitudes and gaps are initially arbitrary.

### 6. Completion of the Property Z classification

For the current matrix V, equality holds in (5) by weighted tightness and in the angular bound by (12). Thus it attains the universal upper bound obtained from (4)–(5) for every cyclic competitor:
  F(V') ≤ (det D)^{−1/2} √[s(s/d)^d] · ||A_D||_{op} = F(V).
This comparison is over all cyclic inscribed polytopes, not merely those near V, because each may independently be relabeled by its own Gale order and still all its columns have unit length. Therefore every cyclic Property Z polytope is a global maximizer. The independently proved unweighted theorem identifies the unique congruence class as H_d(d+3).

Conversely that global cyclic maximizer DOES satisfy Property Z as defined in the full class, not just in the cyclic class: all its (d+1)-vertex affine minors are nonzero, so a sufficiently small ambient neighborhood retains its cyclic combinatorial type, as explained in §1. Any one-vertex move on the sphere in such a neighborhood is therefore among its cyclic competitors, and cannot increase the volume. This gives exact equivalence, every even d≥2.

The full original global and additional local Problem 1 are now mathematically settled, as well as substantive Problem 2 by the companion proof. The winding proof uses finite real skew-spectrum perturbation, a second-order recurrence and its conserved Wronskian; no numerical or computational assumption. Not machine verified. Independent audit requested.

---

## Dihedral symmetry does not determine the spherical cyclic realization

### Literal original question and answer

Horváth and Lángi, *Maximum volume polytopes inscribed in the unit sphere*, arXiv:1402.6496v3 (2014), Monatshefte für Mathematik 181 (2016), 341–354, §5 Problem 3, PDF p.10 (https://arxiv.org/pdf/1402.6496), ask whether a cyclic d-polytope P with n≥d+3 vertices on the unit sphere and geometric symmetry group Sym(P)=D_n must be congruent to their standard regular trigonometric cyclic polytope C_d(n). The problem as stated imposes no volume maximality, Property Z, isotropy, or Löwner-ellipsoid hypothesis. The preceding text discusses symmetry-only representations and explicitly observes that odd-dimensional cyclic polytopes have a much smaller combinatorial automorphism group. The ordinary full-turn regular model intended in their Remark 5 is
  H_d(n)=conv{ (1/√m)(cos(rθ_i),sin(rθ_i))_{r=1}^m : i=0,…,n−1 },
where d=2m is even and θ_i=2πi/n. The printed half-turn typographical issue is discussed in the companion global volume paper; it is not the basis of the counterexample here.

**Answer:** no, even after using the intended standard model. In fact for every even d≥4 and every n≥d+3 there are noncongruent spherical realizations of the cyclic combinatorial type with the full geometric symmetry group exactly D_n. The construction also shows why symmetry alone cannot force the unit ball to be the Löwner ellipsoid, the inference used in the proof of the source's symmetry-only Theorem 5 for d=4,6. If a volume or Löwner hypothesis had been intended, the counterexamples do not satisfy that stronger hypothesis.

### 1. A family of anisotropic Fourier realizations

Let d=2m≥4 and n≥2m+3. Choose positive real weights w_1,…,w_m summing to 1, not all equal. Define n points of R^d by
  v_i=(√w_r cos(rθ_i), √w_r sin(rθ_i))_{r=1}^m,  θ_i=2πi/n, 0≤i<n,
and P=conv{v_i}.

Every vertex has norm squared Σw_r=1. The first harmonic with w_1>0 makes all n points distinct and the strict convexity of the Euclidean unit ball shows each is an extreme point of their hull. Finite Fourier orthogonality on the n equally spaced angles shows each of the 2m coordinate rows has zero sum, mutually orthogonal to all the others, and squared norm n w_r/2 in its two-dimensional harmonic block. Here no aliasing occurs, since n≥2m+3, so every frequency 1,…,m is strictly below n/2 and all signed frequency residues distinct. Thus P is full-dimensional and its arithmetic vertex centroid is 0.

P is combinatorially cyclic: it is the image of H_d(n) under the invertible diagonal linear map with multiplier √(m w_r) on harmonic block r. The regular trigonometric model H_d(n) is cyclic by a classical elementary projective argument: rotate the common parameter angle if necessary so all representatives belong to (−π,π), set t=tan(θ/2), and multiply each homogeneous column (1,cos θ,sin θ,…,cos mθ,sin mθ) by (1+t²)^m. The resulting entries form a basis of polynomials in t of degrees ≤2m, by the half-angle formulas and linear independence of the trigonometric functions. An invertible row transformation therefore takes these positively rescaled homogeneous columns to ordinary moment-curve columns (1,t,…,t^{2m}). Positive column rescaling and invertible row transformation preserve the zero/positive sign patterns of exposing affine functionals, hence the face lattice. This proves the claimed cyclic type, with no reliance on a spectral or volume conjecture.

### 2. The full geometric symmetry group is exactly D_n

For every such positive weight vector, the orthogonal block rotation by r·2π/n in block r sends v_i to v_{i+1} (cyclic indices). The block reflection changing the sign of each sine coordinate sends v_i to v_{−i}. These transformations generate a geometric D_n subgroup acting faithfully on the n vertices.

To ensure there are no additional symmetries, choose the weights explicitly. Let
  δ=cos(2π/n)−cos(4π/n)>0,
  ε=δ/[2(δ+2)],
  w_1=1−ε,  w_r=ε/(m−1) for 2≤r≤m.
Then every weight is positive, their sum is 1, and w_1≥3/4 while each other weight is ≤1/4 (since δ≤2 and ε≤1/4). In particular they are unequal.

For two vertices whose index difference is k modulo n, their inner product is
  C(k)=Σ_{r=1}^m w_r cos(2πrk/n).
It depends only on k and is even under k↔n−k. For 2≤k≤floor(n/2), monotonicity of cosine on [0,π] gives
  cos(2π/n)−cos(2πk/n)≥δ.
Each remaining harmonic's cosine difference is ≥−2. Therefore
  C(1)−C(k) ≥ (1−ε)δ−2ε = δ−ε(δ+2)=δ/2>0.
Hence the graph joining vertex pairs at the minimum nonzero Euclidean distance (whose squared distance equals 2−2C(k)) is exactly the ordinary n-cycle, with neighbors i and i±1.

Any geometric symmetry of P permutes its vertices and preserves all distances, so acts as an automorphism of this n-cycle. A cycle with n≥3 has exactly the dihedral group D_n as automorphism group: the image of any chosen vertex has n possibilities, and the image of one fixed neighbor has two, forcing all others. The homomorphism from geometric symmetries to vertex permutations is injective because the vertices affinely span R^d. Thus the full geometric symmetry group has at most 2n elements. Combined with the explicit 2n-element subgroup above, it is exactly D_n.

### 3. Noncongruence and the failed Löwner inference

The arithmetic vertex centroid is zero, and the (unnormalized) covariance matrix Σ_i v_i v_i^T of P has eigenvalues n w_r/2, twice for each r. They are not all equal. The regular model H_d(n) has instead the scalar covariance (n/d)I_d. These eigenvalues are preserved under congruences after subtracting the respective vertex centroids (translations disappear, orthogonal transformations conjugate covariance). Thus P is not congruent to H_d(n).

For more geometric context, let B be the Euclidean unit ball. The anisotropic diagonal map T sending H_d(n) to P has multipliers √(m w_r) in the two coordinates of block r. Consequently the ellipsoid T(B) contains P and has volume ratio
  vol(T(B))/vol(B)=det T=∏_{r=1}^m (m w_r)<1,
by strict AM–GM since the weights sum to 1 but are unequal. In particular B is NOT the Löwner ellipsoid of P, despite the full D_n symmetry and the origin being the only common fixed point of that group (each harmonic block has nontrivial rotational action). The group representation has multiple harmonic blocks, so an invariant ellipsoid need not be spherical. This directly isolates the missing implication in the symmetry-based argument of the original Theorem 5. Our counterexample satisfies all symmetry and sphere hypotheses literally, not relying on the unrelated missing factor in the printed trigonometric parametrization.

The local Property Z question for n=d+3 is separate: it is answered positively by the companion weighted-Gale argument, and these anisotropic counterexamples are not Property Z. The within-cyclic maximization and exclusion of cyclic unrestricted maximizers for even d≥4 are likewise answered by the companion paper, not contradicted by this family.

### Prior-art and status

Source is the exact original Problem 3 in arXiv:1402.6496v3 §5, also reproduced in the final published paper and the author-hosted version https://math.bme.hu/~ghorvath/inscribedpoly_ddim_4.pdf. The explicit unequal harmonic weights are elementary, and any earlier occurrence should be credited; targeted current title/Problem 3, symmetry and Löwner-ellipsoid searches found no exact match, and two independent mathematical and primary-scope audits passed; priority remains provisional. This proof does not claim novelty for the regular trigonometric model, Fourier orthogonality, or general symmetry groups of cyclic polytopes. No machine verification performed.
