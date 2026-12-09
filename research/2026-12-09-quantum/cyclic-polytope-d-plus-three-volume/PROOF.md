# Sharp cyclic volume with d+3 spherical vertices, and the unrestricted extremum

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Statement and original questions

For every even integer d=2m≥2, set n=d+3. Among all convex d-dimensional polytopes with exactly n vertices on the unit sphere S^{d−1} that are combinatorially equivalent to the ordinary cyclic d-polytope, the largest d-volume is
  V_cyc(d,n) = [√n (n/d)^{d/2}]/[2 d! sin(π/n)].
It is attained exactly, up to orthogonal transformations and vertex relabeling, by the standard regular trigonometric moment-curve polytope
  H_d(n)=conv{ sqrt(2/d) (cos(2πri/n), sin(2πri/n))_{r=1}^m : i=0,…,n−1 }.
For every even d≥4, this sharp cyclic volume is strictly less than the volume of a polytope in the same sphere with d+3 vertices. Consequently no unrestricted maximum-volume d-polytope with d+3 sphere vertices is cyclic. By Horváth–Lángi's existing characterization of the noncyclic case, the unrestricted maximum and all equality cases are the convex hulls of three regular simplices in pairwise orthogonal complementary linear subspaces, with dimensions as balanced as possible (floor/ceil d/3). In d=2 every convex polygon is cyclic; the unrestricted maximum is the regular pentagon, so the noncyclic assertion must exclude this trivial dimension.

These settle the maximal-volume classification asked in Problem 1 and all substantive remaining dimensions of Problem 2 in Ákos G. Horváth and Zsolt Lángi, *Maximum volume polytopes inscribed in the unit sphere*, arXiv:1402.6496v3 (2014), Monatshefte für Mathematik 181 (2016), 341–354, DOI 10.1007/s00605-016-0949-2, §5 (PDF pp.9–10), https://arxiv.org/pdf/1402.6496. Problem 1 also separately asks whether every cyclic polytope satisfying their local coordinate-extremality condition Property Z is congruent to the regular trigonometric polytope. The present proof solves the global maximum question (including the explicitly highlighted d=4 case), not that additional local-stationarity question.

Notation issue: the arXiv PDF's Remark 5 (also author-hosted preprint's Remark 3) prints iπ/n instead of 2πi/n as first frequency, with the same missing factor throughout. As printed, it gives only half a turn and cannot have the claimed D_n symmetry (already in d=2). The conventional regular full-turn trigonometric cyclic model H_d(n) above is the intended one, consistent with the source's numerical volume for C_4(7), symmetry, and regular pentagon cases. We prove the exact full global volume theorem, not a counterexample exploiting this typographical issue.

Contemporary evidence of the remaining open scope: Csaba Medgyes, *Inscribed 4-polytopes of maximal volume with seven and eight vertices*, arXiv:2610.26886 (12 October 2026), https://arxiv.org/pdf/2610.26886, Theorem 4.1 gives only the exact SOS upper bound 2/5 for cyclic 4-polytopes with seven vertices; Remark 4.4 explicitly does not claim sharpness (numerical candidate about 0.3891) and says Problem 2 remains open for even d≥6. Corollaries 4.2–4.3 settle only d=4 unrestricted. The present formula gives the sharp d=4 value, and settles the all-even-dimensional problem by a purely analytic proof. Medgyes's later arXiv:2611.14674 (November 2026) addresses d=4,n=10 and refers to d=4,n=7 prior, not arbitrary even d. Hoehner–Ledford arXiv:2608.04392v2 concerns nine vertices in dimension three and notes the cyclic case in higher even dimensions was open. The 2026 result on projective inscribability of few-facet polytopes is a distinct realizability question, not a volume bound.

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

Therefore for every even d≥4 the explicit P has strictly greater volume than every cyclic competitor. Any unrestricted maximizer is noncyclic, answering Problem 2 in every substantive dimension, including the ranges d≥6 explicitly open in October 2026. Existence of an unrestricted maximizer follows by compactness of the n-tuple sphere product and continuity of convex-hull volume. It has full affine dimension (positive feasible volumes exist), and all n points are distinct: otherwise add a new distinct sphere point in place of a duplicate; strict convexity of the sphere ensures it lies outside the existing hull and its addition strictly increases volume for a full-dimensional hull. Every global maximizer satisfies the source's Property Z by definition (a single vertex movement cannot improve it). Horváth–Lángi Theorem 3 now applies and forces it to be the join of three centered regular simplices in mutually orthogonal linear subspaces. Among these joins, (4) is maximal exactly when the three dimensions differ by at most 1: the log of each squared factor is (r+1)log(r+1)−r log r, whose second derivative is −1/[r(r+1)]<0; transferring one unit from a dimension exceeding another by ≥2 strictly increases the sum by decreasing successive slopes. Therefore the exact unrestricted maximum is (4)/d!, with its full equality classification up to orthogonal transformations and permutation of the factors. The odd-dimensional case was already proved by Horváth–Lángi, and the d=2 case is the regular pentagon. No novelty is claimed for the earlier noncyclic classification, only for excluding all cyclic maximizers and computing their exact sharp value.

## Prior-art and verification statement

Current targeted searches of the exact title and arXiv identifier, Problem 1/2, Horváth–Lángi + cyclic + Fourier/Gale, 2026 papers and author lists, indexed Conjectures.io/Palomar/Delphi/LTS/Hexagon/TrureTuring/ProofAtlas/aiXiv and the December LAIF arXiv:2612.01141v1 PDF (no source ID or Horváth hit) reveal no previous full all-even-dimensional answer. The direct recent Medgyes primary citation is affirmative evidence of the remaining open scope in October 2026, and his November follow-up remains confined to four dimensions. The broad 2026 mathematical exploration at scale concerns the Fejes Tóth original three-dimensional problem, not the cyclic d+3 question. Priority remains provisional. The argument uses standard neighborliness, Gale transform/complementary minors, finite Fourier diagonalization, AM–GM, and known Horváth–Lángi noncyclic classification; no claim that these individual tools are new. The proof is mathematical, not yet machine-verified. Two independent mathematical and primary-scope audits passed.