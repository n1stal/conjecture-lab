# Bilyk et al. 2023: every large-power simplex-volume maximizing measure has finite support

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

Companion: [fractional simplex and parallelepiped volume moments and their equality cases](../random-simplex-parallelepiped-volumes/PROOF.md).


## 1. Original exact statement and references

Dmitriy Bilyk, Damir Ferizović, Alexey Glazyrin, Ryan W. Matzke, Josiah Park, Oleksandr Vlasiuk, *Optimal measures for multivariate geometric potentials*, arXiv:2303.14258v1 (24 March 2023), subsequently Indiana Univ. Math. J. 74 (2025), 721–757, DOI 10.1512/IUMJ.2025.74.60289, primary https://arxiv.org/pdf/2303.14258. Section 2.5 p8 lines659–660 and end of Section 7 p20 lines2340–2347 explicitly conjecture that all maximizers of I_{A^s} on S^{d−1} are discrete for every s>2 and 3≤k≤d+1. For k=d+1 this was already known (Corollary 5.4); the general k<d+1 range was left open. They expressly distinguish this question from finding exact maximizing configurations, which may be difficult. We prove finite support of EVERY maximizing Borel probability, stronger than just existence of some discrete maximizer. We do not classify the locations or masses. Their separate two conjectures for 0<s<2 are not proved here (Spin's separate solution).

Earlier Bilyk et al., *Potential theory with multivariate kernels*, arXiv:2104.03410 (2021), Math. Z. 301 (2022), 2907–2935, https://arxiv.org/pdf/2104.03410, Theorem 4.9 gives related necessary conditional definiteness on support by second variation; we independently derive exactly the needed local statement in §3 below. Related two-point Björck support results and Bilyk et al. *Energy on spheres and discreteness of minimizing measures*, JFA 280 (2021), concern different two-point kernels (e.g. p-frame). Modern Bilyk et al. 2024 three-point optimizers paper concerns frame/packing kernels, not this general simplex-volume statement. Exact title, authors, s>2, discrete/finite support, all registries (Conjectures.io, Hexagon, Palomar, TrureTuring and general web/arXiv searches through Dec9) found no full result for the stated conjecture. Priority provisional.

## 2. Theorem and notation

For d≥2, integer 3≤k≤d+1, and real s>2, let S=S^{d−1} be the unit sphere of R^d. For x_1,...,x_k∈S define A_k(x_1,...,x_k) to be the ordinary (k−1)-dimensional volume of their convex hull, zero if affinely dependent. Set

  I(μ)=∫_{S^k} A_k(x_1,...,x_k)^s dμ(x_1)...dμ(x_k),

for a Borel probability μ of S. Then every maximizing μ has finite support. In particular μ is a finite convex combination of point masses.

Existence follows from weak compactness of probabilities on the compact sphere and continuity of the energy. The latter holds since A_k is continuous (Gram determinant of differences and factorial normalization); bounded continuous integrands are continuous against weakly convergent product probabilities by Stone–Weierstrass on S^k or standard product weak convergence. The maximum is strictly positive: choose k affinely independent points of the sphere, possible when k≤d+1, and put equal masses on them; the distinct ordered tuples have strictly positive volume and probability. Consequently a maximizing μ has I(μ)>0.

Fix a maximizer μ. Its closed support E=supp μ is compact and carries full μ mass. Indeed the complement of the support is a union of open μ-null neighborhoods and has a countable subcover in the compact metrizable sphere. Positivity of I implies the affine span of E has dimension at least k−1; otherwise every tuple in E^k is affinely dependent and the energy is zero.

## 3. Second-variation conditional negative definiteness on the actual support

Define the continuous symmetric nonnegative two-variable kernel

  K(x,y)=∫_{S^{k−2}} A_k(x,y,z_1,...,z_{k−2})^s dμ(z_1)...dμ(z_{k−2}).

The function is also defined for ambient x∈R^d by the same exterior volume formula, although only sphere values are needed for the second variation. Since two equal vertices make volume zero, K(x,x)=0. On the sphere it has the uniform bound

  0≤K(x,y)≤C_0 |x−y|^s,       C_0=[2^(k−2)/(k−1)!]^s.          (1)

This follows by taking y as base point and bounding the exterior norm of the k−1 edge vectors by their product of lengths, every anchor difference z_i−y having length ≤2.

**Claim:** K is conditionally negative semidefinite on E: for any finite list x_1,...,x_m∈E and real c_1,...,c_m with Σ c_i=0,

  Σ_{i,j} c_i c_j K(x_i,x_j)≤0.                                 (2)

To justify the variation even when μ has no atoms, for each ε>0 let ν_{i,ε} be μ restricted to the relatively open sphere ball of radius ε around x_i, then normalized to mass one. Its denominator is strictly positive since x_i∈E. Put η_ε=Σ_i c_i ν_{i,ε}. It is a real finite signed measure, mass zero, and has a bounded density f_ε with respect to μ (a finite linear combination of normalized indicators). Consequently μ+tη_ε=(1+t f_ε)μ is a probability for both signs of t in a neighborhood of zero; e.g. take |t|<1/(1+||f_ε||∞).

By maximality, t↦I(μ+tη_ε) has a local maximum at 0. Its literal expansion is a degree-k polynomial in t by multilinearity of bounded integrals against finite signed measures, and symmetry of the volume kernel gives second derivative at zero

  k(k−1)∫_{S²} K(x,y) dη_ε(x)dη_ε(y).

It is nonpositive. Expanding η_ε gives Σ c_i c_j∫K dν_{i,ε}dν_{j,ε}≤0. By uniform continuity on the compact S², each latter integral tends to K(x_i,x_j) as ε→0 (support contained in those ε-balls), proving (2). No assumption of positivity for arbitrary signed Dirac perturbations is used.

## 4. A CND Gram estimate flattens derivatives at any accumulation point

Fix p∈E. For x,y∈E define

  B_p(x,y)=[K(x,p)+K(y,p)−K(x,y)]/2.

This is positive semidefinite as a kernel: take any finite list x_i∈E and real coefficients a_i, append p with coefficient −Σ a_i in (2); expanding and using K(p,p)=0 gives −2Σ a_i a_j B_p(x_i,x_j)≤0. This works even if p coincides with one of the list points. In particular B_p(x,x)=K(x,p), and the 2×2 PSD condition gives

  |B_p(x,y)|≤√(K(x,p) K(y,p)).

Thus for all x,y∈E,

  |K(x,y)−K(p,y)| ≤ K(x,p)+2√(K(x,p)K(y,p)).                  (3)

This elementary estimate does not require a separate Hilbert embedding theorem.

Assume for contradiction that E is infinite. Compactness gives a point p∈E and a sequence x_n∈E distinct from p with x_n→p. Set h_n=|x_n−p|>0 and v_n=(x_n−p)/h_n. Pass to a subsequence so v_n→v, |v|=1 by compactness of the unit sphere. The same subsequence is retained throughout. For each FIXED y∈E, (1) and (3) show

  |K(x_n,y)−K(p,y)|/h_n
    ≤ C_0 h_n^(s−1)+2√(C_0 K(y,p)) h_n^(s/2−1) → 0,          (4)

because s>2. We will show ambient differentiability of K in x immediately below. Hence the left signed difference quotient tends to D_v K(p,y) by the Fréchet derivative and v_n→v. In particular

  D_v K(p,y)=0 for every y∈E.                                 (5)

These are exact equalities for each y, not uniform asymptotic estimates in y. They therefore also hold for each chosen y=x_n in the same subsequence.

## 5. Derivative formula for genuine simplex volumes

Write r=k−2≥1 and c=(k−1)!^{−1}>0. For y∈S and Z=(z_1,...,z_r)∈S^r, define the actual linear map into the ordinary real exterior space with its Euclidean Gram norm

  L_{y,Z}(u)=u∧(z_1−y)∧...∧(z_r−y) ∈ ∧^{k−1}R^d.

It depends continuously on y,Z and has operator norm ≤2^r. The geometric volume identity is literally

  A_k(x,y,Z)=c ||L_{y,Z}(x−y)||.

The function w↦||w||^s on Euclidean space is continuously Fréchet differentiable for s>2, with derivative at w in direction u equal to s||w||^{s−2}⟨w,u⟩, including zero value at w=0. (Differentiate away from zero; at zero the difference divided by ||w|| is ||w||^{s−1}→0 and the derivative norm is s||w||^{s−1}→0.) Therefore, for any ambient x and vector v,

  D_v K(x,y)=s c^s∫ ||L_{y,Z}(x−y)||^{s−2}
             ⟨L_{y,Z}(x−y),L_{y,Z}(v)⟩ dμ^{⊗r}(Z).          (6)

To justify differentiating under the integral, fix x in a compact ambient ball. All inner derivatives are jointly continuous in x,y,Z and uniformly bounded there by s c^s (2^r |x−y|)^{s−1} 2^r ||v||. The uniform continuity on the compact product shows that the first-order remainder divided by ||increment|| tends uniformly to zero, using the line-segment fundamental theorem of calculus. Thus K really is Fréchet differentiable, with formula (6) and continuous derivative; alternatively dominated convergence of difference quotients and derivative continuity suffice. No singularity from degenerate simplices because s>2.

## 6. Derivative contradiction using the same accumulating points and actual anchors

In (6) take x=p, y=x_n, the fixed direction v, and use p−x_n=−h_n v_n. Exact homogeneity gives

  D_v K(p,x_n)/h_n^(s−1)
    =−s c^s∫ ||L_{x_n,Z}(v_n)||^{s−2}
               ⟨L_{x_n,Z}(v_n),L_{x_n,Z}(v)⟩ dμ^{⊗r}(Z).

Since y=x_n→p and v_n→v, the integrand tends pointwise (including possible zero wedges) to ||L_{p,Z}(v)||^s. Its magnitude is bounded by (2^r)^s because both v_n and v are unit, using s>2 and Cauchy–Schwarz. Dominated convergence gives

  lim_n D_v K(p,x_n)/h_n^(s−1)
    =−s c^s∫ ||v∧(z_1−p)∧...∧(z_r−p)||^s dμ^{⊗r}(Z).       (7)

The integral is strictly positive. To see this, let W=span{z−p:z∈E}. Since p∈E and the affine span dimension is at least k−1, dim W≥k−1=r+1. Every v_n lies in W, so v lies in W (finite-dimensional subspaces are closed), and v≠0. In the quotient W/span(v), of dimension at least r, the images of the support differences z−p span it. There therefore exist z_1,...,z_r∈E whose quotient images are linearly independent. Equivalently v,z_1−p,...,z_r−p are linearly independent in R^d, so their exterior norm is strictly positive. The same exterior norm remains bounded below by a positive constant on sufficiently small relatively open neighborhoods of those z_i in S, by continuity. Each neighborhood has positive μ mass because z_i∈E. Their product has positive μ^{⊗r} mass, proving strict positivity of the integral.

By (5), however, every term on the left of (7) is zero. This contradicts the strictly negative right side. Thus E has no accumulation point. A compact set in a finite-dimensional Euclidean space with no accumulation point is finite (Bolzano–Weierstrass). Since E carries full μ mass, μ is supported on finitely many points, as required.

The argument applies to every maximizing μ, every dimension d, every 3≤k≤d+1, every real s>2, including nonintegral s, arbitrary singular measures, degenerate anchor tuples, and possible low-dimensional support (only positive-energy affine dimension≥k−1 is needed). It fully answers the original discreteness conjecture, without an artificial cardinality cutoff or numerical claim. The earlier known full-dimensional simplex case is credited.
