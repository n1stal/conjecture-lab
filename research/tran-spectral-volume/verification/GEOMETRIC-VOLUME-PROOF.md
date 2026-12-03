# Simpler direct simplex proof of the exact volume asymptotics

This replaces the exponential/probability argument in Sections 3–4 of the independently audited mathematical candidate e24ea80d… by a finite-dimensional affine-volume argument. The witness stability and deterministic AS criterion in Sections 1–2 are unchanged.

Let the sorted spectrum have unnormalized gaps g_j (1≤j<D), minimum b, trace t=Σj g_j+D b. The notation m,n,D,p,q,α,h_j,B,L,M is as in the main theorem. Set
  r_j=j+D h_j/m >0 for 1≤j<D,
  Z_D=∏_{j<D} j/r_j.
For any x, let z_j=j g_j, z_D=D b. The affine gap map x→z identifies the trace-one sorted nonnegative simplex with the standard simplex; normalized volumes are preserved.

The triangular linear transform
  w_j=r_j g_j = (r_j/j) z_j  (j<D),
  w_D=D(b-B)=z_D-Σ_{j<D}(D h_j/(m j)) z_j
has sum w_i=sum z_i=t. Its determinant on the trace-one affine hyperplane is ∏_{j<D} r_j/j: use z_1,...,z_{D-1} as affine coordinates; the last coordinate is determined by sum one. Consequently the inverse image of the standard w-simplex has volume relative to the standard z-simplex exactly Z_D. It may contain b<0; this is a harmless untruncated outer region. Every APPT spectrum lies in that inverse image by b≥B, so V_APPT≤Z_D.

Fix m and let D→∞. In the w-simplex, define a good region by:
- each of the finitely many noncentral coordinates (all j<q, all D-p<j<D, and j=D) satisfies w_j≤D^{-3/4};
- w_D≥K_m D^{-3/2}, where K_m will be a fixed positive constant below.

The number of noncentral coordinates is p+q−1=m²−1. For a uniform simplex point, the relative volume of {w_j≥s} is (1-s)^(D−1) for 0≤s≤1, by the affine bijection w=s e_j+(1-s)y from the simplex. Thus the complement of the upper bounds has relative volume at most (m²−1)(1−D^{-3/4})^(D−1)→0. The lower-bound failure {w_D<K_m D^{-3/2}} has relative volume ≤(D−1)K_m D^{-3/2}→0, by Bernoulli's inequality. Hence the good region occupies 1−o(1) of the w-simplex.

Check deterministic sufficiency on this good region for sufficiently large D depending only on m. The central sum of w is at least 1−(m²−1)D^{-3/4}≥1/2, so
  L=Σ_{q≤j≤D-p} w_j/r_j ≥ 1/[2(1+α)D] = 1/[(m+1)D].
Every noncentral weighted gap in M has coefficient j/r_j or (D−j)/r_j, at most 2m/D for D/m=n≥2 (top exactly 1/(1+D/m), bottom 1/(D/m−1)). Thus
  M≤2m(m²−2)D^{-7/4}≤2m³ D^{-7/4}.
Since B≥αL−M, we have B>0 for sufficiently large D. The correction in (8) satisfies
  8m² M²/L ≤ 32 m^8(m+1) D^{-5/2}.
Choose K_m=32 m^8(m+1). The good region imposes b−B=w_D/D≥K_m D^{-5/2}, so b≥0 and criterion (8) guarantees actual AS. Hence V_AS≥Z_D (1−o(1)). Together with AS⊂APPT and V_APPT≤Z_D this proves both V_AS/Z_D→1 and V_APPT/Z_D→1.

Finally CAS maps to another simplex by the same triangular transform with every h_j=q (so b≥α Σg), and its exact volume is ∏ j/(j+αD). Comparing finite factors cancels the central block and yields Z_D/V_CAS→q^q p^p/(q!p!), as before.

This geometric proof uses only a linear gap map, a diagonal affine-volume scaling, a one-coordinate simplex homothety, and finite union bounds. It avoids all stochastic exponential integration, change-of-density and Chebyshev machinery. The sharper O(1/D) error still follows from QUANTITATIVE-COROLLARY.md's moment proof, but is not needed for the exact limit.

For Lean formalization, one may identify trace-one affine spectra with coordinates 0,...,D−2 of a vector, completing the last coordinate by 1−Σ. The standard simplex is then {u_i≥0, Σu_i≤1} in ℝ^(D−1), with ordinary Lebesgue measure (the constant factor √D of induced Euclidean slice measure cancels). Both z and w simplex maps have explicit diagonal linear parts in these affine coordinates. When selecting the last coordinate's upper/lower event, use the same homothety in full barycentric coordinates and represent it as u↦(1−s)u for w_D≥s. Thus every needed volume comparison is a direct scaling of a full-dimensional measurable simplex.

## Fixed-cutoff variant avoiding even real powers

For an entirely elementary epsilon argument, fix any real c>0. On the w-simplex require each of the m²−1 noncentral coordinates w_j ≤ c/D, and w_D ≥ K_m c²/D², with the same K_m=32m^8(m+1). For D sufficiently large (depending on m,c), c/D≤1, K_m c²/D²≤1, the central sum is ≥1/2, hence
  L≥1/[(m+1)D],  M≤2m³ c/D²,  B≥αL−M>0.
The correction is at most K_m c²/D³, exactly covered by slack w_D/D. Thus the good region lies in AS.

For D≥2 and 0≤c/D<1, the upper-tail failure probability for one coordinate is
  (1−c/D)^(D−1) ≤ 1/[1+(D−1)c/D] ≤1/(1+c/2).
The first inequality follows from (1−x)^−1≥1+x and Bernoulli's inequality, then inversion; endpoint x=1 is trivial. The lower-tail failure for w_D is ≤(D−1)K_m c²/D²≤K_m c²/D. Therefore
  1 − (m²−1)/(1+c/2) − K_m c²/D ≤ V_AS/Z_D ≤ V_APPT/Z_D ≤ 1
for all sufficiently large D. Given ε>0, first choose c sufficiently large and then D sufficiently large. This proves the exact limit using only rational arithmetic, natural powers and simplex affine volume. It is well suited to a short strict formal endpoint with no special-function machinery.
