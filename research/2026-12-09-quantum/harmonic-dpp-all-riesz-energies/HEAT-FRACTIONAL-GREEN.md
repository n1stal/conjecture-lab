# Sphere harmonic DPP optimality for intrinsic heat-kernel and fractional Green pair potentials

**Research supplement · 9 December 2026.** Companion to [the polished manuscript](MANUSCRIPT.md); two independent internal mathematical reviews passed. The result is restricted to spheres, not asymmetric Jacobi heat or fractional Green kernels. Native Lean verification is pending. 

**Theorem.** At every harmonic prefix rank n=q_L on the unit S^d, d≥1, the harmonic projection DPP uniquely minimizes the expected ordered-pair energy for the actual normalized heat kernel H_t(x,y) at every t>0, among invariant projection covariance kernels. This heat claim also holds among invariant positive contractions of trace n with possibly random cardinality. At fixed projection rank, it uniquely minimizes every fractional Green energy G_γ(x,y), γ>0, where G_γ is the zero-mean integral kernel of the positive Laplace–Beltrami inverse power Δ^{−γ} on the orthogonal complement of constants. All these fractional Green expected energies are finite. The d=1 convention is the full distance-invariant cosine covariance kernels; d≥2 is the original sphere class.

## Proof of heat comparison

Use normalized invariant surface measure. Write z=<x,y>, w=(1+z)/2, h_j=dim degree-j spherical harmonics and p_j the normalized zonal Gegenbauer polynomial with p_j(1)=1 (cosine polynomial for d=1). The main manuscript proves
∫ w^m K_f² dν ≤ ∫ w^m K_H² dν  for m=0,1,...,
strict for all m≥1 if f≠H is a projection, and all m≥0 if f≠H is a nonprojection contraction of matching trace. Recall the actual pair intensity is n²−K_f².

The actual radial heat kernel is
H_t^{(d)}(z)=Σ_{i≥0} h_i^{(d)} e^{−i(i+d−1)t} p_i^{(d)}(z).
This follows from the spectral theorem for the compact sphere Laplacian. It is positive everywhere on the sphere for t>0 by the usual heat maximum principle for connected compact manifolds (e.g. the cited Anderson et al. 2023, §2.7 Thm.2.21, and Nowak–Sjögren–Szarek, arXiv:1802.09385, sharp positive spherical heat bounds). The normalized heat kernel integrates to1 against ν.

For d≥2 the elementary normalized Gegenbauer derivative identity is
(p_i^{(d)})'(z)=i(i+d−1)/d · p_{i−1}^{(d+2)}(z)       (i≥1).
It follows from differentiating C_i^λ (derivative 2λ C_{i−1}^{λ+1}) and their binomial values at1, or from the Jacobi derivative identity. The dimension formula gives
h_i^{(d)} i(i+d−1)/d = (d+1) h_{i−1}^{(d+2)}.
Indeed h_i^{(d)}=(2i+d−1)/(d−1)·binom(i+d−2,i), while h_{i−1}^{(d+2)}=(2i+d−1)/(d+1)·binom(i+d−1,i−1). Also i(i+d−1)=(i−1)(i+d)+d. Consequently termwise differentiation yields the exact dimension recurrence
(d/dz)H_t^{(d)}(z) = (d+1)e^{−dt} H_t^{(d+2)}(z).     (A)
For d=1 the same formula follows directly from T_i'(z)=i U_{i−1}(z) for the Chebyshev cosine T_i and second-kind U_i, h_i^{(1)}=2 for i≥1, h_{i−1}^{(3)}=i², p_{i−1}^{(3)}=U_{i−1}/i. This dimension recurrence is classical (see related Yu–Zhao heat kernel recurrence literature); the application here uses the already proved new moment ordering.

All termwise operations are rigorous even for complex z on any compact disk. The zonal recurrence p_{i+1}=(z p_i−b_i p_{i−1})/a_i, with a_i≥1/2 and b_i≤1/2, gives |p_i(z)|≤(2R+2)^i on |z|≤R for R≥1 by induction. The h_i grow polynomially at fixed d. Thus the e^{-i(i+d−1)t} series converges absolutely locally uniformly on the complex plane for every t>0, defining an entire function of z. Its derivatives can be taken termwise. Repeated (A) shows that each z derivative of order m at z=−1 is a strictly positive scalar multiple of H_t^{(d+2m)}(−1)>0. Therefore its Taylor series in w=(1+z)/2 has strictly positive coefficients:
H_t^{(d)}(z)=Σ_{m≥0} a_m(t) w^m,  a_m(t)>0.
This converges on the whole physical interval [−1,1]. By the main moment theorem and nonnegative series integration,
∫ H_t(z) [n²−K_f²] dν ≥ ∫ H_t(z) [n²−K_H²] dν,
strict for every f≠H. It is finite because H_t is smooth positive and integrates to1, with pair bracket bounded by n². This applies to fixed trace as well as deterministic rank. 

## Fractional Green consequence

For every γ>0 define the radial kernel in L¹(ν)
G_γ(z)=(1/Γ(γ))∫_0^∞ t^{γ−1}[H_t^{(d)}(z)−1] dt.     (B)
This is the actual zero-mean fractional inverse kernel, not a chordal surrogate: orthogonality and Fubini show its i-th zonal Fourier multiplier is λ_i^{−γ} for λ_i=i(i+d−1)>0 and zero on constants, by the Gamma integral. In detail, for fixed y, ∫ H_t(z)p_i(z)dν=e^{−λ_i t}, and ∫ p_i dν=0 for i≥1. Invariance and the addition decomposition then identify the integral operator with Δ^{−γ} on mean-zero L². The extension from polynomials to L² is legitimate: its invariant L¹ kernel is bounded as an integral operator by the Schur test, since both row and column absolute integral equal the radial L¹ norm.

Absolute L¹ convergence of (B) follows by ∫|H_t−1|dν≤2 for 0<t≤1 (heat positivity and mass1), and by uniform O(e^{−dt}) for t≥1 (use |p_i|≤1, polynomial h_i and spectral gap d: sum h_i e^{−λ_i t}≤e^{−dt}Σ_{i≥1}h_i e^{−(λ_i−d)}). Therefore weighted t integral of absolute L¹ norm finite for every γ>0. This proves Fubini and avoids any potentially divergent pointwise zonal spectral expansion. The equal-rank projected pair brackets are bounded by n² and integrate to n²−n, so
E_{G_γ}(f)−E_{G_γ}(H)
= 1/Γ(γ) ∫_0^∞ t^{γ−1} [E_{H_t}(f)−E_{H_t}(H)] dt,
where the −1 constant contribution cancels exactly for every t because deterministic projection rank is the same. Absolute integrability follows by the same L¹ bounds, or cancellation at large t. The integrand is strictly positive for t>0 if f≠H. Thus every γ>0 gives finite strict energy minimization. For γ=1 this is the ordinary Green potential already covered by the main all-CROSS theorem.

**Caveat.** The sphere theorem uses η=1/2 in the lazy spectral comparison, so w=0 is the physical endpoint z=−1. Asymmetric Jacobi spaces use η=1/4 in our current proof; w=0 there would be z=−3, and positivity of heat derivatives on the actual interval alone is insufficient for positive expansion at that exterior point. We make no asymmetric Jacobi heat/fractional inverse claim; the main Green proof at γ=1 uses a separate rigorous radial expression and does cover all compact connected two-point homogeneous spaces. This is an optional same-paper strengthening only.


The classical heat derivative recurrence is credited to Yu–Zhao, [arXiv:1807.05708](https://arxiv.org/pdf/1807.05708), Theorem 1.1(1), Eq. 1.6; the probability normalization yields the factor d+1 in (A). Two independent internal reviews checked the recurrence, entire expansion, strictness and the actual L¹ fractional kernel.
