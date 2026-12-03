# Independent mathematical audit, 3 December 2026

Reviewed exact candidate `clarisse-k2-complete-mathematical-20261203.md`, SHA256
379fa7826bccb6531f3040bdf2112785a9bca45cf27849861956e8148fe85cbf.

**PASS (mathematical audit; not Lean or novelty certification).** Original Clarisse,
arXiv:quant-ph/0512012v1 §II.B p.5, Conjecture II.1 Eq.35–36 asks SN≤k
for I+βρ, all normalized states on C^d⊗C^d and −1≤β≤2(2k²−1).
The manuscript proves the entire k=2 branch in arbitrary dimension, with
rectangular systems also covered by Schmidt decomposition and adding
outside-square product rays. Not the all-k conjecture.

Independent checks:
* F(α)=Σ αx_i/(1+2αx_i) strictly increasing for positive Schmidt spectrum,
  F(1)<1. For d_i=a_i/(1+2αx_i), Σ_{j≠i}M_ij d_j =
  a_i(F−αx_i/(1+2αx_i))≤M_ii d_i. Pair rank-two projectors leave
  nonnegative diagonal residual. α=14 closes directly.
* C=√b diag(√a_i) Π diag(√a_i), Π the Gram of qubit vectors, rank≤2.
  D⊗barD fourth-root twirl preserves precisely multiset {i,l}={j,k},
  giving coherent block baaᵀ and individual offdiag |C_ij|². Bloch
  overlap formula gives these at most bq/2=1. Inactive indices have
  allowed cross threshold≥0 and independent finite mean-zero directions.
* For active r≤9, p-dimensional span p≥4 has p(p+1)/2>r. Nonzero
  symmetric T with v_iᵀTv_i=0 is indefinite (Gram vectors span). Endpoint
  PSD interval in I+tT is bounded on both sides and strictly decreases
  rank; convex decomposition iterates finitely. Exact physical rank≤3
  real correlations translate to Bloch sphere.
* For r≥10, each active tail a_1 a_i>q. Independent azimuth construction
  gives w_i w_j with head correlations saturated. Verify
  2u_i u_j−u_i−u_j+1≤u_i²+u_j²−1≤p(1−p)/q²−r+2.
  Since max_p p(1−p−q)/q²≤(1−q)²/(4q²)<121/16<8,
  tail inequality holds.
* G=D+rrᵀ−11ᵀ equals D−zzᵀ+(Rr−1)(Rr−1)ᵀ/(R²−1) exactly.
  Zero D implies R=√2,r=R,z=0, no singular division. Weighted CS.
* For α∈(1,2], all exact algebra identities in 4a checked directly.
  Clearing the s²/(T(u²+2s)) comparison gives (2−α)
  [8α(7−α)+(3α²−189α+294)u²] whose bracket endpoint lower≥8.
  The α=2 factorization is correct; bracket≤12u²−12u−4<0.
  Sum g=(α−F)/(α−1)=1. For α≥2, h_R decreases in q on its positive
  region. Both exact tangent identities (3),(4) independently expanded,
  and r'/r count budgets hold including zero contribution.
* Identity+positive endpoint => all 0≤β≤14 by convexity; β∈[−1,0]
  follows cited Gurvits–Barnum Frobenius separability ball (trace-one PSD
  has ||ρ||₂≤1). Spectral decomposition handles arbitrary densities.
* W=I_16−2P_Φ4 has nonnegative quadratic form on Schmidt-rank≤2
  vectors by |Tr M|²≤rank(M)||M||_F². Tr W=14, <Φ,WΦ>=−1;
  sharpness for β>14. For density ρΓ with λ<−1/14, Tr[(I+14Pψ)ρΓ]
  =1+14λ<0 gives negative rank≤2 vector and one-copy distillability.

**Equality caution.** Clarisse's text following Eq.36 says λ≤−1/14,
but this cannot be inferred as a one-copy statement. The exact
4×4 Werner state ρ=(I−F/2)/14 (F swap, eigen ±1, Tr F=4) is PSD trace1,
ρΓ=(I−2P_Φ4)/14 has λ_min=−1/14 and is 2-block-positive by the
sharpness bound above. Thus it is one-copy undistillable at equality.
Multi-copy distillability there is unresolved; no claim. Candidate's
strict inequality is correct and dimension-independent sharp as a
one-copy sufficient threshold.

Optional further consequence of the same proof: every pure Schmidt
spectrum other than four equal positive x_i=1/4 permits β slightly >14.
If α=14, add tiny positive b, with q≥max pair. If α<2, the first
comparison in 4a is strict (2−α>0 and bracket>0), so budget<1.
At α≥2, R=√2 equality requires r'=3, all contributing mass1,
q=1/6 and t=2, hence x=1/3 thrice with F(2)=6/7<1, impossible.
For R=√(3/2), r<4 has strict other masses >q/2; r≥4 equality can only
have r=4, mass1, q=1/6 and t=1/2 throughout, precisely four equal x.
The large-r proof has strict slack as q>2/13; continuity of finite
budget functions across cutoff thresholds allows q slightly lower
for every nonuniform-rank4 spectrum. If a previously inactive index
activates, bounds apply to the enlarged subset (or global budget
over all coordinates); if active count reaches10 use large-r proof.
This is a useful potential classification refinement, not needed for
the audited original k2 conclusion. No all-k completion claimed.
