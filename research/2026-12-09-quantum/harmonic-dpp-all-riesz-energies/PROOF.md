# Harmonic determinantal ensembles minimize every finite Riesz energy among isotropic projection kernels

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## 1. Exact original scope and priority

Carlos Beltrán, Jordi Marzo, Joaquim Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes in high dimensional spheres*, arXiv:1511.02535v2 (2015 preprint, revised July 19, 2016), Journal of Complexity 37 (2016), 76–109, DOI 10.1016/j.jco.2016.08.001. https://arxiv.org/pdf/1511.02535v2, p.14 Conjecture 1 lines1329–1335, in §2.2. It predicts that the harmonic kernel minimizes expected Riesz s-energy for all s≥0 among other isotropic kernels producing exactly n=π_L points on S^d (n is the dimension of spherical harmonics of degrees 0 through L). The convention at s=0 is logarithmic (Corollary1, p.3 lines164–189); for s>0 the ordered-pair energy is sum_{i≠j}|x_i−x_j|^(−s). §2.2, pp.12–13 lines1183–1248, explicitly restricts to isotropic projection kernels, since the number of points is deterministic. Thus the admissible kernels are finite sums of complete spherical harmonic degree projection kernels, as their equations (13)–(15) say. This is NOT the larger class of isotropic *point processes* with non-isotropic covariance kernels up to gauge (e.g. spherical ensembles), or processes of random cardinality. We prove precisely their full original conjecture, all d≥2, L and s, with strict inequality if the energy is finite and the kernel differs; also d=1 as the natural cosine version. For nontrivial n the expectations are infinite for s≥d+2, so “optimal” beyond this range is only weak extended-real comparison.

The source Theorem7 proves the case s=2,d≥3 using an explicit Gegenbauer integral and coefficient inequality. They describe inability to obtain simple expressions for other s (p.13 lines1290–1295). Their known theorem is credited; no new claim for that case. The new proof deals with all s through a birth-death heat-flow cumulative-volume comparison. Author/title/conjecture searches, MathDB (listing remains open), and current exact-title registry searches found no direct proof for all s; 2024 Borda/Grabner/Matzke paper arXiv:2308.06216 extends expected-energy formulas for negative s and does not settle this projection-kernel optimality. Their 2026 arXiv:2609.27708 considers optimal-order discrepancy configurations, not this exact finite expected-energy conjecture. Novelty provisional, as always. Related classical Gegenbauer recurrence, harmonic dimension and addition formula, DPP formula are primary known ingredients.

## 2. General heat-content rearrangement on a birth-death chain

Let c_i>0, i≥0, be nondecreasing, and define c_{−1}=0, h_i=c_{i−1}+c_i. Assume additionally h_i nondecreasing (automatic here), so q_l=Σ_{i=0}^l h_i diverges. Let α_i=c_i/h_i≥1/2, β_i=c_{i−1}/h_i≤1/2, with β_0=0. On the nonnegative integers define the Markov operator J by (Jf)_i=α_i f_{i+1}+β_i f_{i−1} (missing f_{−1} coefficient zero). Put T_t=exp[t(J−I)], t≥0. Equip sequences with the weighted measure h_i. Detailed balance h_iα_i=c_i=h_{i+1}β_{i+1} gives invariance of the weight measure for J; consequently J is a contraction on ℓ¹(h), and Jensen gives contraction on ℓ²(h). On ℓ∞ it is a Markov contraction. T_t=e^(−t)Σ_{k≥0} t^k J^k/k! is positive, preserves constants and the ℓ¹ mass of nonnegative sequences, contracts these spaces, and differentiates with derivative (J−I)T_t in ℓ¹. It is self-adjoint on ℓ²(h). Every entry of T_t1_A is strictly positive for t>0 and nonempty A by a finite path in the irreducible chain; no appeal to a nontrivial existence theorem is required.

**Theorem.** If A is a finite set of doses/indices with Σ_{i∈A}h_i=q_L, and P={0,…,L}, then
⟨1_A,T_t1_A⟩_h ≤ ⟨1_P,T_t1_P⟩_h      for all t≥0.
If c_i strictly increasing and A≠P, inequality is strict for all sufficiently small positive t.

### 2.1. Cumulative top-mass variables

Put f(t)=T_t1_A, 0≤f_i≤1 and Σh_i f_i=q_L. For real v≥0 define
F(t,v)=sup{Σ_i h_i p_i f_i(t): 0≤p_i≤1, Σ_i h_i p_i≤v}.
This is the integral of the largest f-values on mass v, with fractional selection of the final atom allowed. For t>0 the maximum is attained and one may assume Σ h_i p_i=v. In detail the feasible set is compact in the countable product topology because the weighted mass condition is closed (all finite partial sums ≤v); the objective is continuous because f∈ℓ¹(h) and p∈[0,1]^N. Strict positivity and infinite total weight imply any maximizer fills mass v. A maximizer is threshold-sorted: if f_i>f_j, p_i<1 and p_j>0, transferring the minimum of their available weighted masses strictly increases the objective, contradiction. For a threshold s>0 let S_s={i:f_i>s}, finite because h mass finite. It follows from sortedness that if |S_s|_h≥v then all positively selected mass is inside S_s, whereas if |S_s|_h≤v then every atom of S_s is fully selected. To justify this at a tie value, S_s excludes all entries equal to s, which are strictly smaller than entries within S_s; the same exchange applies. Thus for every threshold s
Σ_{i∈S_s}h_i p_i=min(v,|S_s|_h).
By layer cake F(t,v)=∫_0^1 min(v,|S_s|_h) ds. The same formula holds at t=0 directly or by filling zeros.

Write F_l(t)=F(t,q_l), F_{−1}=0. All F_l are Lipschitz with a common constant 2q_L because |F(t',v)−F(t,v)|≤||f(t')−f(t)||_{ℓ¹(h)} and derivative norm ≤2q_L. At each t>0 the upper right derivative of F_l is ≤ the maximum of Σ h_i p_i ((J−I)f)_i over maximizers p at t. Indeed take maximizing p at time t+δ, extract product-convergent subsequence as δ↓0; uniform ℓ¹ differentiability makes derivative pairings converge and the limit p a maximizer at t. More explicitly F(t+δ,v)−F(t,v)≤⟨p_{t+δ},f(t+δ)−f(t)⟩; compactness, continuity and Lipschitzness enforce maximality at t. This argument works for any sequence approaching the upper derivative, with a subsequence. In particular the bound holds at a.e. derivative times.

### 2.2. Exact aligned-volume flux inequality

Fix l and any maximizer p at time t>0 for v=q_l. For a threshold set S=S_s, denote its weight by w=Σ_{i∈S}h_i. The desired estimate for this indicator is
Σ_i h_i p_i ((J−I)1_S)_i
≤ c_l [ (min(w,q_{l+1})−min(w,q_l))/h_{l+1}
       −(min(w,q_l)−min(w,q_{l−1}))/h_l ],       (1)
where q_{−1}=0.

By detailed balance the left is a sum over edges crossing S:
Σ_i c_i(p_i−p_{i+1})(1_S(i+1)−1_S(i)).
If w≥q_l, sortedness gives p vanishing off S, so each term is nonpositive; if w≤q_l, p=1 on S, again each term is nonpositive. At equality of weights both descriptions apply. Thus (1) is automatic if w≤q_{l−1} or w≥q_{l+1}, since RHS zero. It remains only two ranges.

**Upper range q_l≤w≤q_{l+1}.** RHS is −c_l(q_{l+1}−w)/h_{l+1}. Let k=max S, which exists since w>0. If k≤l then w=q_l and S=P_l, p=1 on P_l, so flux is exactly −c_l. Otherwise k≥l+1. On k,k+1 edge (k+1 outside S), selected mass at k is at least q_l−(w−h_k)≥q_{l+1}−w because h_k≥h_{l+1}. Its outgoing flux magnitude is c_k p_k = (c_k/h_k)h_k p_k ≥ (1/2)(q_{l+1}−w)≥(c_l/h_{l+1})(q_{l+1}−w). The second inequality is c_l/(c_l+c_{l+1})≤1/2. All other terms nonpositive. This gives (1).

**Lower range q_{l−1}<w≤q_l.** RHS is −c_l(w−q_{l−1})/h_l. Now k=max S≥l, all atoms of S are selected fully, and total selected mass outside S is q_l−w. In particular p_{k+1}≤(q_l−w)/h_{k+1}. The edge k,k+1 (outside S) has flux magnitude c_k(1−p_{k+1})≥c_l[1−(q_l−w)/h_l]=c_l(w−q_{l−1})/h_l, using monotonicities c_k≥c_l, h_{k+1}≥h_l and nonnegative bracket (since q_l−w<h_l). This gives (1) again.

The layer-cake representation f_i=∫_0^1 1_{S_s}(i) ds and absolute summability of p-weight (≤q_l) justify integrating the indicator inequality: ((J−I)1_S)_i is bounded by1 in modulus, so the left sum and integral commute absolutely. By the F layer-cake formula, the RHS integrates exactly to
F'_l ≤ c_l[(F_{l+1}−F_l)/h_{l+1}−(F_l−F_{l−1})/h_l]     (2)
a.e. t. The result holds for every maximizer p, so it indeed bounds the derivative from §2.1; no assumed fixed ordering during the heat flow.

### 2.3. Exact comparison with the prefix solution

Put g(t)=T_t1_P and G_l=Σ_{i≤l}h_i g_i, G_{−1}=0. Summing the nearest-neighbor generator equation telescopes exactly to the boundary edge:
G'_l=c_l(g_{l+1}−g_l)=c_l[(G_{l+1}−G_l)/h_{l+1}−(G_l−G_{l−1})/h_l].     (3)
No assertion that g is sorted is necessary. Initially both F_l(0)=G_l(0)=min(q_l,q_L), because both original indicators have weight q_L. Both are bounded between 0 and q_L and Lipschitz.

For explicit infinite-system comparison let W=F−G. The right-side operator M in (2)/(3), acting on l≥0 with W_{−1}=0, is
(MW)_l=(c_l/h_{l+1})W_{l+1}+(c_l/h_l)W_{l−1}−(c_l/h_{l+1}+c_l/h_l)W_l.
Its off-diagonal coefficients are nonnegative; each is ≤1. Set B=M+2I; all entries of B are nonnegative with row sums≤2, so it is bounded on ℓ∞. W'(t)≤MW(t) coordinatewise a.e., W(0)=0. For V(t)=e^(2t)W(t), integrate each coordinate to get
V_l(t)≤∫_0^t (BV(s))_l ds.
Since all coordinates bounded on compact time intervals and continuous, m(t)=sup_l max(V_l(t),0) is a finite measurable function. Nonnegative coefficients and row sum bound imply m(t)≤2∫_0^t m(s) ds, hence m=0 by Gronwall (or apply integrating factor to integral). Thus F_l≤G_l simultaneously for all t,l. No finite truncation or boundary condition at infinity is being assumed.

Finally ⟨1_A,T_t1_A⟩_h≤F_L(t) by feasibility of p=1_A, and G_L(t)=⟨1_P,T_t1_P⟩_h, giving the stated theorem.

For strictness at small positive t if c_i strictly increasing, differentiate the two heat contents at t=0:
⟨1_A,(J−I)1_A⟩_h=−Σ_{i:1_A(i)≠1_A(i+1)} c_i.
For P the sole crossing edge is L,L+1, value −c_L. If A≠P has same weight, max A=k≥L+1, so its crossing sum≥c_k>c_L. Both heat contents equal q_L at zero; derivative strict separation makes prefix content strictly larger on an interval (0,t0).

## 3. Apply to exact sphere harmonic kernels

Use normalized surface measure on S^d. Let h_i=dim H_i, let P_i(z) denote normalized zonal polynomial with P_i(1)=1 (Gegenbauer degree i, parameter (d−1)/2). By standard addition formula and orthogonality (primary §1.3), the projection kernel for degree i is h_i P_i(⟨x,y⟩), and under z=⟨x,y⟩ for fixed y, the distribution ν_d has density proportional to (1−z²)^((d−2)/2) on (−1,1). The normalized polynomials are orthogonal with ∫ P_i P_j dν_d=δ_ij/h_i. One can obtain this directly by composing the two orthogonal sphere projection kernels at fixed y and evaluating at the diagonal. Cauchy-Schwarz in the addition formula gives |P_i(z)|≤1.

For d≥2 take c_i=binom(i+d−1,d−1), c_{−1}=0. This is strictly increasing and h_i=c_{i−1}+c_i by the usual harmonic dimension formula (check i=0 separately; for i≥1 h_i=binom(i+d−1,d−1)+binom(i+d−2,d−1)). The normalized Gegenbauer recurrence is
z P_i(z)=α_i P_{i+1}(z)+β_i P_{i−1}(z),
α_i=(i+d−1)/(2i+d−1)=c_i/h_i, β_i=i/(2i+d−1)=c_{i−1}/h_i.
For i=0 use P_0=1, P_1=z, α_0=1, β_0=0. This follows from the standard three-term recurrence for unnormalized Gegenbauer and normalization at z=1.

The rotation-invariant deterministic-rank kernels in original (13)–(15) are exactly K_A(z)=Σ_{i∈A}h_i P_i(z) for a finite nonnegative integer index set A, with number of points n=Σ_{i∈A}h_i. The harmonic ensemble K_P for P={0,…,L} uses n=q_L=π_L.

The map U from ℓ²(h) to L²(ν_d), Uf=Σ_i h_i f_i P_i, is an isometry (first for finite sequences then extend). Multiplication by z intertwines with J: on finite f, use normalized recurrence and detailed balance to move index; boundedness extends equality UJ=M_z U on ℓ²(h). Full surjectivity is not needed (but polynomials dense). Exponentiate bounded operators to obtain UT_t=M_{exp(t(z−1))}U. Therefore the heat-content theorem gives the exact Laplace-transform comparison
∫ e^(−t(1−z)) K_A(z)^2 dν_d(z) ≤ ∫ e^(−t(1−z)) K_P(z)^2 dν_d(z)    (4)
for all t≥0, strict for sufficiently small t>0 if A≠P. This is a stronger comparison than the single Riesz exponent and the key point. The operator identity follows either from the convergent power series in norm, or directly from J−I multiplication recurrence.

For d=1 use P_i(cos θ)=cos(iθ), h_0=1,h_i=2 for i≥1, and c_i=1 for i≥0. The same recurrence holds with α_0=1, β_0=0 and α_i=β_i=1/2 for i≥1. All non-strict comparisons hold by §2. For strictness, rank q_L=1+2L is odd, so A contains0, and if A≠P has some gap before max then at least three crossing edges (at least one gap produces two, plus final boundary), giving derivative strictly smaller than −1. Thus (4) also strict near zero in natural d1 circle convention.

## 4. Integrate to all Riesz and logarithmic energies

Under the primary DPP two-point intensity formula (Proposition1 and Corollary1), the expected ordered-pair energy for K_A equals
E_s(A)=∫ [n²−K_A(z)^2](2−2z)^(−s/2) dν_d(z)
for s>0, including extended infinite values. Both kernels satisfy |K(z)|≤n, so bracket nonnegative. Their common n² term is crucial; we never subtract two infinite quantities. For fixed t>0, inequality (4) exactly gives
∫ [n²−K_A²]e^(−t(1−z)) dν_d ≥ ∫ [n²−K_P²]e^(−t(1−z)) dν_d.
The elementary Gamma integral for z<1 and s>0 is
(2−2z)^(−s/2)=[2^(s/2)Γ(s/2)]^(−1)∫_0^∞ t^(s/2−1)e^(−t(1−z)) dt.
By Tonelli applied separately to the nonnegative brackets and positive kernel, the preceding pointwise comparison integrates to E_s(A)≥E_s(P). For finite expectations the strict interval in (4) implies strict comparison when A≠P and s>0. The same proof works more generally for positive Laplace mixtures of e^(−t(1−z)), whenever defined.

For exact finite range, at z=1 K_A=n and n²−K_A²=O(1−z) because K_A polynomial. If nontrivial n>1 some positive degree occurs. Its normalized polynomial derivative at 1 is positive (P_i'(1)=i(i+d−1)/d, or derive by recurrence differentiated at 1), so K'_A(1)>0 and n²−K_A² ∼2nK'_A(1)(1−z). With ν_d density as above this proves finite expectation iff 0<s<d+2 (at z=−1 denominator bounded, density integrable). If s≥d+2 and n>1 every admissible energy is +∞, so weak extended-real comparison is true and strict uniqueness is not meaningful. If n=1 (L=0), only degree0 is possible for d≥1 and all energies zero.

At s=0 the original energy kernel is −log|x−y|=−(1/2)log(2−2z). Use Frullani's identity for r=2−2z>0
−log r=∫_0^∞ (e^(−t r)−e^(−t))/t dt.
For truncating to finite positive limits, the integrand has constant sign in t for each fixed r, so the truncated absolute integral ≤|log r|. This log is ν_d-integrable for d≥1, since near z=1 or −1 the density exponent (d−2)/2>−1 and near r=0 logarithmic singularity is integrable; all K² bounded. Thus DCT justifies taking these limits in the energy difference. Also ∫ K_A² dν_d=Σ_{i∈A}h_i=n=∫K_P² by orthogonality, so the e^(−t) constant term cancels exactly. We obtain
E_0(A)−E_0(P)= (1/2)∫_0^∞ [∫ e^(−2t(1−z))(K_P²−K_A²)dν_d]/t dt ≥0.
It is strict if A≠P since the inner difference positive for all sufficiently small t>0. This is correct signed log energy comparison, not an application of positivity to a signed integrand.

Consequently the harmonic ensemble uniquely minimizes every finite expected energy among the original isotropic projection kernels at the indicated ranks; the extended-real comparison for all nonnegative s holds too. We do not make a claim outside the original projection/kernel scope.

End of proof.