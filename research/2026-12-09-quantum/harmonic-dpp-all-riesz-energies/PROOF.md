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

## Extension: harmonic DPP optimality on every compact connected two-point homogeneous manifold, including Green energy

Released December 9, 2026, supplement to the full spherical Conjecture 1 proof above. All four sections independently audited twice. Native Lean verification is pending.

We prove that on each compact connected two-point homogeneous manifold (sphere, real/complex/quaternionic projective space, Cayley projective plane, with matching invariant eigenlevel rank) the harmonic DPP with all eigenlevels up to L uniquely minimizes every finite expected chordal Riesz and logarithmic energy, and additionally the actual Laplace–Beltrami Green energy, among all isotropic projection kernels of that rank. All positive Riesz comparisons hold in extended reals; for nontrivial fixed rank the expectation is finite exactly below real dimension + 2. For positive Riesz exponents we also extend to all invariant non-projection DPP kernels with the same trace (random cardinality allowed). We do not assert logarithmic or Green optimality in that larger random-cardinality class, geodesic Riesz optimality, or arbitrary non-isotropic kernels.

## 1. Generalize the heat rearrangement

The entire aligned-top-mass proof in the companion note §2 applies under the following more general hypotheses. Let weights h_i>0 be nondecreasing with total infinite, rates A_i>0 for jumps i→i+1, B_i>0 for i≥1 jumps i→i−1 (B_0=0), uniformly bounded, with detailed balance c_i=h_i A_i=h_{i+1}B_{i+1}. Require c_i nondecreasing and A_k≥B_{l+1} whenever k≥l+1; it suffices A_i≥1/2≥B_i. Define generator
(Lf)_i=A_i(f_{i+1}−f_i)+B_i(f_{i−1}−f_i).
It is bounded, preserves mass and positivity via T_t=e^{−Ct} Σ_{j≥0}(Ct)^j (I+L/C)^j/j! for any constant C≥sup_i(A_i+B_i) (positive stochastic operator with detailed balance). Norms on ℓ¹(h), ℓ²(h), ℓ∞ and differentiability as before. Irreducible positivity t>0 follows from positive jump rates, irrespective of self-loop rates. Note no identity h_i=c_{i−1}+c_i required.

The companion proof's upper threshold range used only h_k≥h_{l+1} and c_k/h_k≥c_l/h_{l+1}; the latter is exactly A_k≥B_{l+1}. Its lower range only required c_k≥c_l and h_{k+1}≥h_l. Its differential comparison operator M now has coefficients A_l,B_{l+1}, still uniformly bounded; replace 2I by C'I for C'≥sup_l(A_l+B_{l+1}) to obtain the same positive off-diagonal integral and Gronwall proof. Thus the heat theorem holds unchanged, with strictness for distinct indicator supports if c_i strictly increases. This also proves for any initial f with 0≤f_i≤1 and Σh_i f_i=q_L:
⟨f,T_t f⟩_h ≤ ⟨1_P,T_t1_P⟩_h, P={0,...,L}.      (H)
Indeed the same top-mass F(t,v) applied to T_t f satisfies the same derivative inequality; its initial F(0,q_l)≤min(q_l,q_L)=G_l(0) because 0≤f≤1 and total mass q_L, and the comparison only needs these inequalities. At the end p=f is a feasible fractional selector at mass q_L. Strictness near t=0 for a non-indicator f follows from ||f||²_h<q_L (strict because some 0<f_i<1), in contrast ||1_P||²_h=q_L. For indicator f≠1_P use strict conductance derivative as before.

## 2. Verify the exact Jacobi data of two-point homogeneous manifolds

Use the primary A. Anderson, M. Dostert, P. J. Grabner, R. W. Matzke, T. A. Stepaniuk, *Riesz and Green energy on projective spaces*, arXiv:2204.04015v1, https://arxiv.org/pdf/2204.04015; Trans. of the AMS Series B 10 (2023), 1039–1076, DOI10.1090/btran/161. Their §§1.3,2.3–2.4, Proposition2.7 and Theorem2.8 establish the Jacobi dimension/normalization and exact complete-level structure of every invariant projection kernel. §3 treats the harmonic DPP on these spaces. We use those known facts, not claim new harmonic analysis or asymptotic energy formulas. Their work does not give the finite-rank optimality theorem used here. Related 2026 discrepancy paper arXiv:2605.22295 studies rates, not this expected energy comparison. Priority provisional; supplement attributed as strengthening, not original new question.

Write D=real dimension; radial variable z=cos(2κ r) where r is actual geodesic distance and κ=1/2 for unit spheres and κ=1 for standard projective normalization (positive scale immaterial). The invariant measure of z for fixed reference point is ν(dz)∝(1−z)^a(1+z)^b dz. The standard Jacobi parameter pairs are:
- S^D: a=b=(D−2)/2;
- RP^D: a=(D−2)/2,b=−1/2;
- CP^m: a=m−1,b=0;
- HP^m: a=2m−1,b=1;
- OP²: a=7,b=3.
In real dimension≥2 we always have a≥0, a≥b≥−1/2. All one-dimensional circle variants use a=b=−1/2 and the cosine recurrence already handled in the companion proof. These are exactly the compact connected two-point homogeneous spaces (up to scaling).

Let p_i(z)=P_i^{(a,b)}(z)/P_i^{(a,b)}(1) and h_i=dim V_i of complete Laplacian eigenlevel i. The exact projection kernel in this level is h_i p_i(z), and ∫p_i p_j dν=δ_ij/h_i, |p_i|≤1, by the addition theorem. For D≥2 put S=a+b. The Jacobi dimension formula in primary §1.3 is
h_i=(2i+S+1)/(S+1) · [(S+1)_i(a+1)_i]/[i!(b+1)_i].
Here (x)_i is the rising factorial, h_0=1. Since S≥−1/2 all denominators positive. The ratio of successive dimensions is
h_{i+1}/h_i = [(2i+S+3)/(2i+S+1)] · [(i+a+1)(i+S+1)/((i+1)(i+b+1))] >1,
using a≥0 so both rational factors in the latter product at least1 and the first strict.

The standard normalized Jacobi recurrence has positive outgoing rates (diagonal coefficient may be negative):
A_i = 2(i+a+1)(i+S+1)/[(2i+S+1)(2i+S+2)],
B_i = 2i(i+b)/[(2i+S)(2i+S+1)] for i≥1, B_0=0,
z p_i=A_i p_{i+1}+ b_i^0 p_i+B_i p_{i−1}, b_i^0=1−A_i−B_i by evaluating at1.
These follow from the usual Jacobi three-term recurrence and endpoint normalization (P_i^{(a,b)}(1)=(a+1)_i/i!). Their detailed balance h_i A_i=h_{i+1}B_{i+1} also follows by orthogonality and symmetric multiplication by z. All rates uniformly bounded (rational functions converging to 1/2).

To verify A_i≥1/2, the difference between four times its numerator factors and its displayed denominator is
(4a+2)i+(S+1)(3a−b+2)>0,
since a≥0, S+1>0, b≤a. To verify B_i≤1/2, the difference of its denominator minus four times i(i+b) is
(4a+2)i+S(S+1) ≥ (S+1)(2i+S)>0
for i≥1, using 2a≥S and S≥−1/2. The endpoint B_0 is zero.

For conductance c_i=h_i A_i, the ratio is
c_{i+1}/c_i = [(2i+S+2)/(2i+S+4)] · [(i+a+2)(i+S+2)/((i+1)(i+b+1))].
If S≥0 the first factor is ≥(i+1)/(i+2), which cancels the lower bound (i+2)/(i+1) for the first part of the second factor, while the remaining (i+S+2)/(i+b+1)≥(i+b+2)/(i+b+1)>1. If −1/2≤S<0, then b<0 (since a≥0). Bound the first factor ≥(i+3/4)/(i+7/4). Both factors of the second fraction ≥(i+2)/(i+1), using a≥0, b<0. Since
(i+3/4)(i+2)^2−(i+7/4)(i+1)^2 = i²+(5/2)i+5/4 >0,
the product is again >1. Thus c_i strictly increases in every D≥2 case. For the circle c_i≡1 and strictness for fixed odd rank follows exactly as in the companion note.

Under the weighted Hilbert coefficient map U f=Σ h_i f_i p_i, multiplication by z is the Jacobi matrix interlacing backward and forward rates and diagonal b_i^0; by detailed balance and b_i^0=1−A_i−B_i, multiplication by z−1 is exactly the generator L of §1. Boundedness extends the polynomial identity to ℓ²(h) as before. Thus the self-adjoint semigroup comparison (H) gives for all t≥0
∫ exp(−t(1−z)) K_f(z)^2 dν(z)
≤ ∫ exp(−t(1−z)) K_P(z)^2 dν(z),   K_f=Σh_i f_i p_i.
Strictness near zero unless f=1_P as above. For invariant projection kernels f_i∈{0,1}, finite support and rank q_L. For invariant positive contraction kernels with finite trace q_L, f_i∈[0,1] are eigenvalues, possibly infinite support; the absolutely uniform kernel series converges since |p_i|≤1 and Σh_i f_i finite. Such a kernel is exactly what defines an invariant DPP with possibly random number of points via Macchi–Soshnikov. This extension is not needed for original fixed-size statement but makes positive Riesz strengthening precise.

The chordal distance is a positive constant times sqrt(1−z) (source ρ=sinκr on projective spaces; on unit sphere Euclidean chord length sqrt(2−2z)). The Gamma-Laplace mixture and equal constant diagonal n apply literally, proving positive Riesz comparison for all f in this class. For finite-rank projection kernels, the log comparison and strictness follow from the same Frullani argument, since ∫K²=n on both sides. Finiteness for nontrivial deterministic projection rank: Jacobi density exponent a=(D−2)/2 and n²−K²∼const(1−z)>0 as z→1 using positive Jacobi derivatives at1. Thus 0<s<D+2 exactly finite. Log is always finite. No such universal finite threshold asserted for infinite-support general contraction f, where actual finiteness depends on the coefficients.

## 3. Actual Green kernel has positive Laplace representation after constant shift

The primary arXiv2204.04015 §2.3 writes the positive Laplace–Beltrami operator on functions of z as
Δ = −4κ² w(z)^{-1} (p(z) d/dz)' ,
w=(1−z)^a(1+z)^b, p=(1−z)^{a+1}(1+z)^{b+1}.
The normalized zero-mean Green kernel G(z) satisfies ΔG=δ_reference−1 distributionally, so away from reference (z=1), ΔG=−1. It is radial by isometry invariance and uniqueness, smooth away from the diagonal. At z=−1 the radial flux p G' has limit zero, as can be proved directly from the distributional identity without any cut-locus regularity convention. The interior equation (pG')'=w/(4κ²) implies a finite limit C at −1 because w is integrable there. Choose φ∈C^∞([-1,1]) equal to1 near −1 and zero near1. The function φ(z) is a smooth test function on the manifold: z is an affine function of the degree-one zonal eigenfunction, hence smooth by the addition theorem. Using normalized radial measure w/Z and Δφ=0 near both endpoints, integrate (first in the interior where φ' is supported):
∫ G Δφ w/Z = (4κ²/Z)∫ pG' φ' = −∫ φ w/Z −(4κ²/Z)C.
But ΔG=δ_reference−1 gives the left side equal to −∫φ w/Z (since φ(1)=0). Thus C=0. This establishes the actual Green flux condition including the circle.

Integrating the radial ODE from −1 gives
G'(z)= [∫_{−1}^z w(y)dy]/[4κ² p(z)].
Set x=1−z∈(0,2), substitute y=−1+(2−x)u:
G'(1−x)=F(x):= 1/(4κ² x)∫_0^1 u^b [u+2(1−u)/x]^a du.         (G)
The expression exists for all real x>0, with b>−1 and a≥0 on D≥2 spaces, and gives a positive completely monotone function of x.

Here is a direct positive Laplace proof, also explaining strictness. For 0<u≤1 write [u+2(1−u)/x]^a=u^a exp(a log(1+C/x)), C=2(1−u)/u≥0. The function log(1+C/x)=∫_0^C ds/(x+s) is a positive Laplace transform in x:
log(1+C/x)=∫_0^∞ e^{−x t}(1−e^{−C t})/t dt.
Since a≥0, exp(a log(1+C/x)) is a positive Laplace transform by its exponential power series: term j is the j-fold convolution of this nonnegative measure times coefficient a^j/j!, with j=0 delta at0. Laplace finiteness for each x>0 follows from the exponential series itself; Tonelli defines the nonnegative sum measure. Multiplying by x^{-1}, the Laplace transform of Lebesgue measure on [0,∞), and integrating the positive measures with weight u^{a+b}/(4κ²) on (0,1] shows F(x)=∫_0^∞ e^{-x t}dM(t) for a nonnegative measure M. All measure integrations are legitimate by Tonelli (the kernels in u,t given explicitly and measurable); F(x) bounded for each x>0 by (1/(4κ²x))max(1,2/x)^a∫_0^1u^b du. The j=0 term shows M dominates a strictly positive constant times Lebesgue measure, since ∫_0^1 u^{a+b}du>0. There is no atom at t=0, because the convolution with Lebesgue measure is absolutely continuous; even if it were present it would merely supply a linear term handled by derivative at zero in the heat comparison.

For D=1 circle, a=b=−1/2. In (G) use alternative form
F(x)= (1/(4κ²))x^{−(a+1)} ∫_0^1 u^b [u x+2(1−u)]^a du.
Both powers are negative (−1<a<0), hence positive Gamma-Laplace transforms for every 0<u<1 (ordinary rescaling of x gamma for the shifted x). Their product and integral over u with positive weight are positive Laplace, finite for x>0. The first factor's positive continuous density and the second's positive continuous density imply M assigns positive mass on every nonempty open subinterval of (0,∞), so the same strictness argument applies. For D=1 actual Green normalization equation is as above; the usual circle kernel is radial and smooth at antipodal distance. Dimension0 not considered (the positive-dimensional rank-one compact manifolds only).

Integrating F from x to2 and using Tonelli yields the exact nonnegative shift
G(1−x)−G(−1)=∫_0^∞ [e^{−t x}−e^{−2t}]/t dM(t),     (GreenLap)
where t=0 quotient understood by continuous limit, but M has no atom there in the constructions. All kernels are nonnegative for x∈(0,2]; G itself may be signed due mean-zero constant. Formula (G) also bounds F(x)≤C x^{−a−1} near0 for a≥0 (use max bound), so the Green singularity is at most C' x^{-a} if a>0 or log if a=0, hence ν-integrable; in D=1 F(x) grows at most C x^{-1/2} times a bounded integral [u x+2(1−u)]^{-1/2} (integrable at u=1), so G bounded. Thus pair-energy expectations for fixed projection kernels are all finite.

For each fixed-rank projection K, the expectation of sum of ordered pairs of shifted Green value is the integral of [n²−K²] against (GreenLap) and ν. These integrands are nonnegative, so Tonelli applies. At each t>0, the exponential part satisfies the already proved heat comparison, and the e^(−2t) constant multiplies exactly n²−n for both kernels, by projection rank and orthogonality. Hence the shifted Green integrals, and then actual Green energies (subtract/add same constant n(n−1)G(−1)), compare in the desired direction. Since M has positive mass on a small positive t interval and the heat comparison is strict there for distinct fixed-rank projection kernels, the Green comparison is strict. This proves actual finite-dimensional harmonic ensemble optimality not just an asymptotic leading coefficient, for all compact connected two-point homogeneous manifolds and all matching ranks.

No stronger claim for geodesic Riesz, arbitrary isotropic law induced by a non-invariant kernel, or random-cardinality signed log/Green energies. End.

## 4. Optional same-rank negative-order Riesz energies and squared spherical-cap discrepancy

For fixed deterministic rank, the same result also extends to the nonsingular exponent range −2≤s<0, under the convention that the unsigned Riesz energy sum |x−y|^{−s} is now **maximized** (equivalently the negative potential is minimized). This is the convention of Borda–Grabner–Matzke, arXiv:2308.06216, §2.2, which studies expected negative Riesz energies of the harmonic ensemble and obtains asymptotic orders, not finite-rank optimality among invariant projection kernels. Set q=−s/2∈(0,1]. For 0<q<1 use the convergent positive representation
−x^q = C_q∫_0^∞ (e^(−t x)−1)t^(−1−q) dt, C_q=q/Γ(1−q)>0,
as follows by integration by parts and the Gamma integral after substituting tx. For x∈[0,2], truncated integrals have fixed nonpositive sign and absolute size ≤x^q/C_q, a uniform bounded majorant. The constant −1 cancels in the difference between the two energies by ∫K²=n, so the heat transform inequality again proves strict minimization of the negative chordal potential for distinct fixed-rank kernels. The endpoint q=1 is linear: the strict derivative comparison of heat contents at t=0 gives
∫ (1−z)K_P² dν < ∫ (1−z)K_A² dν
for distinct supports. Since the n² contribution is constant, this is strict maximization of the positive squared chordal distance energy by P. Thus all chordal Riesz orders −2≤s<0 are covered, with opposite optimization sign; no claim for s<−2.

On the unit sphere, the classical Stolarsky invariance principle identifies the integrated squared spherical-cap L² discrepancy of a point set of n points as a positive constant times a fixed uniform-distance term minus n^{−2} times its sum of pairwise chord distances. Hence at s=−1 our theorem yields exact, finite-rank **minimum of expected squared spherical-cap L² discrepancy** among all invariant projection DPP kernels of that rank, not just an asymptotic rate. Prior arXiv:2308.06216 p6 §2.3 explicitly recalls this principle and derives an expected order for the harmonic ensemble (and a different spherical ensemble). The statement is restricted to the invariant-kernel class, not all rotation-invariant DPP laws modulo phase gauge or all point configurations. We make no claim about mean unsquared discrepancy (a different objective). This last consequence requires no new harmonic analysis or limit.
