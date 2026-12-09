# Exact spectral rearrangement and optimal harmonic determinantal ensembles

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Research preprint draft · 9 December 2026.** The consolidated discrete proof and Green power-series argument have passed two independent internal AI mathematical and primary-scope reviews. Not externally peer reviewed; priority and correctness remain provisional. Full native Lean verification is pending. The earlier proof is retained as [PROOF.md](PROOF.md).

## Abstract

Among continuous rotation-invariant projection kernels on the unit sphere, fixing the rank to the dimension of the first L+1 spherical harmonic levels, the harmonic determinantal ensemble minimizes every finite expected Riesz energy, with unique kernel equality. This resolves Conjecture 1 of Beltrán, Marzo and Ortega-Cerdà (2016), with extended-real interpretation for exponents whose expectations diverge. The result holds on every compact connected two-point homogeneous manifold and includes logarithmic and Laplace–Beltrami Green energies, negative Riesz orders through -2 with the opposite optimization sign, and expected squared spherical-cap discrepancy. For positive Riesz orders even invariant nonprojection contractions of equal trace are dominated. We prove a stronger spectral moment ordering using an elementary weighted rearrangement on a lazy nearest-neighbor chain. The proof does not require explicit products of Gegenbauer or Jacobi polynomials.

## 1. Statement and context

Let X be a compact connected two-point homogeneous manifold of real dimension D≥1, with its normalized invariant probability measure σ. Let z(x,y)=cos(2κr(x,y)), where r is geodesic distance, κ=1/2 on the unit sphere and κ=1 in the standard projective normalization. The chordal metric is a positive constant times sqrt(1-z). Let V_i, i=0,1,..., be the complete consecutive Laplace–Beltrami eigenspaces, h_i=dim V_i, and K_i(x,y) the orthogonal projection kernel onto V_i. For L≥0 set q_L=Σ_{i=0}^L h_i and K_H=Σ_{i=0}^L K_i.

**Theorem 1.** Among all continuous kernels invariant under the full transitive isometry action and defining projection DPPs of deterministic rank n=q_L, K_H uniquely minimizes every finite expected sum of the chordal Riesz potential r_ch^{-s}, s>0, the logarithmic potential -log r_ch, the Laplace–Beltrami Green potential (zero-mean normalization), and the negative potential -r_ch^p for 0<p≤2. The positive Riesz comparison holds for all s>0 also in extended real values; for projection kernels with n>1 its expectation is finite exactly for s<D+2. The positive Riesz comparison extends to all continuous invariant positive contraction kernels of trace n with random cardinality allowed, and equality among finite energies remains unique. For S^D, expected squared spherical-cap L² discrepancy is also uniquely minimized in the deterministic-rank invariant-kernel class.

Here uniqueness concerns its continuous covariance kernel (or the integral operator up to null-set versions), not an individual sampled configuration. No assertion is made about a DPP invariant only in distribution modulo phases of a non-invariant kernel, non-isotropic kernels, geodesic (rather than chordal) Riesz energies, logarithmic or signed energies for random cardinality, or ranks other than q_L. In dimension one this includes the standard reflection/rotation-invariant cosine kernels. The singleton rank n=1 is trivial in the deterministic-rank class.

**The stronger comparison.** Write every continuous invariant positive contraction kernel of trace q_L as
K_f(z)=Σ_i h_i f_i p_i(z), 0≤f_i≤1, Σ_i h_i f_i=q_L,
where p_i is the normalized zonal function of the i-th eigenspace. Let H_i=1 for 0≤i≤L, zero otherwise. For an appropriate fixed η>0, independent of L and f, we prove for every integer m≥0
∫ [1-η(1-z)]^m K_f(z)^2 dν(z) ≤ ∫ [1-η(1-z)]^m K_H(z)^2 dν(z).     (1)
Here ν is the distribution of z(x,y) for fixed y and random x. For spheres we may take η=1/2; for every asymmetric Jacobi case we may take η=1/4. For a nonprojection f both m=0 and all positive m are strict; for a distinct projection f, every positive m is strict. We prove (1) first and then deduce Theorem 1 from nonnegative power series. It also implies the preceding Laplace-transform comparison for every t≥0 by expanding exp[-t(1-z)] in the same variable.

**Primary problem and exact scope.** In C. Beltrán, J. Marzo, J. Ortega-Cerdà, *Energy and discrepancy of rotationally invariant determinantal point processes in high dimensional spheres*, Journal of Complexity 37 (2016), 76–109, arXiv:1511.02535v2, DOI 10.1016/j.jco.2016.08.001, §2.2 Conjecture 1 (preprint p.14), the authors predict harmonic-kernel optimality for all s≥0 at n=π_L points. Their §2.2 and equations (13)–(15) explicitly concern isotropic projection kernels. Theorem 7 establishes the s=2,d≥3 case by an explicit integral and an inequality with a holes hypothesis. Our theorem extends that precise result in the entire indicated range; the phrase “larger” in their conjecture must be weak extended-real comparison when both expectations are infinite. At finite energies the strict comparison holds. The class does not include unrelated ensembles with non-invariant covariance kernel even if the induced point process is rotationally invariant.

Related known extremality: Møller, Nielsen, Porcu, Rubak, *Determinantal point process models on the sphere*, Bernoulli 24 (2018), 1171–1201, DOI 10.3150/16-BEJ896, Theorem 4.4. Their integrated global repulsiveness criterion is fixed at its optimum for every projection of the prescribed trace, in general not uniquely; their local curvature criterion singles out the low-level filling. Neither criterion is the finite Riesz-energy inequality proved here. Anderson, Dostert, Grabner, Matzke, Stepaniuk, *Riesz and Green energy on projective spaces*, Trans. Amer. Math. Soc. Ser. B 10 (2023), 1039–1076, arXiv:2204.04015, DOI 10.1090/btran/161, supplies the Jacobi data and expected harmonic-ensemble energy formulas used below, not the finite optimality among invariant kernels. Borda, Grabner, Matzke, arXiv:2308.06216, treats negative-order energies and cap discrepancy asymptotics, not their finite optimization. Current searches through December 9, 2026 found no direct prior full result; priority remains provisional pending specialist review.

## 2. A discrete aligned-mass rearrangement theorem

We give the general result independently of any manifold. Work on the half-line of indices N_0 with positive nondecreasing weights h_i, prefix masses q_l=Σ_{i=0}^l h_i, q_{-1}=0. In particular h_i≥h_0>0 and q_l→∞. Let a_i>0 be the rate from i to i+1, b_i>0 the rate from i≥1 to i-1, b_0=0. Assume:

(i) a_i+b_i are uniformly bounded by C;
(ii) detailed balance c_i=h_i a_i=h_{i+1}b_{i+1}, with c_i nondecreasing;
(iii) a_k≥b_{l+1} when k≥l+1.

Choose η>0 with ηC≤1/2 and η(a_l+b_{l+1})<1 for every l. The second condition follows from ηC<1/2, or can be verified directly when ηC=1/2. Define the lazy Markov operator
(Pf)_i=(1-η(a_i+b_i))f_i+η a_i f_{i+1}+η b_i f_{i-1}.
The absent term at i=0 is zero. Detailed balance and nonnegative transition coefficients show that P preserves the mass Σ h_i f_i of every nonnegative summable sequence and contracts ℓ¹(h). The elementary weighted inner product ⟨u,v⟩_h=Σ h_i u_i v_i makes P self-adjoint whenever the sums converge; in ℓ²(h) it is contractive by Jensen and mass invariance.

For 0≤f_i≤1 of finite weighted mass and real v≥0 define its fractional top-mass function
F_f(v)=max{Σ h_i p_i f_i : 0≤p_i≤1, Σ h_i p_i=v}.
(The full infinite weight allows an exact budget.) This maximum exists: for any s>0 the set {f_i>s} is finite, because h_i≥h_0 and Σ h_i f_i<∞. Successively pick largest remaining f-values, with ties arbitrary, stopping when the budget v is filled; only finitely many entries need be selected because each full entry has mass ≥h_0. If positive entries run out, fill any unused zero entries. The maximum exists also for v=0, by selecting zero. A transfer of weighted mass from a smaller f-value to a larger value cannot reduce the objective. Equivalently such a selection simultaneously maximizes the mass placed in each strict upper set S_s={i:f_i>s}. If w_s=Σ_{S_s}h_i (finite for s>0), we have exactly
F_f(v)=∫_0^1 min(v,w_s) ds.     (2)
Indeed every feasible p places at most min(v,w_s) mass in S_s, and the decreasing-order selector attains this bound for every s, including ties because strict level sets include only strictly greater values. Layer cake gives (2) by nonnegative summation/integration. When f has finite support, (2) is just a finite sum over sorted distinct positive values, so neither a measure theory nor a compactness argument is required in that case.

Write F_l=F_f(q_l), F_{-1}=0. Define the three-point linear operator
(RF)_l = F_l + η c_l[(F_{l+1}-F_l)/h_{l+1}-(F_l-F_{l-1})/h_l].     (3)
Using detailed balance, its coefficients on F_{l+1}, F_{l-1} and F_l are η b_{l+1}, η a_l and 1-η(b_{l+1}+a_l) respectively. They are nonnegative, with the diagonal strictly positive.

**Lemma 1 (one-step top-mass bound).** For every such f and every l≥0,
F_{Pf}(q_l) ≤ (RF)_l.     (4)

*Proof.* We first bound the left side for a finite indicator 1_S, whose weight is w=Σ_{i∈S}h_i. By laziness, P1_S is at least 1/2 on S and at most 1/2 off S. Thus in maximizing weighted ⟨p,P1_S⟩ with budget q_l, we can insist that:
- if w≥q_l, all selected mass lies inside S;
- if w≤q_l, every entry of S is fully selected.

To justify this even with ties, choose a maximizing selector for P1_S (its support is finite up to padding zeros). If w≥q_l, move any mass outside S into available mass capacity inside S until none remains outside; this is possible since w≥q_l. The contribution cannot decrease by the half-threshold inequality. If w≤q_l, move enough mass from outside S to fully fill S, again possible and nondecreasing. With finite support these transfers terminate after finitely many filled or emptied entries. Empty S is trivial. Consequently the chosen p satisfies ⟨p,1_S⟩_h=min(w,q_l).

By detailed balance, the quantity ⟨p,(P-I)1_S⟩_h/η is the edge sum
Σ_{i≥0} c_i(p_i-p_{i+1})(1_S(i+1)-1_S(i)).     (5)
Each edge term is nonpositive under either selected pattern above, and there are only finitely many crossing edges. We claim this is bounded above by
c_l[(min(w,q_{l+1})-min(w,q_l))/h_{l+1}-(min(w,q_l)-min(w,q_{l-1}))/h_l].     (6)
If w≤q_{l-1} or w≥q_{l+1}, (6) is zero and the claim is immediate. Two intermediate ranges remain.

For q_l≤w≤q_{l+1}, the right side is -c_l(q_{l+1}-w)/h_{l+1}. Let k=max S. If k≤l, the mass condition forces S={0,...,l}, w=q_l, giving flux precisely -c_l. Otherwise k≥l+1, and the selected mass at k obeys
h_k p_k ≥ q_l-(w-h_k) ≥ q_{l+1}-w.
The crossing edge k,k+1 contributes -c_k p_k ≤ -a_k(q_{l+1}-w) ≤ -b_{l+1}(q_{l+1}-w), by (iii). Every other edge contributes ≤0. This proves (6).

For q_{l-1}<w≤q_l, the right side is -c_l(w-q_{l-1})/h_l. Now k=max S≥l, p_k=1 and p_{k+1}≤(q_l-w)/h_{k+1}. Hence the outward edge flux is at most
-c_k(1-(q_l-w)/h_{k+1}) ≤ -c_l(1-(q_l-w)/h_l) = -c_l(w-q_{l-1})/h_l.
Here c and h are nondecreasing, and the bracket is positive. All other terms are ≤0. This proves (6) in every case, including aligned endpoints.

Combining ⟨p,1_S⟩ with (6) gives the desired one-step bound for the maximum of ⟨p,P1_S⟩:
F_{P1_S}(q_l) ≤ (R U(w))_l,   U(w)_j=min(w,q_j).
For general f, any feasible p with budget q_l satisfies
⟨p,Pf⟩_h = ∫_0^1 ⟨p,P1_{S_s}⟩_h ds
≤ ∫_0^1 F_{P1_{S_s}}(q_l) ds ≤ ∫_0^1 (R U(w_s))_l ds = (RF)_l.
All integrands are measurable; for example the first two expressions can be obtained by the level-set formula and finite-support approximation. More directly the pointwise bound by R U(w_s) suffices without invoking measurability of the intermediate maximum. Nonnegative sums commute by Tonelli, and R involves just three finite terms; (2) gives the last identity. Taking the maximum over p proves (4). ∎

**Lemma 2 (prefix comparison and strictness).** Let H=1_{0,...,L}, and 0≤f_i≤1 with Σ h_i f_i=q_L. Then for every integer m≥0 and every l≥0
F_{P^m f}(q_l) ≤ Σ_{i≤l} h_i(P^m H)_i.     (7)
In particular ⟨f,P^m f⟩_h≤⟨H,P^m H⟩_h.

*Proof.* Put G_l^{(m)}=Σ_{i≤l}h_i(P^m H)_i, G_{-1}^{(m)}=0. Summing the generator formula over a prefix cancels every internal edge by detailed balance and gives just the edge l,l+1. Hence G^{(m+1)}=RG^{(m)} exactly. At m=0 the claimed inequality is F_f(q_l)≤min(q_l,q_L)=G_l^{(0)}. From (4) and the nonnegative coefficient operator R, induction gives (7) for every l simultaneously, without a truncation boundary at infinity. Finally p_i=f_i is a feasible selection at q_L; apply (7) at l=L, and note G_L^{(m)}=⟨H,P^m H⟩_h. ∎

For strictness, if some 0<f_i<1, then F_f(q_L)<q_L: equality in the attained maximum would require p_i=1 for every f_i>0, whose weight strictly exceeds Σ h_i f_i=q_L. Since the diagonal of R is positive, the positive slack at L persists in (7) at every m. Thus inner-product comparison is strict for all m≥0.

If f=1_A is a finite indicator of weight q_L distinct from H and c_i strictly increases, laziness means selecting exactly A is a maximizer for P1_A at budget q_L. Then the first-step deficit is exact:
F_{P1_A}(q_L)=⟨1_A,P1_A⟩_h=q_L-η Σ_{i:1_A(i)≠1_A(i+1)} c_i.
For H, this is q_L-η c_L. Necessarily max A=k≥L+1, so its boundary sum is at least c_k>c_L. Therefore positive slack at L starts at m=1 and persists by positive diagonal as above. In the circle case h_0=1,h_i=2 (i≥1), c_i=1, the rank q_L=1+2L is odd so 0∈A. A≠{0,...,L} has one or more gaps and at least three crossing edges, versus just one for H, giving the same strictness. This completes the discrete spectral rearrangement.

## 3. The Jacobi spectral data and the moment identity

For each manifold X as above, use standard harmonic analysis of compact rank-one symmetric spaces (the cited Anderson et al., §§1.3,2.3–2.4). The radial probability measure has density proportional to (1-z)^α(1+z)^β, with parameter pairs

| X | α | β |
| --- | --- | --- |
| S^D | (D-2)/2 | (D-2)/2 |
| RP^D | (D-2)/2 | -1/2 |
| CP^d | d-1 | 0 |
| HP^d | 2d-1 | 1 |
| OP² | 7 | 3 |

For D≥2, α≥0 and α≥β≥-1/2. Let S=α+β. Normalized zonal functions p_i(z)=P_i^{(α,β)}(z)/P_i^{(α,β)}(1) satisfy p_i(1)=1, and K_i(x,y)=h_i p_i(z(x,y)). The orthogonal projection identity gives ∫p_i p_j dν=δ_{ij}/h_i. The addition theorem gives |p_i|≤1 by Cauchy–Schwarz. Their exact dimensions are
h_i=(2i+S+1)/(S+1) · (S+1)_i(α+1)_i/[i!(β+1)_i],
where (x)_i is a rising factorial. Their normalized three-term recurrence is
z p_i=a_i p_{i+1}+(1-a_i-b_i)p_i+b_i p_{i-1},
a_i=2(i+α+1)(i+S+1)/[(2i+S+1)(2i+S+2)],
b_i=2i(i+β)/[(2i+S)(2i+S+1)] for i≥1, b_0=0.     (8)
These follow from the classical Jacobi recurrence and P_i^{(α,β)}(1)=(α+1)_i/i!. The missing term at i=0 is omitted. Orthogonality and symmetric multiplication by z show c_i=h_i a_i=h_{i+1} b_{i+1}. We check every remaining hypothesis of the rearrangement theorem.

First,
h_{i+1}/h_i=[(2i+S+3)/(2i+S+1)]·[(i+α+1)(i+S+1)/((i+1)(i+β+1))]>1.
Both fractions in the last product are at least 1 since α≥0, S=α+β; the first prefactor is strictly greater than 1. All denominators are positive because S≥-1/2.

Second, a_i≥1/2 and b_i≤1/2. For a_i, four times the numerator factors of (8) minus its denominator equals
(4α+2)i+(S+1)(3α-β+2)>0.
For b_i, the denominator minus 4i(i+β) equals
(4α+2)i+S(S+1) ≥ (S+1)(2i+S)>0
for i≥1, since α≥β. Thus (iii) holds.

Third, the ratio of conductances is
c_{i+1}/c_i=[(2i+S+2)/(2i+S+4)]·[(i+α+2)(i+S+2)/((i+1)(i+β+1))].
For S≥0 the first factor is ≥(i+1)/(i+2) and cancels the bound (i+α+2)/(i+1)≥(i+2)/(i+1). The remaining fraction exceeds 1 because α≥0. For -1/2≤S<0 the first factor is at least (i+3/4)/(i+7/4); both factors in the last fraction are at least (i+2)/(i+1) (for the second, cross-multiplication gives αi+α-β≥0). The numerator-minus-denominator comparison of the resulting bound is
(i+3/4)(i+2)^2-(i+7/4)(i+1)^2=i²+(5/2)i+5/4>0.
Thus c_i strictly increases.

Finally the diagonal Jacobi coefficient 1-a_i-b_i equals ∫ z p_i²dν / ∫p_i²dν, so a_i+b_i≤2. Take η=1/4, yielding at least half self-loop probability. Moreover 1-η(a_l+b_{l+1})≥1-(2+1/2)/4>0. For spheres the stronger η=1/2 works: c_i=binom(i+D-1,D-1), h_i=c_i+c_{i-1}, a_i+b_i=1 and b_{l+1}≤1/2. For the one-dimensional circle use p_i(cos θ)=cos(iθ), h_0=1, h_i=2 for i≥1, a_0=1,b_0=0 and a_i=b_i=1/2 for i≥1, c_i=1, and again η=1/2. In all cases w=1-η(1-z) lies in [0,1].

Define the weighted coefficient isometry U by Uf=Σ h_i f_i p_i, initially for finitely supported sequences. Orthogonality gives ||Uf||²=Σ h_i f_i²; extend continuously from finite sequences to ℓ²(h). The normalized recurrence and detailed balance give U(Pf)=w Uf for finite sequences, and boundedness extends the identity to ℓ²(h). No density of the entire polynomial system or surjectivity of U is needed. Hence
⟨f,P^m f⟩_h=∫ w(z)^m K_f(z)^2 dν(z)
for all m≥0. For trace q_L, the series for K_f even converges uniformly absolutely since |p_i|≤1. The same identity holds for H, proving (1) with all strictness conclusions by Lemma 2.

Invariant kernels of the original deterministic-rank class are exactly the complete-eigenlevel projections, f_i∈{0,1}. More generally invariant nonprojection DPP kernels are positive contractions with 0≤f_i≤1 and finite trace; the standard DPP existence theorem applies to these continuous kernels (equivalently use the usual Bernoulli selection of independent spectral basis states). We use this known harmonic-analysis/probability identification exactly as in the original Beltrán–Marzo–Ortega-Cerdà equations (13)–(15) and Anderson et al.'s rank-one-space decomposition.

## 4. Expected energies from positive series

For any of these kernels, the second factorial intensity of the DPP is n²-K_f(z)^2. This follows by taking the 2×2 determinant of the covariance matrix, since K_f(x,x)=n for every x. For any nonnegative radial pair potential V(z), the expected *ordered-pair* sum is therefore
E_V(f)=∫ V(z)[n²-K_f(z)^2] dν(z).     (9)
The bracket is nonnegative by |K_f|≤n. The identity also applies to signed integrable V by linearity. In particular ∫K_f²=Σh_i f_i²; for projections this equals n, yielding the common pair mass n²-n. We never subtract two integrals which could both diverge.

Let w=1-η(1-z). The moment ordering (1) implies
∫ w^m[n²-K_f²]dν ≥ ∫ w^m[n²-K_H²]dν
for all integers m≥0. Consequently (9) is minimized by H for every V of the form C+Σ_{m≥0} u_m w^m with u_m≥0 and C a fixed real constant, provided either C≥0 or both kernels are projections (equal pair mass) and all signed parts are integrable. Monotone convergence applies directly to the nonnegative series times the nonnegative bracket. One positive coefficient of a strict moment gives strict comparison of finite integrals. In the projection case every m≥1 is strict for f≠H.

**Positive Riesz.** If the chordal metric is c sqrt(1-z), s>0, its inverse power equals
c^{-s} η^{s/2}(1-w)^{-s/2} = c^{-s}η^{s/2} Σ_{m≥0} (s/2)_m w^m/m!.
All coefficients are strictly positive. This gives the extended-real energy inequality and strict finite comparison, even for random-cardinality f. For fixed projection f with n>1, near z=1 the finite polynomial K_f satisfies K_f(1)=n and K'_f(1)>0. Indeed p_i'(1)=i(i+S+1)/(2(α+1))>0 for i≥1 by the Jacobi derivative formula, with the same conclusion for the cosine polynomial. Thus n²-K_f²∼2nK'_f(1)(1-z). Since density exponent α=(D-2)/2, (9) is finite exactly when α+1-s/2>-1, i.e. s<D+2. No other endpoint singularity arises. For n=1 projection the kernel is constant and all pair energies are zero.

**Logarithmic and negative Riesz.** The logarithmic potential -log r_ch is a constant plus (1/2)Σ_{m≥1} w^m/m at w<1. The constant multiplies the same pair mass for projections, and the log singularity is integrable. For 0<p<2 the negative potential -r_ch^p is a constant plus a positive multiple of Σ_{m≥1}(-1)^{m+1} binom(p/2,m) w^m, whose coefficients are positive (binomial theorem); for p=2 it is a constant plus a positive multiple of w. These are bounded, and comparison is strict for distinct projections. The opposite sign means that the harmonic kernel maximizes the *unsigned* distance-power energy, which at p=1 gives minimal expected squared cap discrepancy on the sphere by Stolarsky's invariance principle. Borda–Grabner–Matzke recall this exact principle in arXiv:2308.06216, §2.3. No assertion is made about the mean unsquared discrepancy.

**Green kernel.** The positive Laplace–Beltrami operator on radial functions has the known expression
Δ=-4κ² W(z)^{-1}(Q(z) d/dz)',
W(z)=(1-z)^α(1+z)^β, Q(z)=(1-z)^{α+1}(1+z)^{β+1}.
The normalized Green kernel G satisfies ΔG=δ_y-1 and is invariant by uniqueness. On the interior away from z=1, (QG')'=W/(4κ²). The flux QG' has a finite limit at -1, since W is integrable there. This limit is zero: take a smooth radial test φ(z) equal to 1 near -1 and 0 near 1. It is a smooth function on the manifold because z is an affine function of the first-degree zonal eigenfunction. Testing ΔG=δ_y-1 against φ gives -∫φ dν. Integrating the radial formula by parts over the compact support of φ' gives the same -∫φ dν minus (4κ²/Z) times the flux limit, with Z=∫W. Thus the limit vanishes. In particular, for 0<x=1-z<2,
G'(1-x)=1/(4κ²x) ∫_0^1 u^β [u+2(1-u)/x]^α du.     (10)
This comes from integrating the ODE from -1 and substituting y=-1+(2-x)u in its numerator.

For the lazy moment variable w=1-ηx, set A=u+2η(1-u)>0 and r=u/A∈[0,1]. Equation (10) becomes
G'(z)=(η/(4κ²))∫_0^1 u^β A^α (1-rw)^α/(1-w)^{α+1} du.
For 0≤w<1 the quotient equals
exp[Σ_{k≥1}(1+α(1-r^k))w^k/k].
Each coefficient in the exponent is strictly positive because α≥-1/2 and 0≤r≤1. Exponentiation produces a power series in w with nonnegative coefficients and constant term 1. For example expand exp as its positive series, and expand the finite or infinite power series products by nonnegative Cauchy products. Since A is bounded above and away from zero uniformly on [0,1], and β>-1, integration coefficient by coefficient is legitimate by monotone convergence; for each fixed w<1 the quotient is uniformly bounded in u. Thus G'(z)=Σ_{m≥0}g_m w^m with all g_m≥0 and g_0>0. This identity also defines the derivative continuously for w down to 0 even when w=0 is outside the physical range of z. As dw/dz=η, integration in w gives G(z)=C+Σ_{m≥0}g_m w^{m+1}/[η(m+1)] for a real constant C, valid throughout the actual manifold range. The integration can be justified on compact subintervals w<1 by monotone convergence or locally uniform power-series convergence. The Green singularity is integrable: (10) is O(x^{-α-1}) if α≥0 (hence G is O(x^{-α}) for α>0 and logarithmic for α=0). For the circle α=β=-1/2, use the form x^{-α-1}∫_0^1 u^β[ux+2(1-u)]^α du; the beta integral bounds this by O(x^{-1/2}), hence G bounded. At -1 the formula or regularity gives finite values. Therefore all expected Green energies here are finite. The constant C again cancels at fixed projection rank, and g_0>0 ensures strict inequality. This establishes actual Green-potential optimality, rather than an asymptotic analogue.

Theorem 1 follows. The discrete rearrangement lemma also shows that many further analytic radial repulsions with nonnegative shifted-moment coefficients share this finite optimality, without any assumption about explicit Jacobi integral evaluation.

## 5. Technical and priority caveats

The only horizon limit in the principal sphere proof is the elementary positive series for the Riesz/log potential. The spectral comparison itself at every m is finite-support for every fixed-rank projection kernel: P^m1_A is supported within distance m of A. One may implement the proof using finite sums and finite decreasing-value lists, so the earlier heat-semigroup/Gronwall machinery is not necessary.

A literal reading of “larger” in the original conjecture as strict for every s≥0 would be false at s≥D+2 for nontrivial projection ranks, since all competing expected energies are then +∞. The intended minimizing claim is mathematically correct in extended reals, with strictness exactly whenever the energy is finite (and the kernel differs).

The manuscript resolves the exact published sphere conjecture and supplies genuine strengthening to projective spaces, Green energies and a general class of positive expansions. It does not assert that the harmonic ensemble is globally best among arbitrary random or deterministic point processes, and it makes no mistaken comparison with the spherical ensemble. Specialist external review is advisable; internal mathematical audits are not formal verification or community endorsement.

## References and reproducibility pointers

- Beltrán–Marzo–Ortega-Cerdà (2016): https://arxiv.org/abs/1511.02535 ; https://arxiv.org/pdf/1511.02535v2 (Conj.1 p14, §2.2; Thm.7 p13).
- Møller–Nielsen–Porcu–Rubak (2018): https://arxiv.org/abs/1607.03675 ; https://projecteuclid.org/journals/bernoulli/volume-24/issue-2/Determinantal-point-process-models-on-the-sphere/10.3150/16-BEJ896.full (Thm.4.4).
- Anderson–Dostert–Grabner–Matzke–Stepaniuk (2023): https://arxiv.org/abs/2204.04015 (Jacobi data, projective Green kernels).
- Borda–Grabner–Matzke: https://arxiv.org/abs/2308.06216 (negative-order energy and squared discrepancy).
- Brauchart–Grabner (2026), *Hyperuniform Point Sets on Projective Spaces*, DOI 10.1007/s00365-026-09755-6 (hyperuniformity and harmonic ensemble, not the finite expected-potential comparison).

No external correspondence, claims of novelty certification, native compilation or publication have been done in preparing this revised manuscript. 


### Additional specialist literature checks (December 9, 2026)

The rearrangement method has established relatives, which deserve credit. A. R. Pruss, *Symmetrization inequalities for difference equations on graphs*, Adv. Appl. Math. 22 (1999), 338–370, studies discrete Steiner rearrangements on graph products including integer lines, cycles and regular trees, and covers heat-type operators; its stated setting does not supply the present varying atom masses and aligned fractional-prefix bound. S. Gupta, *Symmetrization inequalities on one-dimensional integer lattice*, arXiv:2204.11647, Potential Analysis 64 (2026), develops a weighted edge-gradient Pólya–Szegő inequality on the half-line, but the rearrangement itself preserves counting cardinality (see §2 lines146–164), not the unequal harmonic dimensions. S. Steinerberger, *Discrete rearrangements and the Pólya–Szegő inequality on graphs*, Studia Math. 274 (2024), 269–286, arXiv:2209.06765v2, Thms.2–4 relates nested edge/vertex-isoperimetric minimizers to gradient rearrangement inequalities; the primary statements use unweighted counts and do not give this fractional aligned lazy-step comparison. These are related methods, not claims of novelty for rearrangement in general. The exact application to DPP spectral dimensions and finite expected energy remains not located in these sources. The 2026 article *Points on SO(3) with low logarithmic energy*, DOI 10.1007/s00365-026-09748-5, analyzes expected harmonic-ensemble energy and other construction methods, not comparison of all exact-rank invariant projections; Brauchart–Grabner's 2026 article DOI 10.1007/s00365-026-09755-6 studies hyperuniformity. Expanded exact statement searches did not locate a direct all-s theorem. 
Current registry check: MathDB problem 331729, https://mathdb.com/p/331729/optimality-conjecture-for-the-harmonic-kernel-in-riesz-energ , still displays the exact weak all-s expected-energy inequality, 0 posted solutions, and no progress summary (never refreshed) on December 9, 2026. This supports but does not establish novelty. Source then is the actual 2016 paper, not the registry. Additional Green source §2.5 and Lemma 2.20 proof explicitly uses normalized σ and ΔG=δ−1; our normalization is faithful.

The independently reviewed [spherical heat and fractional Green supplement](HEAT-FRACTIONAL-GREEN.md) extends the moment comparison to these actual intrinsic pair potentials on spheres.
