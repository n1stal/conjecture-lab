# A disconnected set of Riesz exponents for uniform minimization on the sphere

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

Complete negative answer to Peter Grabner, Question 5.1 in *Open problems UP24* (Manskova, arXiv:2504.04845v1). Pure exact mathematical proof, no numerical computations.

## Primary scope and statement

Primary source: https://arxiv.org/pdf/2504.04845v1, dated 7 April 2025, collected open problems from the 2024 Sofia UP24 conference. Section 5, PDF p9 (printed p10), lines 512–535. Let Ω be a sphere S^d or projective space FP^d with a distance ρ equivalent to the geodesic distance; the question asks whether, if the uniform probability σ minimizes the Riesz s* energy for some s*>0, it also minimizes every Riesz s energy for s*<s<d. The preceding discussion explicitly asks whether the set of minimizing exponents S(Ω) is necessarily connected. Section 1, p1, defines K_s(r)=1/(s r^s) for s≠0, K_0(r)=−log r. For positive s, the scalar 1/s is irrelevant to minimization.

The exact hypothesis is a distance equivalent to geodesic, not only the two canonical chordal and geodesic distances. Our counterexample is a rotationally invariant genuine metric, even bilipschitz equivalent to geodesic distance, on the actual sphere S². This answers the literal stated universal question; it does not assert failure for the ordinary chordal or ordinary geodesic metric. We prove the stronger disconnectedness claim: uniform minimization holds at s=1/2 and s=1 but fails at s=3/4, all within (0,2).

## 1. The explicit metric

Write r=||x−y|| for ordinary Euclidean chordal distance, t=x·y=1−r²/2 on S². Fix ε=1/20 and δ=1/10^9. For x≠y define

K(t)=1+εt+δ r^(−1/2),   ρ(x,y)=K(t)^(−2),

and set ρ(x,x)=0. The denominator is strictly positive since 1+εt≥1−ε>0. Let H(r)=δ+(1+ε−εr²/2)√r for 0≤r≤2. Then ρ=f(r)=r/H(r)² including the continuous diagonal value f(0)=0.

The function f is strictly increasing for 0<r≤2 because K(r)=1+ε−εr²/2+δ r^(−1/2) is strictly decreasing and positive. Also

H'(r)=r^(−1/2)[(1+ε)/2−5εr²/4]
≥r^(−1/2)(1−9ε)/2>0,

so f(r)/r=1/H(r)² is decreasing. Extend f constantly for r≥2, preserving monotonicity and the nonincreasing ratio f(r)/r. For a,b>0, this ratio property implies

f(a+b)≤a f(a)/a+b f(b)/b=f(a)+f(b).

The cases a=0 or b=0 are equalities. Since the chordal metric satisfies the triangle inequality, monotonicity and subadditivity give ρ(x,z)≤ρ(x,y)+ρ(y,z); symmetry and positive separation are immediate. Thus ρ is a genuine metric. Moreover δ≤H(r)≤H(2) for 0≤r≤2, so H(2)^(−2)r≤ρ≤δ^(−2)r. The chordal distance r=2 sin(θ/2) is between (2/π)θ and θ for geodesic angle θ∈[0,π]. Hence the metric is bilipschitz equivalent to geodesic, and invariant under all orthogonal transformations.

The singular kernel K(t) has order r^(−1/2), and ρ^(−s)=K(t)^(2s) for x≠y. Set the singular values on the diagonal to +∞ in the positive-exponent energy. Haar energies at the three exponents below are all finite, because the spherical radial distribution is (r/2)dr for 0≤r≤2; powers r^(−q/2) with q=1,3/2,2 are integrable.

## 2. Uniform minimization at s=1/2 and s=1

For 0≤a<1 let

K_a(t)=1+εt+δ(2−2at)^(−1/4).

It is a continuous bounded kernel on S². The binomial expansion of (2−2at)^(−1/4) has nonnegative coefficients in powers of t and converges absolutely and uniformly for |t|≤1. Consequently K_a(t) and K_a(t)² have nonnegative coefficients in such uniformly absolutely convergent series (by Cauchy product).

For any finite real signed measure ν on S² and integer j≥0,

∫∫(x·y)^j dν(x)dν(y)=||∫ x^(⊗j)dν(x)||²≥0,

with j=0 interpreted as the square total mass. Termwise integration is legitimate for the bounded uniformly absolutely convergent series. Both kernels thus are positive definite for signed measures. Their σ-potentials are constants because they depend only on x·y and σ is rotation invariant. For an arbitrary Borel probability μ, put ν=μ−σ; expanding the bounded double integrals and canceling the cross term by constancy of potential gives, for q=1 or 2,

∫∫K_a(x·y)^q dμ(x)dμ(y)−∫∫K_a(x·y)^q dσ(x)dσ(y)
=∫∫K_a(x·y)^q dν(x)dν(y)≥0.

Let a→1 through a sequence in [0,1). For t<1, K_a→K. When t≥0 the regularized inverse power is at most its limit; when t<0 the ratio of the regularized inverse power to the limiting one is at most 2^(1/4)<2 (since 2≤2−2at and 2−2t≤4). Positivity of 1+εt gives 0<K_a≤2K away from the diagonal. If μ has finite K^q energy, its product measure gives zero mass to the diagonal, and dominated convergence applies with majorant 2^q K^q; likewise for σ. If μ has infinite energy, it cannot beat finite-energy σ. We conclude both q=1 and q=2 energies are minimized globally by σ, i.e. 1/2 and 1 lie in S(Ω).

## 3. A strictly negative degree-three mode at s=3/4

Put P(t)=P_3(t)=(5t³−3t)/2, the third Legendre polynomial, and L(t)=K(t)^(3/2). We will show the exact sign

J=∫_(−1)^1 P(t)L(t)dt<0.

First discard the δ term. Write A(t)=1+εt. Rodrigues' formula here is directly verified by differentiating (t²−1)^3 three times:

P(t)=(1/48)(d³/dt³)(t²−1)^3.

The polynomial and its first two derivatives vanish at t=±1. Three integrations by parts give

J_0=∫ P(t) A(t)^(3/2)dt
   =(1/48)∫ (1−t²)^3 [A(t)^(3/2)]'''dt.

The third derivative is −(3/8)ε³ A(t)^(−3/2). In particular J_0<0. To get an explicit rational margin, note A(t)≤21/20 and (21/20)^(3/2)<2. On |t|≤1/2, (1−t²)^3≥27/64; this interval has length one. Therefore

J_0<− (1/128)(1/8000)(1/2)(27/64)
    =−27/131072000.

Now control the positive singular perturbation. Put B(t)=δ r^(−1/2) for t<1. The mean value or elementary integral formula and √(A+B)≤√A+√B yield

0≤(A+B)^(3/2)−A^(3/2)
≤(3/2)B√(A+B)
≤(3/2)(B√A+B^(3/2)).

Here √A<2 and |P(t)|≤1 on [−1,1] (check the two stationary points t=±1/√5 and endpoints). Changing variables t=1−r²/2, dt=−r dr gives

∫_(−1)^1 r^(−1/2)dt = (2/3) 2^(3/2) <2,
∫_(−1)^1 r^(−3/4)dt = (4/5) 2^(5/4) <2.

These strict inequalities follow by squaring, respectively taking fourth powers. Hence

|J−J_0| < (3/2)(4δ+2δ^(3/2))≤9δ=9/10^9.

The exact arithmetic 9·131072000=1179648000<27000000000=27·10^9 shows 9/10^9<27/131072000. Consequently J<0. All integrals converge with the actual diagonal singularity; no numerical quadrature or approximated sign is needed.

## 4. A smooth probability beating the uniform measure

Fix a unit vector e and set h(x)=P(x·e). We have |h|≤1 and ∫h dσ=0 by oddness and invariance. The probability μ with density 1+h/2 relative to σ is positive and finite-energy since its density is bounded between 1/2 and 3/2. The potential of σ for L is constant and finite, so the energy difference is exactly

I_L(μ)−I_L(σ)=(1/4)∫∫L(x·y)h(x)h(y)dσ(x)dσ(y).

For completeness the needed degree-three zonal diagonalization can be proved directly (no reliance on a theorem for singular kernels). Fix x, let c=x·e and t=x·y; conditional on t, Haar direction y=t x+√(1−t²)u with u uniformly distributed over the unit circle in x^⊥. The variable t has uniform distribution dt/2 on [−1,1] from spherical coordinates. Thus y·e=t c+√(1−t²)√(1−c²) cosφ with φ uniform in [0,2π]; this includes c=±1 by setting the second term zero. Average first and third powers in φ, using E cosφ=E cos³φ=0 and E cos²φ=1/2:

E(y·e | t)=tc,
E((y·e)³ | t)=t³c³+(3/2)tc(1−t²)(1−c²).

Substituting into P=(5t³−3t)/2 and simplifying gives E[h(y)|t]=P(t)P(c)=P(t)h(x). Since L is integrable in t, Fubini applies with bounded h. Therefore

∫ L(x·y)h(y)dσ(y)=(J/2)h(x),

and

I_L(μ)−I_L(σ)=(J/8)∫ h² dσ <0.

The last integral is positive because h is continuous, nonzero at e, and σ gives positive mass to every open cap. This is an explicit smooth perturbation certifying failure of uniform minimization at s=3/4. The factor 1/s in the original Riesz kernel does not change the sign.

Thus for this genuine invariant metric on S² we have 1/2∈S(Ω), 1∈S(Ω), 3/4∉S(Ω). The answer to Question 5.1 is no, and S(Ω) need not be connected.

## Related work / priority

Primary source's [1] is Bilyk–Grabner, *Positive definite singular kernels on two-point homogeneous spaces*, arXiv:2410.22104; their positive-definite products and exponent propagation for s*≤0 are relevant, and our proof uses the standard positive-definite power-series and product facts independently. In particular there is no conflict with propagation by integer multiples of a positive exponent. The gap comes from the fractional power 3/2, whose third binomial coefficient is negative.

Searched exact original Question 5.1 wording, UP24 Grabner Riesz minimizer/exponent connectedness, general equivalent-metric counterexamples and registry phrases (Conjectures.io, Palomar, aiXiv, TrureTuring, Left to Solve) on 9 December 2026. Results primarily returned the original question and the Bilyk–Grabner source; no exact prior counterexample found. This screen is provisional, not a guarantee of novelty. Do not conflate with UP24 §4 Problem 4.2 on flat tori, already resolved for the specified α∈[1,2] range in arXiv:2609.05622. No compiler or publication/outreach.

---

## Strengthening: arbitrarily many components of Grabner's minimizing-exponent set

This is a separate extension of the explicit audited two-component counterexample, not needed to answer UP24 Q5.1. Both independent mathematical audits passed.

**Theorem.** For every integer m≥2 there is a rotationally invariant metric ρ_m on the ordinary sphere S², bilipschitz equivalent to geodesic distance, for which the set of Riesz exponents s∈(0,2) at which uniform surface measure minimizes the energy has at least m connected components.

Choose a=1/m, ε=1/(10m), and K_δ(t)=1+εt+δr^(−a) for t=x·y<1, r=√(2−2t), δ∈(0,1]. Define ρ_m(x,y)=K_δ(t)^(−1/a) for x≠y and zero on the diagonal. For a choice of δ sufficiently small, specified below, this is the desired metric.

Indeed set H(r)=δ+(1+ε−εr²/2)r^a. Then ρ_m=f(r)=r/H(r)^(1/a), increasing because K_δ(r) is decreasing. Moreover
  H'(r)=r^(a−1)[a(1+ε)−ε(a+2)r²/2]≥r^(a−1)[a−ε(a+4)]>0
for 0<r≤2. The final inequality uses ε=1/(10m)<1/(1+4m)=a/(a+4). So f(r)/r is decreasing; constant extension and the subadditivity argument from the explicit example give a metric. Bounds H(2)^(−1/a)r≤ρ_m≤δ^(−1/a)r prove bilipschitz equivalence. Invariance follows from dependence on t.

For every positive integer q=1,…,m, the kernel ρ_m^(−qa)=K_δ^q is positive definite in the regularized, integrable sense. Replace r^(−a) by (2−2bt)^(−a/2) for 0≤b<1. The resulting K has a uniformly convergent nonnegative-coefficient series in t; its positive integer powers retain this property. Integrating signed measures uses ∫∫t^n dνdν=||∫x^(⊗n)dν||². Haar potential constant, so it minimizes each regularized energy. Let b→1. The same domination as before holds with factor 2^(a/2)≤2 for the inverse-power term and hence the full kernel. For q≤m, aq≤1, so Haar's limiting energy is finite (radial density r dr/2). Every finite-energy competitor is dominated off-diagonal, with infinite-energy competitors trivial. Thus a,2a,…,ma all belong to the minimizing-exponent set.

For each j=1,…,m−1 put q_j=j+1/2, n_j=j+2. The Legendre polynomial P_n has Rodrigues formula. Integrating by parts n_j times, without boundary terms because (t²−1)^n and derivatives through order n−1 vanish at ±1, gives
  ∫_(−1)^1 P_{n_j}(t)(1+εt)^{q_j}dt
  = (1/(2^{n_j} n_j!)) ∫ (1−t²)^{n_j} (d^{n_j}/dt^{n_j})(1+εt)^{q_j}dt <0.
The derivative has sign given by q_j(q_j−1)…(q_j−j−1), precisely one negative factor (last = −1/2); the remaining factors and ε^{n_j}(1+εt)^{q_j−n_j} are positive.

As δ↓0, each ∫ P_{n_j}(t) K_δ(t)^{q_j} dt converges to this strictly negative number by dominated convergence: P_{n_j} bounded, K_δ≤1+ε+r^(−a), and aq_j<1<2, so (1+ε+r^(−a))^{q_j} integrable in dt (using dt=r dr). There are finitely many j, so one fixed δ>0 small enough keeps all these coefficients strictly negative.

For each such j, uniform measure cannot minimize ρ_m^(−q_j a). Indeed fix e∈S², h_j(x)=P_{n_j}(x·e). This real continuous spherical harmonic has zero Haar integral and strictly positive L² norm; choose a sufficiently small nonzero η_j so 1+η_j h_j is everywhere positive. The probability with that density is finite energy. The standard Funk–Hecke identity on S² gives, for any integrable zonal L on [−1,1],
  ∫ L(x·y) h_j(y)dσ(y) = (1/2)(∫ L(t)P_{n_j}(t)dt) h_j(x).
For a weakly singular L it follows from the bounded identity by truncation and integrability since h_j bounded. The bounded identity itself follows by averaging the zonal degree-n spherical harmonic over the circle x·y=t: the Legendre addition theorem (or invariant one-dimensional zonal harmonic line with value at e) gives P_n(t)P_n(x·e). Subtracting energies of σ and the perturbed law cancels the constant Haar potential's linear term. The quadratic term is η_j²/2 times the negative Legendre coefficient times ||h_j||², strictly negative.

Consequently the m ordered included exponents a,2a,…,ma are separated consecutively by the m−1 excluded exponents (j+1/2)a. Each pair of adjacent included exponents lies in different connected components of the subset of ℝ. This proves at least m components; all exponents are ≤1<2. The result does not claim one metric has infinitely many components, nor failure for the canonical chordal/geodesic metrics.
