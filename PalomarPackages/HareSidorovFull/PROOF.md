# Sharp lower bounds on all Pisot conjugates

**Jaime Nistal**, with OpenAI Codex (AI research and formalization contributor).

This proves all three parts of [Hare–Sidorov, Conjecture 1.1](https://arxiv.org/html/2010.01511#S1), without restriction on degree. The first and third clauses were developed in the original [Lean PR #177647](https://github.com/lefttosolve2/open-math-agents/pull/177647) (statement by @max-otc). The new middle-interval proof uses reciprocal traces, a finite Schur contraction chain, and exact rational polynomial sign certificates. We also verify that the original proposed constants are attained in every interval.

## The theorem

Let q>1 be a real algebraic integer whose other conjugates have modulus less than one. Every conjugate z satisfies:

- if 1<q<2, |z|≥(√5−1)/2;
- if 2<q<3, |z|≥c₂, where c₂ is the minimum modulus of a root of x⁴−3x³+x²−2x−1;
- if m≥3 is an integer and m<q<m+1, |z|≥(m+1−√(m²+2m−3))/2.

All three bounds are sharp, as the original authors' extremal examples show and our Lean development verifies.

## 1. The first and third assertions

Write M=2 in the first case and M=m+1 in the second. Suppose a nontrivial conjugate z violates the given bound; set u=1/|z|. Then u>(1+√5)/2 when M=2, and u>(M+√(M²−4))/2 for M≥4. In either case q<u², q<2u. The norm is a nonzero integer with absolute value ≤q/u<2, so q is a unit. Since a nonreal root would have its conjugate also as a root, the norm would be ≤q/u²<1, a contradiction. Thus z=±1/u.

The remaining conjugates w have modulus <1 and inverse-modulus product B=q/u≥1. For a,b≥1, ab−1/(ab)−(a−1/a)−(b−1/b)=(a−1)(b−1)(ab−1)/(ab)≥0. By iteration, with a=1/|w|, the sum of a−1/a is bounded by B−1/B. Their first reciprocal trace losses L=∑Re(w−1/w) therefore satisfy |L|≤B−1/B. Similarly the second losses K=∑Re(w²−1/w²) satisfy |K|≤B²−1/B².

Because q and its inverse are algebraic integers, the trace differences b=∑(v−1/v) and c=∑(v²−1/v²) over all conjugates are integers. Newton's first two identities give c≡b (mod 2).

If z=+1/u, then b=q−1/q−u+1/u+L. Its lower and upper bounds are (q−u)(1−1/q)(1−1/u) and (q−u)(1+1/q)(1+1/u). The upper bound is <1: for M=2 use the endpoints q=2 and u=1.618 (the expression is increasing in q and decreasing in u); for M≥4, q−u<1/u<1/3 and both factors <4/3. Therefore b=0 and q=u. The norm identity forces the remaining root list empty. But q+1/q is the integer trace, strictly between M and M+1 in both windows, impossible.

If z=−1/u then b lies between 2u−2/u and 2q−2/q, by the same loss inequality. For M=2 this places b strictly between 2 and 3. For M≥5 the lower bound exceeds 2M−1 and the upper is <2M. Thus only M=4 remains. Here b=7.

In this last case u>3.732 and q<3.87: indeed q−1/q+u−1/u−(q/u−u/q) is increasing in q and u within this window, and at q=3.87,u=3.732 it already exceeds 7. The second trace satisfies c≥0 because q≥u and q²−1/q²−u²+1/u²≥B²−1/B².

For each residual root w, put a=1/|w|, h=a+1/a, t=Re(w)/|w|. Then 2≤h≤4 and
Re(w²−w⁻²)−8Re(w−w⁻¹)=(a−1/a)(8t−h(2t²−1))≤6(a−1/a).
The scalar bound follows by squaring h t−2 and using (h−2)(h−4)≤0. Summing, K−8L≤6(B−1/B).
Using b=7,
c ≤ q²−q⁻²−u²+u⁻²−8(q−q⁻¹+u−u⁻¹)+56+6(q/u−u/q) < 1.
The last inequality holds for 3.732≤q,u<3.87, as the exact rational endpoint polynomial certificate in the Lean proof shows. Alternatively it follows by monotonicity in q,u: the derivative in q is 2q+2/q³−8−8/q²+6/u+6u/q², positive in this box; the derivative in u is −2u−2/u³−8−8/u²−6q/u²−6/q, negative. Thus substitute q=387/100 and u=933/250, and check strictly <1 by rational arithmetic. Since c is an integer in [0,1), c=0. The required parity c≡b (mod 2) contradicts b=7.

This proves the first and third assertions.

## 2. The exact middle-interval constant

Set W(c)=c⁴+3c³+c²+2c−1 and V(a)=a⁴+2a³−a²+3a−1.

The intermediate value theorem, with exact rational endpoint evaluations, gives positive roots a₀,c₀ satisfying

0.34114 ≤ a₀ ≤ 0.34115,
0.358434 ≤ c₀ ≤ 0.358435,
V(a₀)=W(c₀)=0.

The latter is exactly the source's c₂. Indeed, −c₀ is a root of x⁴−3x³+x²−2x−1. Any root w of that quartic satisfies

1=|w⁴−3w³+w²−2w| ≤ |w|⁴+3|w|³+|w|²+2|w|.

Since W is strictly increasing on the nonnegative reals, |w|≥c₀. Thus the minimum is attained.

## 3. Reciprocal-trace reduction

Assume q∈(2,3) and a conjugate z has c=|z|<c₀. Its modulus is positive because the minimal polynomial has nonzero constant coefficient. Put u=1/c. The isolated root bound implies u>2.7899. Consequently q<2u and q<u². The norm and conjugate-pair arguments in Section 1 show that q is a unit and z is real. The remaining roots have inverse-modulus product B=q/u≥1; in particular c≥1/3.

For j=1,2,3 use the integer traces b_j=Σ_v(v^j−v^(−j)), summing over all roots. Newton's identities give b₂≡b₁ (mod 2), b₃≡b₁ (mod 3). The product-loss bound gives residual losses of magnitude at most B^j−B^(−j).

If z=+1/u, the first trace bounds from Section 1 force b₁=0, q=u and no residual roots. The integer trace q+1/q lies strictly between 3 and 4, impossible. The needed upper bound <1 is verified on u≤q≤3, u≥2.7899 by exact polynomial arithmetic.

Hence z=−1/u. The first loss bounds give 2u−2/u≤b₁≤2q−2/q. They force b₁=5, then u≤2.851. For the second trace,

0 ≤ b₂ ≤ q²−q⁻²−u²+u⁻²+B²−B⁻² < 2.

The last strict inequality holds on the rational box 2.7899≤u≤2.851, u≤q≤3. Integer parity forces b₂=1. The upper bound is <1 when q≤2.9, so q>2.9.

The third trace has bounds

45 < q³−q⁻³+u³−u⁻³−B³+B⁻³ ≤ b₃
   ≤ q³−q⁻³+u³−u⁻³+B³−B⁻³ < 52.

With b₃≡5 (mod 3), only b₃=47 or 50 are possible. These inequalities are exact polynomial sign calculations after clearing positive denominators; see TraceBounds.lean and TraceM2.lean.

Let P be the monic integral minimal polynomial, P* its reverse, and ε=P(0)=±1. The formal expansion of F(t)=εP(t)/P*(t) has constant 1. Its logarithmic derivative is Σ_{j≥1} b_j t^(j−1), by expanding the root and reciprocal-root products. Newton's identities yield

F(t)=1+5t+13t²+b t³+O(t⁴),  b∈{39,40}.

The Lean proof verifies the four exact numerator/denominator coefficient equations, not an assumed analytic series convergence.

## 4. The Schur contraction

Put a=1/q, with 1/3≤a≤10/29, and define

g(t)=((a−t)/(1−at))F(t).

Factoring P=(X−q)Q gives g=−εQ/Q* after cancellation. Every root of Q is in the open disk, so Q* has no zero on the closed disk. Q has real coefficients, and the reciprocal identity and complex conjugation give |Q*|=|Q| on the unit circle. The maximum modulus principle shows that g is holomorphic and |g|≤1 on the disk. It retains the zero g(−c)=0.

For a holomorphic disk contraction f with real p=f(0) and |p|<1, its Schur transform

(f(t)−p)/(t(1−p f(t)))

extends holomorphically at zero and is again contractive by the disk automorphism and Schwarz lemma. If |p|=1 the maximum modulus principle forces f constant. For a rational input A/B with real coefficients, the transform is the quotient of (A−pB)/X by B−pA. These are exact polynomial recurrences.

Apply three transforms to g, starting with p₀=a. Its first four coefficients are

a,
a²+5a−1,
a³+5a²+12a−5,
a⁴+5a³+12a²+ab−5a−13.

The resulting Schur parameters are

p₁=(a²+5a−1)/(1−a²),

p₂=−(5a⁴+12a³+13a−5)/(5a(2a²+5a−2)),

p₃=(25a⁶+125a⁵−10a⁴b+469a⁴−25a³b+720a³+10a²b−469a²+125a−25)/(T(a)U(a)),

where T(a)=5a³+7a²−18a+5 and U(a)=5a³+17a²+8a−5.

On the a interval, T,U and 2a²+5a−2 are negative and −1<p₁,p₂<1. Thus all three transforms are permitted and |p₃|≤1.

If b=40, exact simplification gives

p₃−1=5a(a⁴−6a²+5a−1)/(TU)>0,

contradiction. Hence b=39. In that case p₃−1=5aV(a)/(TU); since p₃≤1, V(a)≤0, and strict monotonicity of V on the relevant interval gives a≤a₀. Also

p₃+1=(2a²+5a−2)(25a⁴+60a³−51a²−65a+25)/(TU),

which is negative for a≤0.3359. Consequently 0.3359<a≤a₀<0.342.

## 5. The interpolation obstruction

For p,r∈[−1,1] and 0<c<1 put S_p(r)=(p−cr)/(1−pcr). This maps [−1,1] into itself and is nonincreasing in r. The inverse Schur identity at t=−c expresses the current value as S_p of the next value. If |p₃|=1 the last Schur function is constant and the same identity holds with any next value. Four successive inverse steps preserve the lower bound:

0=g(−c) ≥ S_a(S_{p₁}(S_{p₂}(S_{p₃}(−1)))).

But the right side is strictly positive. Clearing denominators writes that composition as N(a,c)/D(a,c), with both explicit polynomials in SchurAlgebraFast.lean. The denominator D is positive on [0.3359,0.342]×[1/3,0.359]. A polynomial identity shows N(a₀,c₀)=0 whenever V(a₀)=W(c₀)=0: (1+a c)N(a,c) belongs to the polynomial ideal generated by V and W.

The exact divided differences

N(a,c)−N(a,d)=(d−c)J(a,c,d),
N(a,c)−N(b,c)=(b−a)K(a,b,c)

are polynomial identities. J is strictly positive on [0.3359,0.342]×[1/3,0.359]²; K is strictly positive on [0.3359,0.342]²×[0.35843,0.35844]. Each sign is certified by exact rational affine-rescaling of the box to [0,1]^d. The expanded polynomial is rewritten as a positive rational constant plus terms with nonnegative rational coefficients multiplying monomials or one minus monomials. Lean verifies each identity by ring normalization and each summand nonnegative. A small example is

−T(1/3+t/87)=7780/219501+(5/658503)(1−t³)+(4/2523)(1−t²)+(35/261)t

for 0≤t≤1. The larger certificates are in SchurAlgebraFast.lean and TraceBounds.lean; they do not use floating-point arithmetic.

Since a≤a₀ and c<c₀,

N(a,c)>N(a,c₀)≥N(a₀,c₀)=0.

Thus the inverse Schur lower bound is positive, contradicting g(−c)=0. This proves the complete middle-interval assertion.

## 6. Sharpness in every interval

The golden ratio, with irreducible polynomial x²−x−1, attains the first bound.

For m≥3 the quadratic x²−(m+1)x+1 has dominant root in (m,m+1) and the other root equal to the proposed bound. Its discriminant (m+1)²−4 lies strictly between consecutive squares, so it is irreducible.

For the middle interval use q₀=1/a₀ and c₀ from Section 2. The equations give P(q₀)=P(−c₀)=0 for P=x⁴−3x³+x²−2x−1. The other two roots have real sum 3−q₀+c₀ and product 1/(q₀c₀). The rational root isolation gives product strictly between zero and one and negative discriminant; they are a nonreal pair of modulus below one. The large root q₀ is simple and lies in (2,3). A nonconstant monic integral factor not containing q₀ would have every root in the disk and constant coefficient strictly between zero and one in absolute value, impossible. Hence P is the minimal polynomial and q₀ is Pisot. Its conjugate −c₀ attains the exact bound.

The original authors' witnesses, including their minimal-polynomial and Pisot properties, are verified in SharpQuadratics.lean and PisotExtremal.lean.

## 7. Verification and provenance

Solution.lean contains the complete three-clause theorem and a separate sharpness theorem, with no degree restriction. The middle constant is the exact attained minimum of root moduli, not a rounded decimal. The proof uses Lean 4.36.0 and pinned Mathlib, with only propext, Classical.choice, Quot.sound. The separate Challenge.lean contains the two deliberate comparator stubs.

Hare and Sidorov's 2020 preprint poses all three assertions; the 2021 journal version has [DOI 10.1142/S1793042121500378](https://doi.org/10.1142/S1793042121500378). Their partial results include nonreal and nonunit cases, simple Parry numbers, and many finite-degree cases. Wu-Yi Pan's 2025 [paper](https://doi.org/10.1142/S1793042125500630) narrows potential exceptions in (1,2) to a finite set, but does not prove absence. Literature searches on December 2, 2026 found no earlier full proof. Such searches cannot guarantee exhaustive coverage.

The original source proposed the sharpness examples; we claim the lower-bound proof and the machine-checked sharpness verification, not invention of those examples. Independent AI audits and Lean verification are not human peer review or endorsement.
