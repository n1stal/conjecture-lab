# Failure of fixed-point iteration to approach the maximal QSP solution, even modulo periods

4 December 2026. Complete mathematical proof and ordinary-kernel verified physical theorem; grouped source-only replay passed all 63 modules. This is a companion to the strict arbitrary-small-norm undamped Newton obstruction, not a separate publication count. It concerns convergence to the positive outer-factor maximal solution; it does not assert failure of every possible representation or residual divergence.

## 1. Exact statement and scope

For some strictly admissible real even polynomial of exact degree six, the zero-start symmetric-QSP fixed-point iteration of Dong–Lin–Ni–Wang fails to approach the maximal solution, even after phase periods are identified. Equivalently, its complete symmetric SU(2) matrix polynomial does not converge to the maximal complete matrix polynomial. There is an explicit connected one-parameter family containing such a counterexample. We prove existence through disjoint open attraction basins and one exactly certified finite winding event. The selected counterexample parameter is not claimed to be the endpoint of the family; the endpoint is a winding witness. This assertion does not rule out convergence of the residual to zero via a physically nonmaximal solution.

Primary scope: Dong, Lin, Ni and Wang, *Infinite quantum signal processing*, Quantum 8 (2024), 1558, DOI [10.22331/q-2024-12-10-1558](https://doi.org/10.22331/q-2024-12-10-1558), [arXiv:2209.10162v3](https://arxiv.org/abs/2209.10162v3), Algorithm 1 and Theorem 6 (known coefficient ℓ¹ ball), Lin's [ICM survey §9](https://arxiv.org/abs/2510.00443v2), and [OQP A38](https://openquantumproblems.com/p/A38) asking the same maximal-convergence question for FPI as for Newton. The canonical complementary-pair characterization is Wang–Dong–Lin, Quantum 6 (2022), 850, [arXiv:2110.04993v2](https://arxiv.org/abs/2110.04993v2), Theorem 1, Theorem 4 and §4.2 (inside-root maximal solution). Prior numerical FPI failures in coherent regimes are explicitly documented by Dong et al. [arXiv:2307.12468v1](https://arxiv.org/abs/2307.12468v1), Fig.1, and Ni–Ying [arXiv:2410.06409](https://arxiv.org/abs/2410.06409). We do not claim first observation of failure or exhaustive priority. The exact maximal-branch failure proof given here is different from a finite numerical residual trace.

We use the imaginary response convention of the actual iteration. Write p=2Φ for the doubled reduced phase vector. Let m=3, t=cos(2θ). The target polynomial has reduced Chebyshev coefficients c_j of T_(2j)(x). Write F(p) for the actual coefficient map at reduced phases p/2. The actual zero-start iteration is

    p^(0)=0,  p^(n+1)=p^(n)+c−F(p^(n)).                       (1)

In the physical full phase list, p_j/2 occurs twice for j>0 and p_0 occurs once at the center. The complete SU(2) matrix polynomial has period 2π in each p_j, exactly the periods used below.

## 2. The stable maximal path

For 0≤v<π/3, define

    α=v/2,  r(v)=(v/2,−v,v,v),  c(v)=F(r(v)).
    f_v(x)=Σ_{j=0}^3 c_j(v) T_(2j)(x).

The full phase angles at j=-3,-2,-1,0,1,2,3 are α times the signs

    +,+,−,+,−,+,+.

Let S=sin α, C=cos α. Direct physical multiplication, detailed below, gives

    b=c_3=2 S C^6,
    c_1=−b,
    d=c_2=2(S C^6+3 S³ C⁴),
    c_0=S C⁶−S³ C⁴+S⁵ C²−S⁷.                             (2)

Thus for every v>0 this polynomial has exact degree six. Its endpoint sum A=c_0+c_2 is sin(3v/2). It remains strictly admissible and r(v) is the positive outer (maximal) solution, as we now prove explicitly.

### 2.1. Actual complementary factor and strict admissibility

In the X-eigenbasis of the physical matrices, put z=exp(2iθ). Removing the outer signal powers leaves the ordered product of complex matrices

    M_j(z)=[[cos α_j, i sin α_j z^(−j)],
            [i sin α_j z^j, cos α_j]],

for j=m,...,−m descending in the product, with α_j=p_|j|/2 for j≠0 and α_0=p_0. The first column of the ascending multiplication recurrence is (a, i btilde) and evolves as

    a' = cos α_j a − sin α_j z^(−j) btilde,
    btilde' = cos α_j btilde + sin α_j z^j a.               (3)

Start (a,btilde)=(1,0). After the full product, restoring the outer signal powers sends diagonal a to z^m a and leaves i btilde offdiagonal. Matrix symmetry and SU(2) imply btilde is real on the circle and equals the actual imaginary upper-left response in the original basis. Thus its real symmetric Laurent coefficients give c_j (twice the positive-frequency coefficients for j>0).

Write q=tan α, X=q². At r(v), each pulse is C times its matrix with sin/cos ratio ±q. The exact Laurent recurrence yields

    a(z)=C^7 P_6(X,z^−1),

where, suppressing X in the notation,

    P_6(z)=1+2Xz−(X+2X²)z²+4X²z³
           +(X−3X²−3X³)z⁴−(2X+4X²)z⁵−Xz⁶.             (4)

It also gives btilde/C^7 with coefficients q−q³+q⁵−q⁷ at zero, −q at ±1, q+3q³ at ±2 and q at ±3, proving (2). The companion verify_exact.py checks these finite polynomial identities using exact integer bivariate coefficient arithmetic.

We show P_6 has no roots in the closed unit disk whenever 0≤X<1/3. A finite Schur reduction avoids any unproved root-count homotopy. For a real-coefficient polynomial P of assigned degree n (possibly with leading zero), denote its coefficient reversal through degree n by P^#. Let a_0,a_n be its constant and top coefficients. Suppose

    a_0 P−a_n P^# = k Q,                              (5)

where k>0, a_0>|a_n|, and Q has assigned degree d<n. If Q is nonzero on |z|≤1 and |Q^#_d(z)|≤|Q(z)|, then P is nonzero there and |P^#_n(z)|≤|P(z)|. Indeed reverse (5), with Q^#_n=z^(n−d)Q^#_d, and solve:
    
    (a_0²−a_n²)P = k(a_0 Q+a_n Q^#_n),
    (a_0²−a_n²)P^#_n = k(a_0 Q^#_n+a_n Q).

Since |Q^#_n|≤|Q| and a_0>|a_n|, the first sum is nonzero. Squared norms of the two bracketed sums differ by
(a_0²−a_n²)(|Q|²−|Q^#_n|²)≥0, because the cross terms cancel. This proves the induction.

The explicit successive polynomials, with assigned degrees in subscripts, are

    P_5=(1−X)+(2X−4X²)z−(X+3X³)z²+4X²z³
        +(X−5X²)z⁴−2Xz⁵
    P_4=1+2Xz−(X+X²)z²+2X²z³+Xz⁴
    P_2=1+2Xz−Xz²
    P_1=1−X+2Xz
    P_0=1.

The identities (5) for P_6→P_5→P_4→P_2→P_1→P_0 have respectively

    k=(1+X), (1+X)(1−3X), (1−X²), (1+X), (1+X)(1−3X).

All are exact polynomial multiplications. The inequalities a_0>|a_n| follow for 0≤X<1/3. Base P_0=1 proves the result. In particular C^7 P_6 is nonvanishing on the circle. By physical unitarity |a|²+btilde²=1, so |f_v|<1 at every point and the uniform norm is strictly below one by compactness.

The factor C^7 P_6(X,z^−1) is zero-free on |z|≥1 including infinity, with positive constant coefficient C^7. The complementary Laurent function is z^3 a(z)=A_phys+iB_phys, where A_phys and B_phys are the real diagonal and real X coordinates of the physical matrix. In the source real-response convention, adding π/4 to both outer phases changes the real target to −f_v, with complementary pair A_phys,B_phys unchanged. Its positive inside-root factor is the polynomial z^6 a(z)=C^7 z^6 P_6(X,z^−1) in the reduced variable z, or the corresponding degree-twelve polynomial in the source w=e^{iθ}, z=w². Every root is inside the disk because P_6 is zero-free in the closed disk. Subtracting π/4 from the real maximal phases for −f_v returns the imaginary convention through r(0)=0. This is exactly the maximal choice of Wang–Dong–Lin §4.2, equivalently the positive outer factor on the exterior disk. One can identify it without sign/convention ambiguity: for any two positive outer factors of the same strict modulus on the unit circle, their quotient and inverse are analytic and zero-free on the exterior disk including infinity; maximum modulus gives a unimodular constant, and positivity at infinity makes it 1. The full symmetric physical response is therefore uniquely maximal with this factor.

### 2.2. Equality of the full physical solution means periodic lifts

For the full matrix product (3), the finite Laurent support after completing j is a exponents in [−(j+m),0], btilde exponents in [−m,j]. Induction: the shifted btilde in the a update gives negative exponents in [−m−j,−1]; the shifted a in btilde update reaches [1−m,j]. Base has a constant term only. Consequently the constant coefficient a_0 is the product of all cos α_j; the top btilde coefficient at the last j is sin α_j times the previous constant coefficient. If a_0≠0, their ratio is tan α_j.

For the maximal factor along this path a_0=C^7>0. Any other phase vector representing the same complete matrix therefore has all pulse cosines nonzero. Reduce each p_j modulo 2π into [−π,π); this does not change the full product. For j>0, the individual α_j=p_j/2 then lies strictly inside (−π/2,π/2), so cosα_j>0 and tan identifies it uniquely. Peel each highest pulse by its inverse, successively j=m,...,1, using the above ratio. At j=0, the previous constant coefficient is a product of the remaining positive side cosines, hence positive; both cosα_0 and sinα_0 are fixed by the constant and top coefficients after the last central pulse. This fixes central α_0 modulo 2π; symmetric duplication gives all other phases. Thus the full physical maximal solutions are exactly r(v)+2π k, k∈ℤ^4. This also follows from the symmetric phase uniqueness in the cited Theorem 1.

## 3. Actual reduced FPI dynamics and local attraction

For p=(p_0,p_1,p_2,p_3) let

    E=p_0+p_2,  O=p_1+p_3,  u=p_3,  w=p_2.

At t=1 and t=−1 the actual response is sin(E+O) and sin(E−O), respectively. Thus F_0+F_2=sin E cos O, F_1+F_3=cos E sin O. Because the path targets satisfy c_1+c_3=0, O=0 is invariant under (1) from zero. On it, the actual recurrence is

    E' = E+A−sin E,
    u' = u+b−G_3(E,u,w),
    w' = w+d−G_2(E,u,w),                              (6)

where A=c_0+c_2, b=c_3, d=c_2 and

    G_3 = sin u (1+cos u) cos(E−w) (1+cos w)/4,
    G_2 = [sin² u (1+cos w) sin(E−w)
            +(1+cos u) sin w cos(E−w)]/2.            (7)

These are exact Chebyshev coefficients of the actual physical response, not a truncation. For a simple independent derivation use real coordinates (a,btilde,c) with U=aI+i btilde Z+i c X, starting (cos p_0,sin p_0,0), at each step applied signal rotation (t a−s c,btilde,s a+t c) followed by coefficient rotation (cos p_j a−sin p_j btilde,sin p_j a+cos p_j btilde,c), s=sin(2θ). Set p=(E−w,−u,w,u). Expanding the cubic btilde in t and converting t²=(T_2+1)/2, t³=(T_3+3T_1)/4 gives (7); in particular the coefficient of t³ is sin u(1+cos u)cos(E−w)(1+cos w) and the coefficient of t² is sin²u(1+cosw)sin(E−w)+(1+cosu)sinw cos(E−w). The endpoint sum formulas give the other coefficients. This is also directly verified by (3).

At the path root E=3v/2, u=w=v, write K=cos^5(v/2)>0. The Jacobian of (G_3,G_2) with respect to (u,w) at fixed E is triangular. Its entries satisfy

    ∂_u G_3 = K(2cos v−1),
    ∂_w G_3 = 0,
    ∂_w G_2 = cos³(v/2)(2cos v−1).                   (8)

For the zero offdiagonal use
sin(v/2)(1+cos v)=cos(v/2) sin v. For the last derivative, first expand (7) as (1+cos u)/2 times
(1−cos u)(1+cos w)sin(E−w)+sin w cos(E−w), differentiate at fixed E, and substitute w=u=v. Every diagonal in (8) is in (0,1] when 0≤v<π/3. The derivative of the E update is 1−cos(3v/2)∈[0,1). Hence the derivative of the actual FPI map (6), in ordered variables (E,u,w), is lower triangular with all diagonal entries in [0,1). No assertion of global contraction.

Every periodic lift of the maximal root within the invariant subspace O=0 is locally attracting; the same derivatives hold after shifting p by integer periods. A simple weighted-sup norm makes the derivative norm strictly below one: choose successive coordinate rescalings so the lower offdiagonal entries are as small as desired, retaining the diagonal entries. By continuity of the derivatives, the FPI map is a contraction on a sufficiently small ball about that root, uniformly for target parameters in a sufficiently small neighborhood. The fixed point itself depends continuously on the parameter via r(v). Thus for each integer lift the set of parameters whose zero-start orbit converges to that literal lift is relatively open. Indeed after finitely many iterates it enters such a ball, and finite iterates depend continuously on the parameter.

## 4. Exact finite winding event

Choose α_* = 2 arctan(267/1000), v_*=2α_*. Then
sin α_*=534000/1071289, cos α_*=928711/1071289 by the double-angle tangent formula. Both are positive, their squares sum to one, and 3 sin²α_*<cos²α_* by integer arithmetic; hence v_*<π/3. Target c(v_*) is exact rational from (2). The recurrence (6) can be certified with pure integer arithmetic; verify_scalar.py performs 554 steps at denominator Q=10^700 and gives

    approximate u^(554) = 6.741312425596120681216214...
    approximate u^(554) > 6.4 exactly.

We justify the global error bound, so this is a rigorous finite event rather than a numerical extrapolation.

First, all three target values A,b,d satisfy |A|≤1, |b|≤1, |d|≤2, as also follows from their exact rational numerators. In all real inputs the absolute values of G_3 and G_2 are respectively at most 1 and 2. Thus the actual iterates satisfy |E_n|≤2n, |u_n|≤2n, |w_n|≤4n. Approximations will differ by less than 1.

For real inputs at denominator Q, the trig routine divides the integer numerator by 4096 (truncating toward zero), then evaluates the sine and cosine Taylor sums through degrees 401 and 400. All four arguments E,u,w,E−w have absolute value ≤6n+2<4096 over the certified finite horizon, so the divided argument is at most one. Each exact term recurrence is multiplied by the squared divided argument, divided by the appropriate consecutive positive factorial factors, with alternating sign. Each rounded term has absolute error ≤2/Q by induction (a recurrence multiplier at most 1/2 and rounding below 1/Q). Summing 200 noninitial terms contributes ≤400/Q; the alternating remainder is ≤1/Q because 401!>Q; the divided-argument rounding contributes ≤1/Q by the 1-Lipschitz sine/cosine bounds. Thus the initial function error is ≤402/Q. Twelve exact double-angle steps with truncation give error e'≤6e+1/Q whenever e≤1, using true sine/cosine ≤1 and approximate ≤2. Since 6^12·403<10^13, final sine and cosine error δ<10^13/Q.

Evaluate the products (7) by scaled integer multiplication and a single final truncation in each. Each has at most four factors, each factor absolute value ≤3 for the approximate trig values. A telescoping product difference is therefore at most 4·3³δ before the harmless divisors. Combining the two terms and truncation gives local function error <10^16/Q, and including the rational target rounding gives local FPI update error <10^20/Q (a very conservative bound).

For the actual real map (6), elementary product-difference bounds using |sin|,|cos|≤1 and their global Lipschitz constant one give L∞ Lipschitz constant ≤9. Explicitly, the G_3 row has bounds 1,3/2,3/2 in the E,u,w coordinates. For G_2, write it as the two terms displayed in (7); their combined coordinate bounds are 2,5/2,7/2, whose sum is 8. Including the identity gives ≤9, and E update is 2-Lipschitz. The global propagation error after n≤554 steps is at most (10^20/Q)Σ_{i=0}^{n−1}9^i < 9^n 10^20/Q <10^-100, by the exact integer inequality 9^554 10^120<Q. This also validates the assumed angle bound inductively. The integer script checks the target numerators, truncation-domain bounds, factorial and power inequalities and final exact comparison. Therefore the true u^(554)>6.4−10^-100>2π (using π<22/7).

For comparison, independent full matrix Laurent recurrence with the same rational endpoint also gives 6.74131242559612068121621... at step554 under a separate exact error bound. The scalar certificate is the simpler formalization-oriented choice.

## 5. Irreversible barrier and the connectedness argument

From the exact top Laurent coefficient in (3), for any m and any reduced doubled phases p,

    F_m(p)=sin p_m ·cos p_0 ·Π_{j=1}^{m−1} cos²(p_j/2).

In particular |F_m(p)|≤|sin p_m|. If c_m>0 and p_m≥kπ for an integer k, the next top phase satisfies

    p'_m ≥ p_m+c_m−|sin p_m|
         ≥ p_m+c_m−(p_m−kπ) = kπ+c_m.

The second inequality uses sin(kπ)=0 and the 1-Lipschitz sine function. So the half-line above any such barrier is forward invariant. At v_* the positive target c_3=b>0 and the certified step554 has u=p_3>2π, so its zero-start orbit cannot converge to the unshifted maximal root r(v_*) (whose top coordinate is <π/3).

Suppose, for contradiction, that every positive v∈(0,v_*] converges under (1) to the physical maximal solution, identifying phase periods. Include v=0, whose orbit is identically zero. More precisely, distance from p^(n)(v) to the discrete set r(v)+2πℤ^4 would tend to zero. Under this assumption the increments c(v)−F(p^(n)) tend to zero by periodicity and continuity. Distinct lifts are separated by at least 2π, so eventually the iterates are close to one *fixed* lift; hence literal convergence to that lift. Because O=0 throughout, such a literal lift must lie in the invariant subspace; the local attraction proof above applies. (If considering convergence of the complete physical matrices instead, compactness of the phase torus and §2.2 imply this same distance-to-lifts assertion.)

For each k∈ℤ^4 let B_k be the set of v∈[0,v_*] for which the literal orbit converges to r(v)+2πk. These disjoint sets are relatively open by the local contraction argument in §3. Under the supposition they partition the connected interval. B_0 contains 0 (and a whole neighborhood in the interval); B_0 therefore must be the entire interval, since its complement is the union of the other open sets. But v_* does not belong to B_0 by the winding barrier above. Contradiction.

Thus an admissible degree-six target f_v for some 0<v≤v_* fails to approach the physical maximal solution even modulo periods. Equivalently one may choose v as a boundary point of the connected component of the zero-lift attraction basin containing 0, which exists before or at v_* and cannot belong to any maximal-lift basin. This is an exact existence proof, not a claim of a specific rational bad parameter for the modulo statement. The endpoint v_* is a specific literal canonical-lift failure, potentially returning an equivalent lifted solution. This distinction is essential.

## 6. Formal verification

The original A38 Newton result and the full FPI companion are strictly verified in Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The checked endpoints are A38.newton_failure_arbitrarily_small, A38FPI.fpi_failure_physical_maximal_degree_six, and the independently stated raw physical FPI theorem A38FPIRegistry.palomar_fpi_result. The final source uses the shorter direct backward-Horner Taylor evaluation on the same exact rational target, with all 554 input-angle bounds and 2216 trigonometric pair equalities checked using ordinary decide +kernel. The earlier forward Taylor/double-angle computation in section 4 is an independent exact mathematical certificate; the grouped paper describes the checked direct-Horner version. The source derives the literal physical response, exact polynomial and inside-root factor, true differentiability and scaled local contraction, connected parameter argument, exact global finite error bound, and full physical phase uniqueness/compactness. The replay is source-only, all 63 modules checked, standard three axioms. No `sorry`, `admit`, or computational escape in the verified proof.

No conclusion about residual failure for every representation, exact all-target FPI convergence conditions, minimal degree, or the separate Newton arbitrary-small-norm theorem beyond its already verified scope. We credit the prior numerical observations and source definition. Mathematical discovery and independent checks by OpenAI Codex research agents.
