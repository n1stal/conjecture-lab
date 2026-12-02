# Sharp asymptotic of the abstract odd-moment relaxation: source and final assembly

**Source and scope.** Chen Wang, *Asymptotic Spectral Bounds under Odd-Girth Constraints*, [arXiv:2610.05172v1](https://arxiv.org/html/2610.05172v1), §§1, 3, 4 and 6. Section 6 states the conjecture that the optimal leading coefficient in the abstract moment problem is one. The source already proves the lower asymptotic with coefficient one (Theorem 4.1); its upper coefficient is 10/7. The new contribution here is the sharp upper constant, together with a complete machine-checked proof of both bounds. This is the abstract moment relaxation, **not** the unresolved O(g^-3) problem for all irregular graphs. The separate regular graph conjecture has a different scale and constant.

## Exact source model and normalization

Write g=2n+1, so the required odd exponents are 1,3,...,2n-1. For each finite nonempty real tuple x of length N choose a maximum A and minimum B from its entries. The source admissibility conditions are

* sum_i x_i^(2j+1)=0 for every integer 0 <= j < n;
* Q := sum_i x_i^2 <= N A.

The objective is (A+B)/N. Taking the supremum over N and such tuples is exactly the source gamma'_g; using indices for the maximum and minimum rather than sorting the tuple leaves this definition unchanged. The all-zero tuple is admissible and gives zero. For n>=1 the first moment implies B<=0<=A, and A^2<=Q<=NA implies A<=N, so all objective values are bounded above by one.

For a nonzero tuple with the required moments but without the quadratic constraint, A>0 and Q>0. Set t=NA/Q. The tuple y=t x has the same vanishing moments, its extrema are tA,tB, and its squared sum is t^2 Q=N(tA). Its normalized objective is therefore exactly A(A+B)/Q. This proves the scaling conversion in the direction needed for the lower bound. Conversely, for a source-feasible tuple with positive objective, (A+B)/N <= A(A+B)/Q. Values <=0 are immaterial for an upper bound.

For the upper bound, B<0 in every positive-objective source tuple by the first moment. Divide by -B. The new minimum is -1, its top a=A/(-B)>1, and the source higher moments become the k=n-1 equations with exponents 3,5,...,2k+1. The scale-invariant objective is a(a-1)/sum z_i^2. Dropping the first moment only enlarges this upper-bound problem; we never need to assume the dropped constraint is restored. For fixed tuple length and a designated top index, the feasible set is compact, so a maximizer exists. The theorem `uniform_feasible_upper` proves the sharp asymptotic for this entire enlarged domain. Together with the source conversion and k=n-1 it yields, for every positive epsilon and all sufficiently large n,

    gamma'_(2n+1) <= (1+epsilon) log(2n+1)^2 / (2n+1)^3.

These bridges are `MomentGammaModel.lean`, `MomentGammaUpper.lean`, and `MomentGammaUpperAsymptotic.lean`. No source-equivalence or compactness assumption occurs in the final theorem.

## Constructive lower bound: explicit parameters

For completeness the established lower asymptotic is also constructed directly from finite real tuples. Put

    L = log(2n),    tau = L - 8 log L,
    u = tau/(2n),   a = cosh u,
    b = 1 - L^4/(4n^2),
    H = ceil(2n/L^4),   d = floor(2n/L).

Eventually L>=1, tau>0, 1<a, 0<b<1, H>=2. We have a->1, tau/log(2n+1)->1, and a(a-1)>=tau^2/(8n^2). The last inequality follows from cosh u-1=2 sinh^2(u/2)>=u^2/2 and a>=1.

For degree-n monic real p define the weighted norm and exterior functional

    N(p) = integral_0^b |p(t^2)| dt + H integral_b^1 |p(t^2)| dt,
    ell(p) = integral_1^a p(t^2) dt.

The Chebyshev-U exterior bound and squared Chebyshev-T cutoff in LOWER-ANALYTIC-PROOF.md give |ell(p)|<=Lambda N(p) for all degree <=n, with

    Lambda = (4/pi)(1+log(2(n+d)+1)) exp((2(n+d)+1)u)
             max(1/H, 1/T_d(1/b)^2).

Here Lambda<=1/2 eventually, proved entirely explicitly. Indeed d<=2n/L, tau<=L, and tau/(2n)<=1, so (2(n+d)+1)u<=tau+3 and exp((2(n+d)+1)u)<=e^3(2n/L^8). For n sufficiently large, 1+log(2(n+d)+1)<=3L. The first maximum term satisfies 1/H<=L^4/(2n). Put s=L^2/(2n), so b=1-s^2. The elementary hyperbolic inequality 1-1/cosh s<=s^2/2 gives cosh s<=1/b, and d s>=L-1 since d+1>2n/L and s<=1. Hence T_d(1/b)>=cosh(ds)>=exp(L-1)/2=n/e. Thus

    Lambda <= 12 e^3/L^3 + 24 e^5/(n L^7) -> 0.

`MomentLowerParams.lean` and `MomentLowerDualParams.lean` check these parameter statements, the floors and ceilings, and the eventual Lambda bound.

## Orthogonal minimizer, root count, and squared sum

Since Lambda<1, the norm-plus-linear functional J=N+ell has a global minimizer over all monic degree-n polynomials. Compactness and dominated differentiating prove orthogonality of its sign against every polynomial of degree <n with the weight equal to 1 below b and H above b, plus the exterior integral. The sign-factor argument shows it has n distinct roots in (0,1). Write these roots as t_i^2 for distinct t_i in (0,1), and S={t_i}. The resulting polynomial p=product_{t in S}(X-t^2) satisfies

    integral_0^1 w(t) sign(p(t^2)) t^(2j) dt + integral_1^a t^(2j) dt = 0

for every 0<=j<n; here w=1 or H on the two intervals. This includes the first-moment equation, crucial for the source. The exact proofs are in the analytic lower modules culminating in `MomentLowerSimple.lower_minimizer_orthogonal`.

The uniform norm estimate is |p(x)| <= 384 H n^2 4^(-n) on [0,1]. It follows by comparing J(p) with the monic shifted Chebyshev polynomial, using Lambda<=1/2, then the elementary polynomial L1-to-uniform estimate. Since H<=3n eventually, the coefficient is bounded by K=1152 n^3. This prefactor has log K/n -> 0.

Reflect p in x=1/2, multiplying by (-1)^n to make it monic. Its roots are 1-t_i^2 and the same uniform norm bound holds. The finite root-mean inequality from the upper proof applies to the reflected polynomial: for every r>1,

    ((r-1)^2/(4r)) (2n/(r+1) - log K) <= n - sum_i t_i^2.

Divide by n, then let n tend to infinity and choose r sufficiently large. The coefficient (r-1)^2/[2r(r+1)] tends to 1/2. This proves sum t_i^2 <= (1/2+o(1)) n, uniformly in the minimizer. The exact reflection and uniform bound are `MomentLowerQ.lean`.

The number B of roots t_i>=b is at most 79 L^2 eventually, verified in `MomentLowerCountParams.lean`. The underlying argument factors out near-edge roots (except the largest, leaving at least B-1 factors), comparing the absolute product on [0,c] versus [b,a] where c^2=a^2-4(a^2-b^2). Each such factor contributes an exact ratio >=3. Orthogonality with the truncated polynomial gives the mass comparison, and the exterior L1 estimate controls its growth with an exponential factor exp((2n+1) arcosh(a/c)). Taking logarithms with the explicit parameters gives the quoted O(L^2) bound. The constant 79 is a convenient rigorous choice; only growth order is important here.

Now extend C(t)=w(t) sign(p(t^2)) on (0,1) by C(t)=1 on (1,a) and zero beyond a. This finite integer-valued step function determines an actual finite list: take each jump, with sign equal to the value just below minus the value just above, and insert that many copies of its positive or negative location. In particular there is precisely one +a, every other entry has absolute value at most one, and all multiplicities are nonnegative integers. A jump at b coinciding with a root is handled by its single combined integer jump; no genericity assumption is used. The signed tail count of this list equals C away from finitely many jump locations. Integrating t^(2j) gives its vanishing odd moments, as required. The total squared sum Q obeys

    Q <= a^2 + 2 sum_i t_i^2 + 2(H-1)(B+1).

This bound allows the boundary jumps at b and 1. Because H-1 < 2n/L^4, B<=79 L^2, a->1, and the reflected mean bound holds, Q<= (1+o(1))n. No statement about an infinite measure or fractional multiplicity is substituted for a finite tuple. Exact implementation: `MomentJumpTuple.weighted_jump_tuple` and `MomentLowerFinalBound.lower_Q_eventually`.

The actual tuple has top a and minimum at least -1, so its scale-invariant objective is at least a(a-1)/Q. The source scaling conversion makes this value attainable as the original normalized objective. Combining the preceding estimates,

    gamma'_(2n+1) >= a(a-1)/Q
                  >= (1-o(1)) tau^2/(8n^3)
                  = (1-o(1)) log(2n+1)^2/(2n+1)^3.

Thus the lower side exactly matches the upper coefficient. `MomentLowerRootExists.lean` joins the minimizer, dual inequality, root count and uniform norm; `MomentGammaLower.lean` proves the eventual lower estimate. Finally `MomentGammaFinal.lean` selects the unconditional theorem

    WangMomentSharp.wang_abstract_sharp_limit :
      Tendsto
        (fun n : Nat =>
          momentGamma n * (2*(n:Real)+1)^3 / (Real.log (2*(n:Real)+1))^2)
        atTop (nhds 1)

It has passed strict Lean 4.36 and `#print axioms` lists only propext, Classical.choice, Quot.sound. There are no unproved source hypotheses. The exact source closure and independent clean replay are documented separately.

## Citation and novelty audit

The pinned original arXiv v1 introduction (HTML lines 53–85) defines the original quadratic-constrained supremum and its scale-invariant equivalent. Section 6 (lines 1101–1113, PDF p.45) distinguishes the abstract sharp-constant conjecture from the regular-graph conjecture and the general-graph open question. The source itself supplies the previous lower bound in Theorem 4.1 and upper 10/7; the new upper proof uses source structural reductions but re-establishes them mechanically, then replaces the block estimates by a weighted L1 root-polynomial argument. Literature checks of the exact title/arXiv identifier, Wang/Yip spectral odd-girth moment, and sharp leading constant found no later proof of this conjecture as of the check. A search is not a guarantee of priority; the source result and our mathematical claim are clearly delimited.
