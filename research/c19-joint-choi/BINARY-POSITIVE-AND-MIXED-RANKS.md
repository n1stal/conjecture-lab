# Complementary exact rank-profile results for the joint CIE inverse problem

Private mathematical continuation, December 3 2026 UTC. Not yet independently audited or Lean checked. This is part of the same C19 inverse result, not a separate publication. Source model and prior Gu one-site result as in MATHEMATICAL-PROOF.md.

## 1. Rank and Mellin product, including repeated eigenvalues

Let λ=(λ_i)_{i=1}^r be the positive spectrum, ∑λ=1, repeated values permitted. Set Z=∑λ_i E_i for independent mean-one exponentials E_i. As previously, P=Z_1/(Z_1+Z_2) observed under weight (Z_1+Z_2)/2 for independent copies. For s real in [0,1], put M(s)=E Z^s. Then
    E_Born[(1−P)(P/(1−P))^s] = M(s)M(1−s)/2.               (1)
Integrability follows from finite moments and P∈(0,1) almost surely. Thus equality of the full Born law implies equality of these products.

The rank r is identifiable from the diagonal law. For t↓0, the CDF of Z behaves as
    F_Z(t) / t^r → 1/(r! ∏λ_i) =: K>0,
and F_Z(t)≤K t^r for all t>0. Indeed after scaling the simplex of nonnegative summands with sum ≤t to the unit simplex, the integral has density (∏λ_i)^(-1) exp(−t∑u_i/λ_i), bounded by the constant and tending to it. Let ε>0 and k=ε/(1−ε). Then
    ν(P≤ε) = (1/2) E[ (Z_1+Z_2) 1_{Z_1≤k Z_2} ].
The part from Z_1 is bounded by k times the part from Z_2. Conditional on Z_2, the latter equals E[Z_2 F_Z(k Z_2)]. By dominated convergence using its finite (r+1)-st moment,
    ν(P≤ε)/ε^r → K E[Z^{r+1}]/2 >0.
The exponent r can therefore be read from the law. This also follows from Gu's reported rank observability; we supply the argument to avoid an assumed rank promise in the theorem below.

Let
    g(s) := M(s)/Γ(s+1)
on its natural moment domain (away from gamma poles), with continuation as follows. If the distinct values are λ∈Λ and their multiplicities are m_λ, the rational Laplace transform of Z is
    L_Z(u) = ∏_{λ∈Λ} (1+λu)^(-m_λ)
           = ∑_{λ∈Λ}∑_{k=1}^{m_λ} c_{λ,k} (1+λu)^(-k).
The second expression is the ordinary real partial-fraction decomposition of the rational function (proper, no polynomial part). As finite signed measures, the law of Z equals this mixture of Gamma(k,λ) laws (shape k, scale λ), by characteristic-function uniqueness, splitting positive and negative coefficients if needed. For Re s>−1, integration gives
    g(s)=∑_{λ∈Λ} λ^s ∑_{k=1}^{m_λ} c_{λ,k}
                     (s+1)(s+2)...(s+k−1)/(k−1)!.           (2)
The product is one at k=1. Equation (2) defines an entire exponential polynomial, including repeated values. The coefficient of the polynomial of largest degree m_λ−1 is nonzero, because
    c_{λ,m_λ} = ∏_{μ∈Λ,μ≠λ}(1−μ/λ)^(-m_μ) ≠0 .
For the largest λ_max this top coefficient is positive. In particular, as s→+∞ real,
    g(s) ~ C λ_max^s s^(m_max−1), C>0.                        (3)
The moment M(s)=E Z^s is holomorphic on Re s>−r: on real compact ranges near the lower endpoint, finite negative moments follow by Z≥(min_i λ_i)∑E_i; finite positive moments follow likewise from an upper bound. Differentiation under the integral on interior strips is justified by those bounds plus |log Z| powers. Since 1/Γ(s+1) is entire, the moment-defined g agrees with (2) on Re s>−r by analytic continuation. By (1), equal Born laws imply equality of the entire functions
    g_λ(s) g_λ(1−s) = g_μ(s) g_μ(1−s).                       (4)

## 2. Positive theorem for reciprocal-symmetric spectra, hence every all-binary rank profile

**Theorem.** Among positive normalized spectra that are reciprocal-symmetric about their geometric mean, the exact Born-weighted normalized qubit law identifies the spectrum including multiplicities. In particular this holds on the class of effective joint Choi states that are tensor products of arbitrary rank-one and rank-two local qubit channels. It remains true when their number and rank profile are not given, provided both candidate spectra obey the reciprocal-symmetry promise. If exactly h nonunitary local qubit errors are known and the observable rank is 2^h, both candidates necessarily have every local rank=2; identifiability then holds without an extra rank-profile promise.

Proof. A reciprocal-symmetric multiset is invariant under x↦a²/x, where a=(∏λ_i)^(1/r)>0. In log coordinates it is symmetric about log a. Every product of two-point positive probability vectors has this property: the tensor-product index involution switches both entries of every rank-two factor (rank-one factors unchanged), and each pair of corresponding eigenvalues has the same product. No statement of identifying the individual channel list beyond the joint spectrum is needed.

For distinct reciprocal-symmetric λ_i, let λ_{i'}=a²/λ_i. The coefficients of the simple-pole mixture are c_i=λ_i^(r−1)/∏_{j≠i}(λ_i−λ_j). Since ∏λ_i=a^r, direct algebra gives
    c_{i'}=(-1)^(r−1) (a/λ_i)^r c_i.
Indeed each partner denominator factor is a²(λ_j−λ_i)/(λ_i λ_j). It follows that the centered entire exponential polynomial
    g~(s) = a^(-s) g(s)
obeys the exact reflection
    g~(s)=(-1)^(r−1) g~(−r−s).                               (5)

For repeated reciprocal-symmetric λ, approximate the multiset by distinct reciprocal-symmetric positive spectra of cardinal r, renormalizing each to sum one. In log coordinates take a generic small symmetric perturbation of each ±pair around the common center and, if r is odd, retain one zero coordinate. Even if there are many central equal entries, pair them and perturb to distinct small ±values; preserve multiplicities in the limiting multiset. Perturbed spectra are uniformly bounded away from zero. For real −r<s<0 the moments of the perturbations converge by dominated convergence, bounding negative powers by a constant times (∑E_i)^s, whose expectation is finite. Geometric centers converge too. Both arguments s and −r−s lie in this strip, so (5) passes to the limit there using (2)'s analytic moment agreement. Equality on that open real interval gives the entire relation (5) by the identity theorem. This includes r=1; then no perturbation is needed and g~=1.

Suppose two reciprocal-symmetric spectra λ,μ have the same observed law. Part 1 gives the same rank r. Write a,b for geometric centers and A(s)=a^(−s)g_λ(s), B(s)=b^(−s)g_μ(s). Combining (4) with (5) yields
    a A(s) A(s−r−1) = b B(s) B(s−r−1)                       (6)
for all complex s. For real s≥0, A(s),B(s)>0, since M(s)>0 and Γ(s+1)>0. Put L=r+1 and F(s)=A(s)/B(s)>0 for real s≥0. For s≥L, (6) gives
    F(s) F(s−L)=b/a.
Consequently F(s+2L)=F(s) for all s≥0 (use (6) at s+L and s+2L). It is continuous, positive and bounded above and away from zero on the nonnegative axis, by compactness on [0,2L]. Its asymptotic formula from (3) is
    F(s) ~ C' [(λ_max/a)/(μ_max/b)]^s s^(m_λmax−m_μmax),
where C'>0. The periodic upper and lower bounds force the exponential ratio to equal one and the power exponent to equal zero. Thus F(s) has a finite positive limit as s→∞. Periodicity forces it to be constant: F(s)=F(s+2kL)→C' for each s≥0. But F(0)=1, so A=B on the nonnegative real axis and then everywhere as entire functions. Equation (6) gives a=b, for instance at s=L where A(L)A(0)>0. It follows that g_λ=g_μ.

Finally the laws of Z are identical because at s=it, t real, the moments M(it)=Γ(1+it)g(it) are characteristic functions of log Z. Thus their Laplace transforms agree for u≥0. Taking reciprocals, their finite polynomials ∏_i(1+λ_i u) agree, so their negative roots identify the λ_i including multiplicities. This proves the theorem.

This is not a statement that a binary-factor spectrum is unique against *arbitrary* nonreciprocal spectra. For instance Gu's earlier rank-four collision includes one log-symmetric member and one nonsymmetric member. The exact comparison class must be stated.

## 3. Additional negative rank profiles by mixed-radix factorization

The all-full-rank joint theorem extends immediately to every prescribed rank profile with at least one rank-four factor. Let L be the product of all other local positive ranks in {1,2,3,4}, and form their identical exponent sets by mixed radix, i.e. the factor of rank k with preceding product d uses {0,d,...,(k−1)d}. Their disjoint sum is [0,L−1]. Use the same final rank-four sets T_(2L),T_(3L) and root q(q^L)^5=1+q^L+(q^L)^2 from the main proof. All purity and full matrix-law conclusions are unchanged. The rank-one factors are optional; when each prescribed rank is ≥2 every actual error is nonunitary.

There is also a uniform negative result for every prescribed profile containing both rank2 and rank3, with the others identical in the two hypotheses. Let L be their remaining rank product, r=6L, x=q^L, and choose the unique q>1 satisfying
    q x^7 = 1+x² .                                          (7)
Uniqueness follows the same elementary ratio monotonicity as the full-rank root. For gaps j=3L,k=4L, the missing exponent formula gives η_j=x^(-3) and η_k=(1+x²)/x^4, so η_jη_k=q. The common lower digit exponents form [0,L−1]. The upper starts of the six length-L intervals are
    T_j={0,L,2L,3L+1,4L+1,5L+1}
       ={0,3L+1}+{0,L,2L},
    T_k={0,L,2L,3L,4L+1,5L+1}
       ={0,L}+{0,2L,4L+1}.
Both sums disjointly factor into local rank2 and rank3 spectra. The six-interval sum with lower digits leaves exactly gap j or k, respectively. Thus the same polynomial-flip theorem gives full matrix-law equality.

For purity comparison of the changed two-factor block, the common five unnormalized entries are 1,x,x²,qx⁴,qx⁵ and the differing entry is either y_1=x³ or y_2=qx³. Set
    B=1+x+x²+qx⁴+qx⁵, A=1+x²+x⁴+q²x⁸+q²x^10 .
The purity difference (A+y_1²)/(B+y_1)²−(A+y_2²)/(B+y_2)² has numerator (y_2−y_1) C with
    C=A(2B+y_1+y_2)−B²(y_1+y_2)−2B y_1 y_2 .
Substitute q=(1+x²)/x^7 using (7). Direct polynomial expansion gives
    x^10 C=(1+x²−x^7)(2x²+4x⁴+4x⁶+2x⁸)>0.
The first factor is (q−1)x^7, and y_2>y_1, so the purities differ strictly, including after multiplying by all common positive local purities. This uses only actual Pauli channels, with zero probabilities in unused Bell slots.

## 4. Remaining profile question

These techniques now yield precise negative identifiability for any fixed local rank profile containing a rank4 or both rank2 and rank3, and positive identifiability within the whole class of rank1/rank2 tensor products. Profiles having all nonunitary factors of rank3 (at least two such factors) and no other nonunitary ranks remain unresolved by these arguments. The simple one-hole r=9 construction cannot give two distinct rank3×rank3 factorized spectra: small exact enumeration of sumsets of two 3-element exponent sets in [0,9] with one missing exponent gives only gaps3 and6, and their eta product does not permit q>1. This observation is not a general impossibility theorem for arbitrary ternary profiles. Future work should target the remaining ternary-only profile or inverse stability rather than claim all profile classifications.
