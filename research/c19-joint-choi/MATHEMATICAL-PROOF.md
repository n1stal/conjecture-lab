# Joint Choi spectra are not identifiable from one retained qubit, for any positive number of dilute errors

Private mathematical research note, 2026-12-03 UTC. Independent analyst: Spin worker; construction found by APPT worker. This is a mathematical proof with independent internal review, not yet Lean-verified. The h>=2 physical tensor-product claim is the target, not the known h=1 collision. No filing or outreach.

## 1. Exact source and theorem

Yu and Kos, *Mixed State Deep Thermalization under Generic Quantum Errors*, arXiv:2610.31580v1 (22 October 2026), §II.2 Eqs. (7),(10),(12)–(18), §III.6 Eqs. (43),(44), §IV.3 Eqs. (61),(62), and §VII:
https://arxiv.org/html/2610.31580v1 .
For a fixed number of well-separated errors with normalized Choi states M_i, their limiting channel-induced ensemble (CIE) uses the **effective tensor product** M=⊗_i M_i. This is not the Choi state of their sequentially composed channel. The forward theorem is their result; our theorem concerns its inverse and inherits its convergence hypotheses. For one retained qubit, write λ for the positive eigenvalues of M (with multiplicity). Let G be a 2×r matrix of independent standard circular complex Gaussians (real and imaginary parts variance 1/2), W=G diag(λ)G*/2, T=Tr W, X=W/T. The probability law ν_λ on density matrices is the pushforward of T times the Gaussian law, not the ordinary unweighted law and not the joint observation (X,T). E T=1. Unitary-invariant Gaussians ensure the law depends on the spectrum alone, whether represented in the Bell tensor eigenbasis or another basis.

**Theorem.** For each positive integer h, there exist two ordered lists of h full-Choi-rank, one-qubit Pauli channels, agreeing in the first h−1 channels, such that the two joint normalized Choi spectra have rank 4^h, are different, have strictly different purities Tr M², yet ν_λ coincide as probability measures on the entire 2×2 complex density matrix. In particular joint spectrum and joint purity are not identifiable, even when the number of errors and all but one local channel are known and all local Choi ranks are full. For h=1 the formulas are exactly Gu's previously announced collision; our target is the general h≥2 statement. Additionally there is an exact rank-six collision from two errors with local ranks 2 and 3.

This settles the universal joint-identifiability question negatively in the one-retained-qubit CIE model. It does not classify all high-rank fibers, or claim a finite-density/finite-time/finite-sample result or an obstruction when raw intensity is observed. Gu's D≥3 identifiability theorem is prior and not newly claimed.

## 2. Gaussian row law and a sufficient collision criterion

Let λ_1,...,λ_r be distinct positive numbers summing to one. In each row of G, squared absolute values are iid Exp(mean 1) because a standard circular Gaussian has two independent N(0,1/2) real coordinates. Thus write W_{00}=Z_1/2, W_{11}=Z_2/2, where Z_1,Z_2 are independent copies of Z=∑_i λ_i E_i with iid E_i of mean-one exponential law. For x>0 let μ_x denote the exponential probability law of mean x. Set
    c_i = λ_i^(r−1) / ∏_{k≠i}(λ_i−λ_k).
The finite signed-measure identity
    Law(Z) = ∑_i c_i μ_{λ_i}                                  (1)
follows from partial fraction expansion of ∏_i (1+λ_i u)^(-1):
    ∏_i (1+λ_i u)^(-1) = ∑_i c_i (1+λ_i u)^(-1).
Indeed clearing denominators gives two polynomials of degree ≤r−1, and at u=−1/λ_i the ith summand is one and the others vanish. At u=−it this is the characteristic function equality. To avoid any appeal to signed-measure uniqueness, put positive coefficient terms on the RHS and negative ones on the LHS and apply ordinary finite positive measure characteristic-function uniqueness. This proves (1) as an identity of integrals for every integrable test function. In particular ∑c_i=1, ∑c_i λ_i=E Z=1.

Write P=X_{00}=Z_1/(Z_1+Z_2). T=(Z_1+Z_2)/2. For r>0 and bounded real Borel f on [0,1], define the finite kernel
    K_r(f) = E[(r E+F)/2 · f(r E/(r E+F))],
where E,F are independent Exp(1). All integrals converge absolutely since |f| is bounded and exponential laws have finite first moments. Independence, (1) twice, and the scaling (aE,bF)=(b r E,bF) with r=a/b give
    ∫ f(P) dν_λ = ∑_{i,k} c_i c_k λ_k K_{λ_i/λ_k}(f).         (2)
This is an actual full diagonal marginal formula with Born weighting. It needs no approximation, no moment truncation, no ratio inversion assumption. An alternative direct diagonal density on 0<p<1 is ∑_{i,k} c_i c_k λ_k R²/[p+(1−p)R]³ with R=λ_i/λ_k, obtained using the radial variable t=Z_1+Z_2 and Jacobian t.

Suppose now λ occurs as the normalization of positive powers q^e, q>1, e in a finite subset E⊂ℕ with S_E=∑_{e∈E} q^e, λ_e=q^e/S_E. Define
    G_E(z)=∑_{e∈E} c_e z^e,
    H_E(z)=G_E(z) G_E(q/z)/S_E ∈ ℝ[z,z^(-1)].
Then the coefficient of z^k is precisely ∑_{e−f=k} c_e c_f λ_f. Hence (2) depends only on q and H_E: equality of Laurent polynomials H_E=H_F for the same q implies equality of the entire Born-weighted diagonal laws. In particular H_E(1)=1 by the identities following (1). This suffices for the **full complex matrix law**, as follows.

For any unitary U on C², UG has the same distribution as G, and the weighting T is unchanged by conjugating W, so ν_λ is conjugation invariant. Write the Bloch coordinates as b=(2Re X_{01},−2Im X_{01},2X_{00}−1)∈ℝ³, so X=(I+b·σ)/2, with σ the three Pauli matrices. For any v∈ℝ³, v·σ is Hermitian with eigenvalues ±||v||, since (v·σ)²=||v||² I. It is unitarily conjugate to ||v||σ_z, also for v=0. Consequently v·b=Tr(X(v·σ)) has the same law as ||v|| b_z. Equality of diagonal laws therefore gives equality of all real linear projections of b. Characteristic functions on ℝ³ then coincide, so their measures coincide. The Bloch parametrization is an injective continuous affine map back to actual trace-one Hermitian matrices. This proves equality of ν on entire complex matrices, not merely a single expectation or a proxy.

Equivalently the Mellin transform of the appropriately weighted log odds factors:
    E_ν[(1−P)(P/(1−P))^s] = Γ(s+1)Γ(2−s) H_E(q^s)/2
for 0≤Re s≤1. This gives a second way to see diagonal law equality by Fourier uniqueness at Re s=1/2, after removing the common strictly positive tilt. We use (2) in the main proof.

## 3. A single missing exponent

For integer r≥3 and 1≤j≤r−1 set E_j={0,...,r}\{j}, so |E_j|=r. Keep q>1 fixed. Denote G_j=G_{E_j}, S_j=S_{E_j}. Its degree is r, and coefficient j is zero. For a=1,...,r−1,
    G_j(q^(-a)) = S_j^(-a) ∑_{e∈E_j}
              λ_e^(r−1−a)/∏_{f≠e}(λ_e−λ_f) = 0.              (3)
The sum is the coefficient of degree r−1 in the Lagrange interpolation of the polynomial x^(r−1−a) of smaller degree r−1. The normalizing prefactor is nonzero. Thus
    G_j(z) = C_j L(z)(z+η_j),
    L(z)=∏_{a=1}^{r−1}(z−q^(-a)),
with C_j the nonzero leading coefficient. All coefficients of L are nonzero by alternating elementary symmetric sums of positive roots. If ℓ_j is coefficient j of L, the missing coefficient forces η_j=−ℓ_{j−1}/ℓ_j, hence positive.

One can compute this ratio without quoting q-binomial formulas. The product satisfies
    (z−q^(-1)) L(qz) = q^(r−1)(z−q^(-r))L(z).
Comparing coefficient j gives
    (q^(r−1)−q^(j−1))ℓ_{j−1}
      = (q^(-1)−q^(j−1))ℓ_j.
Therefore
    η_j = (1−q^(-j))/(q^(r−j)−1).                              (4)
Given two different missing exponents j,k, assume η_j η_k=q. Then
    (z+η)(q/z+η)=η[(η+q/η)+z+q/z].
Since η_j+q/η_j=η_k+q/η_k, the Laurent polynomials
    H_j(z) = (C_j² η_j/S_j)L(z)L(q/z)
                       [(η_j+q/η_j)+z+q/z]
and H_k are proportional. The proportionality factor is one because H_j(1)=H_k(1)=1. Hence H_j=H_k. Part 2 proves equality of the whole Born-weighted probability laws, with no further constraint on the number of distinct hidden eigenvalues. The challenge is to realize these spectra as tensor products of local qubit-channel spectra and prove strict purity distinction.

## 4. Full-rank construction for arbitrary number h

Let h≥1, L_0=4^(h−1), r=4L_0, j=2L_0, k=3L_0. Choose q>1 (and x=q^L_0) satisfying
    q x^5 = 1+x+x².                                           (5)
There is exactly one such q: equivalently x^(5+1/L_0)/(1+x+x²)=1 for x>1. This continuous function equals 1/3 at x=1 and tends to infinity. It is strictly increasing for x≥1, since on x>0 its logarithmic derivative is
    (5+1/L_0)/x − (1+2x)/(1+x+x²) > (3+1/L_0)/x >0.
Equation (4) gives η_j=x^(-2) and η_k=(1+x+x²)/x³, so (5) is exactly η_jη_k=q. Thus Part 3 gives equal CIE laws for λ_j and λ_k.

To realize these physically, the base-four digits of [0,L_0−1] give a disjoint Minkowski sum of the h−1 quadruples
    D_a={0,4^a,2·4^a,3·4^a}, 0≤a≤h−2
(the empty sum is {0} if h=1). Define final quadruples
    T_j={0,L_0,2L_0+1,3L_0+1},
    T_k={0,L_0,2L_0,3L_0+1}.
Then the disjoint sum of integer exponents satisfies exactly
    E_j = D_0 + ... + D_(h−2) + T_j,
    E_k = D_0 + ... + D_(h−2) + T_k.
Indeed each final quadruple generates four intervals of length L_0, leaving just its designated one-point hole in [0,4L_0]. All choices of digits produce distinct exponents. Thus normalizing powers q^e factors into the tensor product of the independently normalized factors. Each factor has four positive probabilities.

For every probability quadruple p=(p_0,...,p_3) of sum one, define the actual channel
    N_p(A)=∑_{i=0}^3 p_i σ_i A σ_i*,
where σ_0=I, the other σ_i are Pauli X,Y,Z. This is completely positive (Kraus operators sqrt(p_i)σ_i) and trace preserving (∑K_i*K_i=I). With |Ω>=(|00>+|11>)/sqrt(2), its normalized Choi state is
    M_p=(id⊗N_p)(|Ω><Ω|)
        =∑_i p_i |Ω_i><Ω_i|,
    |Ω_i>=(I⊗σ_i)|Ω>.
The four |Ω_i> are orthonormal since their inner products are Tr(σ_i*σ_t)/2. Hence its spectrum is exactly p with all four eigenvalues positive, and its purity is ∑p_i². The joint tensor Choi state has spectrum given by all products of the local probabilities, exactly our λ_j or λ_k above. This identifies the Gaussian law in Part 2 with the physical Choi model (column-unitary invariance permits the diagonal eigenbasis). Both h-channel lists have the first h−1 actual channels identical; only the final probability quadruple differs.

The final probability quadruples are proportional to (1,x,qx²,qx³) and (1,x,x²,qx³), respectively. Their purities differ strictly. Set
    B=1+x+qx³, A=1+x²+(qx³)², y_1=x², y_2=qx².
By elementary common-denominator expansion,
    (A+y_1²)/(B+y_1)² − (A+y_2²)/(B+y_2)²
     = (y_2−y_1) C / ((B+y_1)²(B+y_2)²),
    C=A(2B+y_1+y_2)−B²(y_1+y_2)−2B y_1 y_2.
Substituting q=(1+x+x²)/x⁵ gives the exact identity
    x^7 C = (1+x+x²−x⁵)(2x+2x²+4x³+2x⁴+2x⁵).
The first factor is (q−1)x⁵>0 by (5); the second is positive, and y_2>y_1. The final channel associated to E_k thus has strictly larger Choi purity than that associated to E_j. The joint purities are products of local purities, with identical positive common factors, so they also differ strictly. This proves the theorem.

When h=1, L_0=1 and x=q, equation (5) becomes q^6=1+q+q² and the two spectra become precisely Gu's normalized (1,q,q²,q⁴), (1,q,q³,q⁴). This special case is credited, not claimed new. The h≥2 proof uses a genuine factorized hidden state of rank 4^h, not the single-site example padded by rank-one errors.

## 5. Minimum nontrivial mixed ranks: 2×3

For r=6, missing j=4 or k=5, equation (4) becomes
    η_4=(1+q²)/q⁴, η_5=(1+q+q²+q³+q⁴)/q⁵.
Choose the unique q>1 satisfying
    q^10=(1+q²)(1+q+q²+q³+q⁴).                               (6)
Existence and uniqueness follow from strict increase of q^10 divided by the RHS, whose positive exponent terms all have degree ≤6; its value at q=1 is 1/10 and it tends to infinity. Then η_4η_5=q. The same Laurent argument proves full law collision.
The exponent sets factor exactly as
    E_4={0,1,2,3,5,6}={0,1}+{0,2,5},
    E_5={0,1,2,3,4,6}={0,2}+{0,1,4}.
These are disjoint sums, so the normalized spectra come from actual rank-two and rank-three Pauli channels (use zero for unused Pauli probabilities).

To prove different purity, let B=∑_{e=0}^6 q^e, A=∑_{e=0}^6 q^(2e), y_1=q^4, y_2=q^5. Then
    (A−y_2²)/(B−y_2)² − (A−y_1²)/(B−y_1)²
      = (y_2−y_1) C / ((B−y_1)²(B−y_2)²),
    C=A(2B−y_1−y_2)−B²(y_1+y_2)+2B y_1y_2.
Under (6) the polynomial C reduces to
    4+2q+8q²+6q³+10q⁴+6q⁵+10q⁶+2q⁷+6q⁸,
all coefficients positive, so the E_5 joint purity exceeds the E_4 joint purity. Exact independently replayable polynomial arithmetic is in verify_purity.py. This provides a separate small illustrative example inside the same problem, not a separate publication.

## 6. Prior work and scope audit

Jinfu Gu, “Which channel spectra can be inferred from the limiting conditional-state law?” and QI-P04 v3.0.0, *Hidden spectra in Born-weighted qubit ensembles: complete collision classes at ranks four and five*, frozen commit 540f1203160dff202b27e5e8a85a191da78d1c47, submitted Nov 30 2026: 
https://github.com/jpbruneton/open_quantum_problems/issues/51
https://openquantumproblems.com/p/C19
Gu's exact single local qubit (h=1) collision, full-rank4 exhaustion, rank5 classification, D≥3 identifiability and finite high-rank pair test are prior. The catalogue maintainer expressly preserved the joint-errors rank≥6 question on Dec 1. The full-rank h≥2 and rank6 physical tensor-product constructions answer that residual question. The actual frozen manuscript and supplements links currently could not be fetched (public source web/raw and GitHub contents API return unavailable/404), so no categorical priority assertion about the general high-rank algebraic missing-exponent mechanism is justified. The exact h=1 example and prior high-rank test are credited; our emphasis is on physical joint factorization and proof for every h, distinct joint purity, even knowing h−1 factual local channels. Search of the exact title, joint Choi collision, and rank6/q^10 phrases did not reveal this physical construction; this is not a complete literature certification. Current OQM cached representations disagree on status; issue #51 maintainer's Dec 1 comment is explicit.

No claim of peer review, no claim to solve all mathematical collision classes, no change to Yu–Kos forward convergence theorem, no claim that finite-sample experimental tomography always fails with raw intensity, and no independent outreach at this stage. This paper groups all h plus rank6 under one inverse question and explicitly discloses AI mathematical assistance.
