# Sharp statistical stability of the channel-induced ensemble inverse map

Private mathematical continuation, Dec 3 2026 UTC. This is in the same Yu–Kos / C19 research direction as the exact joint one-qubit collision, but concerns a different, explicitly remaining quantitative question for retained D≥3. Independent mathematical/source audit PASS on the pre-rendering-fix SHA (see adjacent audit note); not Lean checked. No external filing.

## Scope and source

Yu–Kos arXiv:2610.31580v1 §II.2 Eqs. (10),(12)–(18), and §VII define the Born-weighted normalized correlated Wishart CIE. Gu's Nov30 exact inverse proof for D≥3 with known finite hidden rank bound R, discussed in OQM issue #51 and frozen manuscript QI-P04 v3.0.0 at 540f120, is prior. The catalogue explicitly leaves inversion stability under finite samples open; Gu's result reports no conditioning estimate or finite-sample guarantee. Primary references:
https://arxiv.org/html/2610.31580v1
https://github.com/jpbruneton/open_quantum_problems/issues/51
https://openquantumproblems.com/p/C19
The frozen companion repo links were inaccessible in prior attempts; no categorical priority assertion beyond checked accessible scope.

Here we consider exact i.i.d. samples of the **conditional density matrix itself** from the ideal limiting CIE. This is not a model of taking a single quantum measurement of each state, nor of tomography to estimate each conditional matrix from finite copies. Convergence assumptions of the forward circuit result remain external. Hidden normalized spectra may be arbitrary of rank at most known R≥2, padded to R nonnegative entries summing to one. For physical single-site qudits of local dimension d and R≤d², every such spectrum can be realized by a generalized Pauli/Weyl unitary mixture. Indeed the d² operators X^a Z^b form a Hilbert–Schmidt orthogonal unitary basis and their normalized Choi vectors are orthonormal. The upper theorem also holds for every restricted joint tensor profile. The sharp lower exponent below is for the unrestricted rank-bounded spectral model (and single-site channels when d²≥R), not asserted for every restricted joint factorized profile.

## The theorem

Let Λ_R be the compact set of nonincreasing R-tuples λ_i≥0 of sum one. Define the exact CIE ν_{λ,D}: for D×R independent standard circular complex Gaussians G (each E|G_ai|²=1), set W=G diag(λ)G*/D, T=Tr W, X=W/T, and sample X with Born weight T. T>0 a.s., E T=1. For every integer R≥2 there is a finite constant C_R such that for **every D≥3** and λ,μ∈Λ_R,
    max_i |λ_i−μ_i| ≤ C_R d_TV(ν_{λ,D},ν_{μ,D})^(1/R).        (1)
The underlying finite feature map has a globally Lipschitz inverse in the elementary symmetric coefficients e_2,...,e_R. No positive lower bound on eigenvalues and no separation assumption are needed.

From N exact independent conditional matrix samples, there is an estimator with
    P[ max_i |λhat_i−λ_i| > ε ] ≤ δ
uniformly over Λ_R and D≥3, provided
    N ≥ O_R(ε^(-2R) log(R/δ)).                               (2)
The implied constant is independent of D. Conversely for every fixed D≥3 and R≥2, for all sufficiently small ε, a uniform success probability of at least 3/4 requires
    N ≥ Ω_{R,D}(ε^(-2R)).                                    (3)
Thus the asymptotic minimax exponent in ε is exactly 2R at every fixed D,R; the inverse Hölder exponent 1/R is sharp in total variation. All constants are existence constants depending as stated, not optimized explicit constants. This does not claim efficient runtime of the estimator or a uniform-in-D lower constant.

## 1. Uniformly bounded finite Born features and stable fractional moments

Let Z=∑_{i=1}^R λ_i E_i with independent mean-one exponential E_i. The unnormalized diagonal row variables of DW are independent copies Z_a (a=1,...,D). Write M(s)=E Z^s. For 0≤s≤1, Jensen gives M(s)≤1. Pointwise concavity gives (∑λ_i E_i)^s≥∑λ_i E_i^s, so
    1 ≥ M(s) ≥ Γ(1+s) ≥ e^(−2) =: c >0.                     (4)
For the last bound integrate t^s e^(−t) over [1,2]. Endpoints M(0)=M(1)=1. All zero λ simply drop from Z.

For exponents a,b,c'≥0 with a+b+c'=1 and three distinct row labels i,j,k,
    E_ν [ X_ii^a X_jj^b X_kk^c' ]
      = D^(-1) M(a) M(b) M(c'),                              (5)
since T=(∑Z_a)/D cancels the common denominator in the product and the rows are independent. Powers of exponent zero are one. Likewise for two rows. This weight cancellation is also Gu's earlier inversion starting point.

Let s_j=j/R, j=1,...,R. Do not simply multiply the fixed-coordinate observables by D (whose bound on individual samples would grow with D). Define the symmetrized matrix observables
    A_j(X) = [1/(D−1)] Σ_{a≠b} X_aa^(s_j) X_bb^(1−s_j),
    j=1,...,R;
    B_j(X) = [1/((D−1)(D−2))]
             Σ_{a,b,c' pairwise distinct}
                X_aa^(s_j) X_bb^(1/R) X_c'c'^(1−s_{j+1}),
    j=1,...,R−1.
The sums are over ordered tuples. Weighted AM–GM bounds each summand by the corresponding weighted sum of its diagonal entries. Because every coordinate occurs D−1 times in either position of the pair, and (D−1)(D−2) times in each position of the triple, and Tr X=1, **all A_j and B_j lie in [0,1]**, independent of D. Using (5) and counting tuples, their population expectations a_j,b_j satisfy
    a_j=M(s_j)M(1−s_j),
    b_j=M(s_j)M(s_1) M(1−s_{j+1}).
Put r_j=b_j/a_{j+1} for j=1,...,R−1. Then
    r_j=M(s_j)M(s_1)/M(s_{j+1}),
    M(s_j)=M(s_1)^j/(r_1...r_{j−1}),
    M(s_1)=(∏_{j=1}^{R−1} r_j)^(1/R).                       (6)
The final equality uses M(1)=1. In (4), all factors are uniformly bounded away from zero and at most one. Hence all a_j,b_j lie in [c³,1], and the rational/root map in (6) is smooth with bounded derivatives on this compact box (products and ratios bounded positively). Denote by F(λ) the vector of these 2R−1 population expectations. For a constant L_R independent of D,
    max_{1≤j≤R−1}|M_λ(s_j)−M_μ(s_j)|
       ≤ L_R ||F(λ)−F(μ)||_∞
       ≤ L_R d_TV(ν_{λ,D},ν_{μ,D}).                         (7)
We use total variation d_TV=sup over measurable sets, so differences of [0,1]-valued test expectations are at most this value. The feature map F is independent of D by (5) and continuous in λ including zeros: couple the E_i in Z and use bounded positive moments dominated by (1+∑ E_i).

## 2. New quantitative inverse for elementary symmetric coefficients

Set
    P_λ(t)=∏_{i=1}^R (1+λ_i t)
          = 1+t+ Σ_{k=2}^R e_k(λ)t^k .
This identity includes padded zeros. The Laplace transform of Z is 1/P_λ(t).

For 0<s<1, the elementary fractional-power identity
    z^s = C_s ∫_0^∞ (1−e^(−zt)) t^(−s−1) dt,
    C_s=s/Γ(1−s)>0,
follows by a change of scale t→t/z and integration by parts. Taking expectation (nonnegative integrand) and subtracting for two spectra,
    [M_λ(s)−M_μ(s)]/C_s
       = ∫_0^∞ E(t) t^(−s−1) / [P_λ(t)P_μ(t)] dt,          (8)
where E(t)=P_λ(t)−P_μ(t)=Σ_{k=2}^R d_k t^k and d_k=e_k(λ)−e_k(μ). All integrals converge absolutely. Near zero E has at least a double zero. At infinity the denominator has degree at least one larger than the numerator degree, since each normalized spectrum has positive rank≥1. Positivity of P's is automatic for t≥0. (One can also use the finite individual fractional moments.)

We prove the strong uniform bound
    ||(d_2,...,d_R)||_∞
       ≤ K_R max_{1≤j≤R−1}|M_λ(s_j)−M_μ(s_j)|,              (9)
with no rank or eigenvalue separation hypothesis.

If E=0 there is nothing to prove. Otherwise let ξ_1,...,ξ_l be precisely its positive real roots of odd multiplicity. Since t² divides E, l≤R−2. Write u=t^(−1/R), u_i=ξ_i^(−1/R)>0. Let
    Q(u)= ±∏_{i=1}^l (u−u_i)/(1+u_i).
Choose the overall sign so that Q(t^(−1/R)) has the sign of E(t) on one component of the positive line minus its roots. Both signs change exactly at the same ξ_i, so their product is nonnegative on the entire line. Any even-multiplicity root of E causes no change. Include degree0 Q=±1 if l=0. Every linear factor has coefficient ℓ1-norm exactly one; hence Q(u)=∑_{j=0}^{R−2} q_j u^j (zero padded) satisfies ∑|q_j|≤1. Multiply (8) for s=(j+1)/R by q_j and sum:
    max_{1≤j≤R−1} |[M_λ(s_j)−M_μ(s_j)]/C_{s_j}|
      ≥ ∫_0^∞ |E(t)| |Q(t^(−1/R))|
                   t^(−1−1/R) / [P_λ(t)P_μ(t)] dt.        (10)
The exact sign match is central; it prevents cancellation from arbitrarily small eigenvalues or nearly repeated roots. In particular, restrict the nonnegative integral to [1,2], where denominator ≤3^(2R) and t^(−1−1/R) ≥2^(−1−1/R), since each λ_i,μ_i≤1. Write H(t)=E(t)/||d||∞.

Uniformly over all possible H and Q,
    ∫_1^2 |H(t)| |Q(t^(−1/R))| dt ≥ κ_R >0.                 (11)
To see rigorously, H coefficients (degrees2,...,R) lie in the compact set [-1,1]^(R−1) with max absolute coefficient one. Each factor of Q is (1−θ_i)u−θ_i, with θ_i=u_i/(1+u_i)∈(0,1); allow endpoints [0,1] and l=0,...,R−2 to get a finite union of compact parameter sets. Every such factor is nonzero, including the endpoints u and −1, so their product is nonzero. For every H,Q in these compact sets, each has finitely many roots, and since t↦t^(−1/R) is one-to-one on [1,2], the product of absolute values is positive except finitely many points. Its integral is strictly positive. The integral is continuous in the finitely many parameters by uniform boundedness/continuity on compact [1,2]. It therefore has a positive minimum κ_R. The absolute values ignore the global sign. This establishes (11).

Combining (10),(11) and the fixed positive C_{s_j}, then dividing by ||d||∞, proves (9). In contrast to an inversion via a generalized Vandermonde matrix whose high-order integrals might be ill-conditioned near zero eigenvalues, this sign-matching argument is uniform on the entire compact simplex. It also reproves exact injectivity of the R−1 fractional moments, with quantitative coefficient inverse.

## 3. Ordered root Hölder stability

Let p(t)=∏_{i=1}^R(t−λ_i), q(t)=∏_{i=1}^R(t−μ_i), roots in [0,1]. Their coefficients differ by at most η=||d||∞ (leading and next coefficients agree). There is a constant C'_R with
    max_i |λ_i−μ_i| ≤ C'_R η^(1/R).                          (12)
For completeness, prove matching of roots including multiplicities, not only nearest-neighbor Hausdorff distance. If η=0, equality. If η is bounded below by a fixed R-dependent positive threshold, (12) is trivial by the unit interval. For small η let
    a=(2 R 2^R η)^(1/R) < 1/2.
Choose a radius b in [a,2a] that avoids tangencies between distinct root-centered circles (only finitely many excluded radii). On the boundary of the union of open disks centered at the λ_i of radius b, every distance to a λ_i is at least b, so |p(z)|≥b^R≥2R2^R η. Also |z|≤1+b≤2 and
    |p(z)−q(z)| ≤ η Σ_{j=0}^{R−1}|z|^j ≤ R2^(R−1)η < |p(z)|.
Each connected component of the disk union has a piecewise circular boundary; all centers lie on the real axis, so no hole. Rouché's theorem gives equal p and q root counts with multiplicities in each component. All q roots are accounted for across components because the total count is R. A component contains at most R disks, joined by chains of intersections, so its diameter is at most 2Rb≤4Ra. Each component intersects the real line in an interval, with distinct components' intervals ordered and disjoint; matching the sorted real roots within each component gives (12). This is the standard degree-R root perturbation mechanism.

Equations (7),(9),(12) give (1), in fact the stronger finite-feature inequality
    ||λ−μ||∞ ≤ widetilde C_R ||F(λ)−F(μ)||∞^(1/R).         (13)
No comparison of multiplicities was assumed; zeros and repeated roots included.

## 4. Uniform estimator upper bound

From independent conditional matrices X^(1),...,X^(N), estimate every A_j,B_j expectation by its empirical mean. Each summand lies in [0,1] for every D. Hoeffding plus a union bound gives, with probability ≥1−δ, simultaneous sup-error at most
    t_N = sqrt(log(2(2R−1)/δ)/(2N)).
Fit a spectrum in Λ_R minimizing supnorm mismatch of its deterministic feature vector F to these empirical means. Compactness/continuity ensures a minimum, but for a manifestly measurable estimator one may instead use a fixed finite fine grid in Λ_R whose feature vectors approximate F(Λ_R) within t_N (uniform continuity, finite cover), and choose the first grid point with minimum mismatch. Then on the good event, the chosen λhat satisfies
    ||F(λhat)−F(λ)||∞ ≤ 3 t_N
(two observation errors plus at most one grid error).
Equation (13) bounds the spectral sup-error by widetilde C_R(3t_N)^(1/R). Thus (2) follows. This is a statistical existence result, not a claim about runtime or optimal dependence on R in the constants.

## 5. Sharpness: indistinguishability near the uniform spectrum

To show (1)'s exponent cannot be increased and (2)'s fixed-D exponent cannot be improved, fix R≥2 and choose distinct real numbers a_i with sum zero (e.g., equally spaced centered about zero). Their monic real-root polynomial P(w)=∏(w−a_i) has R distinct simple real roots. Choose a sufficiently small nonzero real constant c0 so Q(w)=P(w)+c0 also has all R roots b_i distinct and real: take pairwise disjoint small intervals around each a_i with P values of opposite sign at endpoints; small |c0| preserves the signs and hence gives a root in each interval. Since degree is R, these are all its roots. The coefficients at every positive degree agree, so sums and e_k(a),e_k(b) for k<R agree, but the unordered root sets differ. Sort both real tuples in decreasing order and set d0=||a−b||∞>0.

For small ε>0, use normalized positive spectra
    λ_i(ε)=1/R+ε a_i,   μ_i(ε)=1/R+ε b_i .
Their sums are one; take ε so all entries are in [3/(4R),5/(4R)]. They have separation d0 ε and monic-polynomial coefficients identical except the constant, whose difference is c0 ε^R (translate and scale P,Q). We show a bound stronger than closeness of the finite observed moments: the **whole matrix laws** have χ² divergence O_{R,D}(ε^(2R)), hence TV O_{R,D}(ε^R).

Let Y columns y_i∈C^D be independently circular Gaussians of covariance λ_i I_D. Their raw density w.r.t. ordinary complex-coordinate Lebesgue measure is
    f_λ(y)=π^(-DR) ∏_i λ_i^(-D) exp(−Σ_i ||y_i||²/λ_i).
Then W(y)=YY*/D, T(y)=Σ_i||y_i||²/D, X=W/T. Under the normalized density T f_λ the pushforward X is precisely ν_{λ,D}. Since W,T,X are invariant under permutation of the columns of Y, one may replace f_λ by its symmetrized density
    bar f_λ(y)= (1/R!) Σ_{π∈S_R} f_(πλ)(y).
The weighted density T bar f_λ still integrates to one and has the same observed law. For any fixed y it is symmetric analytic in the positive λ.

Taylor expand bar f_{λ(ε)}(y) as a function of ε around 0, and similarly for μ. For every k<R the coefficient of ε^k is a homogeneous symmetric polynomial of degree k in the entries a_i (or b_i), with coefficients depending on y. This follows directly from the multivariable derivative expansion of a symmetric function at the all-equal point. By the fundamental theorem of symmetric polynomials, such a symmetric polynomial is a polynomial in e_1,...,e_k; since these agree for a and b, the Taylor coefficients match pointwise through order R−1.

Set S=Σ||y_i||². Along both perturbation paths, λ_i stay in [3/(4R),5/(4R)]. Each derivative of order ≤R of f_(πλ(ε)) is bounded in absolute value by
    C (1+S)^R exp(−(4R/5) S)
uniformly in π, ε in the chosen small interval, and y, with C depending on R,D and fixed a,b. Indeed differentiating the finite product of factors λ_i^(-D) exp(−||y_i||²/λ_i) contributes only bounded inverse powers of λ_i, coefficients from a_i or b_i, and a polynomial of degree at most the derivative order in the squared norms. The original exponential is at most exp(−S/(5/(4R))). Taylor's theorem with remainder therefore yields the exact pointwise bound
    |bar f_λ(y)−bar f_μ(y)|
       ≤ C ε^R (1+S)^R exp(−(4R/5) S).                       (14)
Multiplying by T and integrating proves total variation O(ε^R) even before mapping to X. In particular no Hölder bound with exponent strictly greater than 1/R can hold uniformly as ε→0.

For the stronger sampling lower bound, every symmetrized denominator satisfies
    bar f_μ(y) ≥ c exp(−(4R/3) S)
with c>0 depending only on the fixed R,D (uniform over the chosen λ interval). This follows from every factor's prefactor being bounded below and λ_i≥3/(4R). For the two **normalized weighted raw probability measures** with densities Tbar f_λ and Tbar f_μ, their χ² divergence obeys
    χ² ≤ ∫ T [bar f_λ−bar f_μ]² / bar f_μ dy
        ≤ C' ε^(2R) ∫ (S/D)(1+S)^(2R)
                    exp(−(8R/5−4R/3) S) dy
        ≤ C_{R,D} ε^(2R).                                  (15)
The exponent coefficient 8/5−4/3 is strictly positive; the Gaussian polynomial integral in finite real dimension 2DR is finite. The point T=0 has zero measure; the displayed ratio there can be assigned zero. The χ² identity is exact (first ≤ can be equality); data processing contracts χ² under the measurable map W/T, by conditional expectation and Jensen. Hence χ²(ν_{λ,D} || ν_{μ,D}) is bounded by the same constant times ε^(2R).

For N independent observations, product χ² = (1+one-copy χ²)^N−1, by multiplying likelihood-ratio second moments. If N≤c' ε^(-2R) with c' sufficiently small, this is ≤1/4. Then TV of the product laws is at most 1/2 sqrt(χ²) ≤1/4 by Cauchy–Schwarz. On the other hand an estimator succeeding with probability≥3/4 at each of the two spectra at error tolerance d0 ε/3 would distinguish the two laws by nearest estimated spectrum, with each test error≤1/4. Such a test forces TV≥1/2 (sum of two errors≥1−TV), contradiction. Adjusting constants from ε to the target tolerance proves (3).

For the physical single-site model, if the local dimension d has a Weyl basis of d² unitary operators and R≤d², the arbitrary normalized probability vectors just constructed are exactly normalized Choi spectra of the corresponding Pauli/Weyl mixtures (append zero probabilities). Thus the lower bound is not merely an unphysical spectral proxy in that allowed dimensional regime. It is not a lower bound for a narrower tensor-product rank profile where the perturbed tuples need not factor.

## 6. Significance and audit limits

The source's forward theorem and Gu's exact D≥3 inversion are unaffected and credited. Our sign-matching test argument provides uniform quantitative stability in elementary symmetric coordinates even at collisions of hidden eigenvalues, and the sharp root exponent and sample-rate lower construction explain why recovering the spectrum itself is intrinsically ill-conditioned near uniformity. The upper rate is uniform in retained dimension because the features are symmetrized and self-bounded; one can likely improve D-dependence by exploiting more within-state information, but that is not needed for the exact fixed-D exponent. Full infinite-rank recovery, raw-intensity models, finite-time dynamics, generic convergence, finite-density correlated errors, incomplete state tomography, and lower bounds for every joint restricted profile are not claimed.

Bounded prior search of exact source and C19 stability terms found Gu's finite-grid inversion with the explicit open stability caveat; no identical sharp quantitative result was located. Standard ingredients (fractional-power Laplace integral, fundamental theorem symmetric polynomials, Rouché root bound, Hoeffding, χ² testing) are not claimed as new. Claim only their new quantitative combination for the exact CIE inverse. Independent mathematical/source audit PASS on the original exact logic, SHA 2f3ac65ddf44f8e81f03c8d9fe8ecd1509731397138708a895e6883a1839b546; see adjacent audit note. This version makes the display-only bar notation repair and records that review. No Lean verification.
