# Exact fixed-small-dimension spectral volume asymptotics for absolute separability and absolute PPT

**Private mathematical candidate, 2026-12-03 UTC.** Jaime Nistal with Codex assistance. No human peer review or Lean endpoint is claimed at this checkpoint. This does not settle equality of the absolute separable and absolute PPT sets at any new fixed finite dimension.

## Question and source

Anh T. Tran, *Purity maxima, absolute separability, and spectral volumes of absolutely PPT states*, arXiv:2611.01492v1 (1 November 2026), Theorem D and Section 7 establish the common asymptotic order of CAS, AS and APPT spectral volume under the uniform measure on spectra, for every fixed smaller local dimension m and n tending to infinity. Section 8 concludes by explicitly identifying their exact volumes, or asymptotics relative to CAS, as open. This note answers that asymptotic alternative for both AS and APPT, not the exact finite-dimensional volumes.

Primary sources:
- Tran, https://arxiv.org/html/2611.01492v1, especially Theorem D, Section 7 and the last part of Section 8.
- Ahiable–Kothakonda–Winter, *The geometry of absolute separability and other convex matrix properties from spectrum*, arXiv:2608.03390v2, Section 6.3, https://arxiv.org/html/2608.03390v2. They determine the inner polytope's volume and compare the spectral volumes numerically.
- Kondra–Barrios Hita–Neumann–Kampermann–Bruß, *Fundamental limitations on entanglement extraction from purity*, arXiv:2605.29197v1, supplemental Section A Lemma 1 (trace-norm bound on trace-one block-positive operators) and Theorem 1 (CAS ratio characterization), https://arxiv.org/abs/2605.29197.
- Arunachalam–Johnston–Russo and Johnston–Patterson: standard dual entanglement-witness characterization of absolute separability via the rearranged spectral pairing. We derive the needed pairing below.
- Hildebrand's criterion is the classical full APPT spectral characterization. Our argument only needs its elementary necessary condition from the partial transpose of a maximally entangled rank-m projector, so does not require the converse.

Bounded primary-source and formal-repository search on 2026-12-03 found the prior common-order bounds, exact CAS and outer-polytope volume formulas, but no exact AS/APPT ratio or dimension-uniform stability of the witness trace-norm bound. Priority is not guaranteed.

## Statement

Fix integer m≥2. For every n≥m set D=mn, and let V_AS(m,n), V_APPT(m,n), V_CAS(m,n) be the normalized Euclidean volumes in the **eigenvalue simplex** Delta_{D-1}={lambda_i≥0, sum lambda_i=1} of the respective spectral sets. AS means every unitary conjugate of the density matrix is separable across C^m:C^n; APPT means every unitary conjugate has positive partial transpose. CAS is complete absolute separability as in Kondra et al., whose established spectral characterization is lambda_max/lambda_min≤(m+1)/(m-1), with positive minimum.

Write
    q=m(m-1)/2,   p=m(m+1)/2,   alpha=(m-1)/2=q/m.
Then, with m fixed and n→∞,
    V_AS(m,n)/V_CAS(m,n) → q^q p^p / (q! p!),
    V_APPT(m,n)/V_CAS(m,n) → q^q p^p / (q! p!).
In particular V_AS(m,n)/V_APPT(m,n) → 1. More explicitly both AS and APPT volumes are asymptotic to
    [q^q p^p/(q!p!)] sqrt(2*pi*alpha*(1+alpha)*mn)
       [alpha^alpha/(1+alpha)^(1+alpha)]^(mn).
All volumes here are uniform spectral volumes, not the Hilbert–Schmidt measure on physical density matrices. The conclusion is an asymptotic proportion of AS spectra conditional on APPT, not a probability statement about physical random quantum states with another spectral distribution.

The key deterministic new estimate is stated in Section 2. The proof first establishes dimension-uniform witness stability.

## 1. Dimension-uniform stability of the block-positive trace-norm bound

For any trace-one Hermitian block-positive operator W on C^m⊗C^n, m≥2, n arbitrary, let
    deficit = m - ||W||_1.
Then deficit≥0 and
    ||W||_infty ≤ 1/m + 4m sqrt(deficit).                       (1)
Here block-positive means <a⊗b,W(a⊗b)>≥0 for all complex local vectors; ||.||_1 is nuclear/trace norm and ||.||_infty is operator norm. All constants are independent of n.

Choose an arbitrary orthonormal basis on C^m and write W=(W_ij) as m-by-m blocks acting on C^n. Set t_i=Tr W_ii. Block positivity gives W_ii≥0, t_i≥0, sum t_i=1. For every unit b, positivity of the restriction to C^m⊗b gives
    |<b,W_ij b>|² ≤ <b,W_ii b><b,W_jj b>.
For any unitary U on C^n, diagonalize U in an orthonormal basis b_l. The triangle inequality for Tr(U W_ij) and Cauchy–Schwarz yield
    |Tr(U W_ij)| ≤ sum_l sqrt(<b_l,W_ii b_l><b_l,W_jj b_l>)
                   ≤ sqrt(t_i t_j).
Maximization over U (polar decomposition) thus gives t_ij:=||W_ij||_1 ≤sqrt(t_i t_j), also valid for i=j. Consequently
    ||W||_1 ≤ sum_ij t_ij ≤ (sum_i sqrt(t_i))² ≤ m.              (2)
The standard bound in (2) is credited to Kondra et al. (the geometric-mean version is the immediate strengthened intermediate inequality needed here).

Let S=sign(W), taking sign +1 on any zero eigenspace, so S is a self-adjoint unitary and SW=|W|. For each pair i,j take a unitary polar extension U_ij with W_ij=U_ij A_ij, A_ij=|W_ij|≥0. Put
    gamma_ij=t_ij-Re Tr(S_ji U_ij A_ij).
The block S_ji is a contraction; hence gamma_ij≥0. Summing and using (2),
    sum_ij gamma_ij = sum_ij t_ij - ||W||_1 ≤ deficit.           (3)

For clarity write J_i:C^n→C^{mn} for the i-th coordinate embedding. The embedded polar term is J_i U_ij A_ij J_j*. For Y_ij=(S J_i U_ij - J_j) A_ij^(1/2), expansion using the two isometries yields
    ||Y_ij||_F² = 2 gamma_ij.
By the Schatten product inequality, ||Y_ij A_ij^(1/2) J_j*||_1 ≤ sqrt(2 gamma_ij t_ij). As SW=|W|, summing the embedded terms and Cauchy–Schwarz give
    || |W| - sum_j J_j (sum_i A_ij) J_j* ||_1
         ≤ sum_ij sqrt(2 gamma_ij t_ij)
         ≤ sqrt(2m deficit).                                   (4)

For fixed j, write D_ij=S_ij* S_ij. These are positive contractions and sum_i D_ij=I, because S is unitary. Direct expansion, using W Hermitian and S self-adjoint, gives
    ||(S_ij-U_ij)A_ij^(1/2)||_F²
      = 2 gamma_ij - Tr[(I-D_ij)A_ij].
Therefore
    Tr[(I-D_ij)A_ij] ≤ 2 gamma_ij.                             (5)
For arbitrary positive contraction D and positive A, using
    A - sqrt(D) A sqrt(D)
      = (I-sqrt(D)) A + sqrt(D) A (I-sqrt(D))
and (I-sqrt D)²≤I-D, we have
    ||A-sqrt(D)A sqrt(D)||_infty
         ≤ 2 sqrt(||A||_infty Tr[(I-D)A]).
Indeed each summand's operator norm is bounded by the product of the operator norms of (I-sqrt D) sqrt A and sqrt A, the former at most its Frobenius norm. Applying (5) and ||A_ij||_infty≤t_ij yields
    A_ij ≤ b D_ij + 2 sqrt(2 gamma_ij t_ij) I,
where b=max_i t_i since ||A_ij||_infty≤sqrt(t_i t_j)≤b. Summing over i and then using (3) gives
    ||sum_i A_ij||_infty ≤ b + 2 sqrt(2m deficit).                (6)
Combining (4) (operator norm ≤ trace norm) and (6),
    ||W||_infty ≤ b + 3 sqrt(2m deficit).                        (7)

It remains to estimate b. The vectors u=(sqrt(t_i)) and e=(1/sqrt m,...,1/sqrt m) have Euclidean norm one. From (2),
    <u,e> ≥ sqrt(1-deficit/m),
    ||u-e||² ≤ 2 deficit/m.
For each i,
    |t_i-1/m| = |u_i-e_i|(u_i+e_i) ≤ 2 sqrt(2 deficit/m).
Thus b≤1/m+2 sqrt(2 deficit/m). By m≥2, 3 sqrt(2m)+2 sqrt(2/m)≤3m+2≤4m. Inserting into (7) proves (1).

In particular, any sequence of normalized block-positive witnesses approaching the extreme trace norm m also satisfies limsup of operator norm ≤1/m, *even when n varies*. This quantitative rigidity is what makes the asymptotic separability argument possible. No classification of exact equality witnesses is needed.

## 2. A deterministic second-order spectral separability criterion

Let D=mn, n≥m≥2, and let x_1≥...≥x_D≥0 be an unnormalized spectrum. Write b=x_D and g_j=x_j-x_{j+1} for j<D. Let
    h_j = min(j,q) - max(0,j-(D-p)),
    L = sum_{j=q}^{D-p} g_j,
    M = sum_{j<q} j g_j + sum_{j>D-p}^{D-1} (D-j) g_j,
    B = (1/m) sum_{j=1}^{D-1} h_j g_j.
There is no ambiguity in these ranges since D≥m²=p+q. Empty sums are zero.

A necessary APPT condition is b≥B. For L>0 the following sufficient condition holds for **absolute separability**:
    b ≥ B + 8m² M²/L.                                         (8)
We also retain b≥0. Hence the APPT set and AS set in this gap-coordinate region differ, at worst, in a shell whose width in the minimum-eigenvalue coordinate is O_m(M²/L).

To prove this, use W0=(|Psi_m><Psi_m|)^Gamma, with Psi_m=(1/sqrt m) sum_{i=1}^m |ii>. It is trace-one block-positive, and is a decomposable witness with eigenvalues -1/m (q times), 0 (D-m² times), +1/m (p times). If eigenvalues of W0 are in ascending order, their j-th cumulative sum S_j(W0)=-h_j/m. Sorting x descending against them is realized by a global unitary. APPT implies the pairing with W0 is nonnegative, i.e.
    b+sum_j g_j S_j(W0)=b-B≥0.

For sufficient AS, first recall the elementary dual cone argument. The separable PSD cone is generated by product rank-one projectors and is closed: their normalized unit generators form a compact set, whose convex hull is compact in finite dimension, and each normalized conic ray is controlled by its trace. Its dual consists exactly of block-positive Hermitian matrices. Nonzero BP W has Tr W>0: the product-basis diagonals are nonnegative, and if the trace is zero then for every product orthonormal basis all diagonals vanish. Every product unit vector extends to such a basis, so its quadratic expectation is zero on every product unit vector. Polarizing separately in the two factors forces W=0. Thus we may restrict to trace-one BP witnesses.

For a trace-one BP W, write eigenvalues in ascending order and S_j(W) for the cumulative sums. The minimum over global U of pairing with diag(x) is
    min_U Tr(W U diag(x) U*) = sum_i x_i mu_i
                             = b+sum_j g_j S_j(W).
The first equality is the ordinary rearrangement/Birkhoff inequality (overlap squares of orthonormal eigenbases form a doubly stochastic matrix), with equality by aligned eigenbases; the second is telescoping. Consequently x is absolutely separable if these pairings are all nonnegative.

Let dW=m-||W||_1≥0. For the central range q≤j≤D-p,
    -S_j(W)≤Tr W_-=(||W||_1-1)/2=alpha-dW/2=h_j/m-dW/2.
For j<q, inequality (1) gives
    -S_j(W)≤j||W||_infty≤h_j/m+4m j sqrt(dW).
For j>D-p, using sum mu_i=1,
    -S_j(W)=sum_{i>j} mu_i-1
            ≤(D-j)||W||_infty-1
            ≤ h_j/m+4m(D-j)sqrt(dW).
All g_j≥0, so
    -sum_j g_j S_j(W) ≤ B - L dW/2 +4m M sqrt(dW)
                       ≤ B + 8m² M²/L.
The last bound is completion of the square in sqrt(dW), valid for L>0. This proves (8) by separation. This calculation also shows why the *two tail groups*, rather than the full eigenvalue-range condition, determine the leading separability threshold.

## 3. Ordered exponential gaps and a tilted law

The spectral sets are permutation-invariant; their relative volume equals the fraction of the ordered simplex they occupy. The invertible affine map from its ordered simplex to an ordinary simplex is
    z_j=j(x_j-x_{j+1}), j<D;  z_D=D x_D,
    sum_j z_j=1.
The Jacobian is constant and therefore preserves normalized volume.

A uniform simplex point has the law z_j=E_j/(sum E_i), independent E_i distributed exponentially with rate one. (For completeness, transform independent exponential coordinates by total s=sum E_i and proportions z_i; the density separates as exp(-s) s^(D-1) times constant simplex Lebesgue density.) All criteria are homogeneous, so we dispense with the common normalization and instead use independent
    g_j=E_j/j, j<D,      b=E_D/D.
The g_j have exponential rates j, independent of b of rate D.

With B,L,M from Section 2, conditional over g, the APPT probability is at most
    exp[-D max(0,B)].
The AS probability is at least
    exp[-D max(0,B+8m² M²/L)],
where L>0 almost surely because the central range is nonempty and each gap is positive almost surely. These statements bound actual AS and APPT volumes by the corresponding expectations; AS⊂APPT.

Define the untruncated head–tail integral
    Z_D = E exp(-D B)
        = product_{j=1}^{D-1} j/(j + D h_j/m).                  (9)
Every rate r_j=j+D h_j/m is positive when n≥m≥2. For j≤D-p, h_j≥1. For j>D-p write ell=D-j, 1≤ell≤p-1:
    r_j = D-ell + D(ell-m)/m = ell(D/m-1)>0.
Thus (9) is well-defined, including negative h_j.

Let P_tilt be the probability measure with density exp(-D B)/Z_D relative to the g-law. By factorization, under P_tilt the g_j remain independent exponentials, now with rates r_j. Then
    V_APPT/Z_D ≤ E_tilt exp[-D (max(0,B)-B)] ≤1,
and
    V_AS/Z_D ≥ E_tilt exp[-D (max(0,B+8m² M²/L)-B)].           (10)
The exponent argument on the right of (10) is nonnegative, because max(0,B+c)≥B for c≥0. The integrand is in [0,1].

Fix m and let D=mn→∞. In the central range q≤j≤D-p, r_j=j+alpha D. Hence
    E_tilt L = sum_{j=q}^{D-p} 1/(j+alpha D)
             → ell_m := log((1+alpha)/alpha)>0,
    Var_tilt L = sum_{j=q}^{D-p} 1/(j+alpha D)² = O_m(1/D).
The convergence of the mean is a Riemann sum, and Chebyshev implies L→ell_m in probability.

For the finitely many top/bottom gap indices, r_j is order D with fixed m-dependent positive factors (top: j(1+D/m); bottom: ell(D/m-1)); thus each g_j has mean O_m(1/D) and variance O_m(1/D²). Consequently M=O_P(1/D), E_tilt M²=O_m(1/D²). The noncentral part of B tends to zero in probability, leaving B=alpha L+o_P(1)→alpha ell_m>0. Since L is bounded away from zero with probability tending to one,
    D M²/L →0  in probability
by Markov. With probability tending to one B>0, and there
    D (max(0,B+8m² M²/L)-B) = 8m² D M²/L →0
in probability. The bounded integrand in (10) therefore tends to one in expectation (e.g. use P(|X-1|>epsilon) and boundedness).

It follows by sandwiching V_AS≤V_APPT that
    V_AS/Z_D →1,       V_APPT/Z_D →1.                         (11)
The actual volume of the uniform-rank-m head–tail outer polytope has the same asymptotic, as can also be seen from its upper integrand. Thus APPT and AS occupy asymptotically all of that outer polytope; no sufficiency assertion for a fixed finite-dimensional outer polytope is made.

## 4. Exact constant

The known CAS condition x_1≤[(m+1)/(m-1)]x_D is exactly b≥alpha sum_{j<D}g_j. In the same coordinates its relative volume is therefore
    V_CAS = product_{j=1}^{D-1} j/(j+alpha D).
The ratio Z_D/V_CAS cancels all central factors q≤j≤D-p. For the fixed top indices j=1,...,q-1 its factor is
    (j+alpha D)/(j+D j/m) → q/j.
For the fixed bottom offsets ell=D-j=1,...,p-1 its factor is
    (D-ell+alpha D)/(ell(D/m-1)) → p/ell.
Thus
    Z_D/V_CAS → [q^(q-1)/(q-1)!][p^(p-1)/(p-1)!]
              = q^q p^p/(q!p!).
Combine with (11).

If desired, the gamma-product identity gives
    V_CAS = Gamma(D) Gamma(1+alpha D)/Gamma((1+alpha)D).
Stirling's asymptotic yields
    V_CAS ~ sqrt(2*pi*alpha*(1+alpha)*D)
              [alpha^alpha/(1+alpha)^(1+alpha)]^D,
which yields the explicit statement above.

## Scope and consequences

- This answers the asymptotics-relative-to-CAS alternative in Tran's Section 8 for **all fixed m≥2** and n→∞, in both AS and APPT, not just the exponential decay or common order.
- It proves a strong form of the asymptotic version of E19: the volume ratio AS/APPT tends to one. This is compatible with finite counterexamples, and does not resolve equality of the sets.
- The new deterministic criterion (8) and witness stability (1) are valid for every n≥m, including beyond the asymptotic regime. Their constants are intentionally not optimized.
- Exact finite-dimensional spectral volumes remain outside scope.
- No claim of new record or priority beyond the bounded search, no human review or Lean yet.
