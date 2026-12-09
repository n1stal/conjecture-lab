# Mouchet C∞: full asymptotic angular-energy conjecture and optimizer-density rigidity

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Original scope and literature

Amaury Mouchet, "Upper and lower bounds for an eigenvalue associated with a positive eigenvector", arXiv:math/0505541v1 (2005), Journal of Mathematical Physics 47 (2006), 022109, DOI 10.1063/1.2168124. Primary arXiv PDF https://arxiv.org/pdf/math/0505541, p.11, §4, Conjecture 4 (C∞) and Remark 5. Defines the domain Q_N of N distinct point positions in Euclidean R^d and F_N as the sum of the three angle cosines in every unordered triangle. In d=3, the conjecture asserts that maximizing configurations asymptotically correspond to points uniformly distributed on a sphere, and sup F_N = (2/9)N^3+o(N^3). Remark 5 explicitly describes the uniform density interpretation of uniform distribution of points as N→∞. Translation, rotation and dilation invariance mean the geometric conclusion has to be modulo similarities. We prove BOTH numerical and geometric claims, the latter in the uniform empirical density sense, and even for arbitrary asymptotically maximizing sequences. We do not assert a finite-N optimizer is exactly cospherical, nor a Hausdorff/no-exception conclusion from the density statement.

Same original distinct question reiterated in Mouchet, "Bounding the ground-state energy of a many-body system with the differential method," arXiv:nucl-th/0506069v2 (2005), Nuclear Physics A 765 (2006), 319–341, DOI 10.1016/j.nuclphysa.2005.10.015, §3.1, eqs. (17),(28) and Fig.3 https://arxiv.org/pdf/nucl-th/0506069. Independent survey Jean-Baptiste Hiriart–Urruty, "A new series of conjectures and open questions in optimization and matrix analysis," ESAIM COCV 15 (2009), 454–470, p.458–459, Problem 4, (4.1),(4.4): https://www.numdam.org/item/COCV_2009__15_2_454_0.pdf . Explicit asymptotic objective and uniform-sphere conjecture. The original experiments with tens of particles and continuum sphere evaluation gave the lower candidate, not a universal upper bound.

Separate Conjectures C5, C6 and C8 concern fixed N and are NOT asserted solved here. Jinze Zhao's Oct 2 2026 arXiv:2610.03207 https://arxiv.org/abs/2610.03207 disproves exact C8 via antiprism derivative; its vertex-sum Lemma 2.1 agrees with the elementary identity used below. It does not address C∞. Search through Dec9 2026 for Mouchet + angular energy + asymptotic + 2/9 + sphere, Hiriart–Urruty (4.4), and alternate spatial-rank trace/variance formulations found no direct C∞ resolution; exact registry checks ongoing. Do not claim an exhaustive novelty search.

## Theorem

For any N≥3 and distinct x_1,...,x_N in R³, set U(z)=z/|z| if z≠0 and U(0)=0, and define the literal objective
  F_N(x)=Σ_{1≤i<j<k≤N} [ U(x_j−x_i)·U(x_k−x_i) + U(x_i−x_j)·U(x_k−x_j) + U(x_i−x_k)·U(x_j−x_k) ].
This also defines the correct values for collinear triples. With M_N=sup over all these configurations,
  (2/9)N(N−1)(N−2) ≤ M_N ≤ (2/9)(N³−N)−N(N−1)/2.
Consequently M_N/N³→2/9. Moreover for any sequence of configurations with F_N/N³→2/9 (in particular any optimizing or asymptotically optimizing sequence), there exist translations and positive dilations such that the transformed empirical probability measures converge weakly to normalized uniform surface measure on the unit sphere S². Thus all asymptotic optimizer distributions are spherical and uniform modulo Euclidean similarities. Distinctness is only within each configuration, as original domain.

## 1. Projection-rank upper bound

Write σ for normalized area measure on S² and V_i=N^{-1}Σ_j U(x_i−x_j), including zero self term. Expanding the squared norm of each sum, each distinct triple contributes its three angle cosines once after the factor 1/2, and there are N(N−1) self-square terms. Exactly
  F_N=(N²/2)Σ_i |V_i|²−N(N−1)/2.

For any z∈R³,
  U(z)=2 ∫_{S²} ω sgn(z·ω) dσ(ω).
For z=0 use sgn(0)=0. For z≠0 rotate z to the north pole. Perpendicular components cancel by reflection, and the axial component is E|ω_z|=1/2 because the z-coordinate of a uniform S² point is uniform on [−1,1]. This proves the identity. Also ∫ ω_a ω_b dσ = δ_ab/3 by reflections, permutation symmetry, and Σω_a²=1.

Define projection rank score
  H_i(ω)=N^{-1}Σ_j sgn((x_i−x_j)·ω),  W_i=(3/2)V_i.
Almost every direction ω avoids all N(N−1)/2 perpendicular great circles from distinct pairs. For these ω, the projections x_i·ω have distinct ranks r=1,...,N and the multiset of H_i is precisely h_r=(2r−N−1)/N. The squared rank average is
  N^{-1}Σ_i H_i(ω)²=(N²−1)/(3N²),
by Σ_r (2r−N−1)²=N(N²−1)/3.

By the above directional identity, ∫ ω H_i(ω)dσ=V_i/2. Therefore W_i·ω is the orthogonal projection of H_i onto the 3-dimensional space of linear coordinate functions: ∫ ω(H_i−W_i·ω)dσ=0, because ∫ωω^T dσ=I/3. In particular the nonnegative squared error
  ε_N = N^{-1}Σ_i ∫|H_i(ω)−W_i·ω|²dσ
equals
  (N²−1)/(3N²) − (1/(3N))Σ_i |W_i|².
Hence N^{-1}Σ_i |V_i|² = (4/9)(1−1/N²)−(4/3)ε_N. Substitution gives the exact defect identity
  F_N = (2/9)(N³−N) − N(N−1)/2 − (2/3)N³ ε_N.             (A)
Nonnegativity gives the asserted universal upper bound without any cospherical or convexity hypothesis.

## 2. Matching leading-order lower bound

Take N independent σ-uniform sphere points, pairwise distinct almost surely because σ has no atoms. For fixed x in S² and Y∼σ, E U(x−Y)=(2/3)x. Indeed rotational symmetry makes the average a multiple of x; t=x·Y is uniform on [−1,1], so
  x·U(x−Y)=sqrt((1−t)/2)
and the average of this coordinate is ∫_0^1 sqrt(s) ds=2/3. Alternatively, the projection rank score for fixed x and direction ω is E_Y sgn((x−Y)·ω)=x·ω, giving the same average by the directional identity.

Conditional on each vertex x, the two outgoing unit directions to independent other vertices have expected dot product |E U(x−Y)|²=4/9. The expected sum of three angle cosines over the whole configuration is thus (4/9)3 C(N,3)=(2/9)N(N−1)(N−2). Since all sampled points are distinct almost surely, M_N is at least this expectation. Combining with (A), the original numerical asymptotic follows with O(N²) remainder bounds. In any sequence F_N/N³→2/9, (A) implies ε_N→0.

## 3. Distribution of W_i tends to σ

Always |V_i|≤1, thus W_i lie in the compact ball B of radius 3/2. Let ν_N=N^{-1}Σ_i δ_{W_i}. Every subsequence has a weakly convergent subsubsequence by compactness, with limit ν supported on B. We prove ν=σ for all such limits.

Fix any Lipschitz test f on [−3/2,3/2], with constant L. For almost all ω, the H_i multiset is the deterministic rank grid h_r, so
 |∫ f(w·ω)dν_N(w) − N^{-1}Σ_{r=1}^N f(h_r)| ≤ (L/N)Σ_i |W_i·ω−H_i(ω)|.
Integrate in ω and apply Cauchy–Schwarz to obtain at most L sqrt(ε_N). The grid average tends to (1/2)∫_{−1}^1 f(t)dt by Riemann sums. On the chosen weakly convergent subsubsequence, for every ω the first integral converges to ∫ f(w·ω)dν(w); bounded convergence then shows the absolute difference from the uniform-interval average has integral zero over ω. The function of ω in question is continuous, by uniform Lipschitz continuity on B, and every nonempty open subset of S² has positive σ mass. Therefore the difference vanishes for all ω.

This holds for each Lipschitz test f, hence every one-dimensional projection of ν is uniform on [−1,1], exactly the same as σ. To avoid invoking a strong theorem, take f(t)=t^k, k≥0. Equality of projection moments holds on S² and by homogeneity in every direction of R³. Comparing coefficients of the polynomial in the direction coordinates gives equality of all mixed monomial moments. Polynomial approximation on the compact ball (Stone–Weierstrass) then identifies ν=σ. Thus ν_N→σ along the whole sequence.

## 4. Near-collinarity of corresponding chords

For an ordered pair i,j put
 D_{ij} = |U(x_i−x_j)−U(W_i−W_j)| ∈ [0,2].
We show its average over all N² pairs tends to zero.

For generic ω, rank scores have the same ordering as the projected x_i. Thus sgn((x_i−x_j)·ω)=sgn(H_i−H_j). If |H_i−H_j|>η>0 and |H_i−W_i·ω|+|H_j−W_j·ω|<η, the signs of (x_i−x_j)·ω and (W_i−W_j)·ω agree. For each rank grid point, the number of points within gap η is at most ηN+1 (spacing 2/N), so the average fraction of ordered pairs of scores with gap ≤η is at most η+1/N. By Markov applied to the square of the sum of the two nonnegative errors, the joint probability of error sum ≥η over uniform i,j and σ direction ω is at most 4ε_N/η². Hence
  E_{i,j,ω} 1_{sgn((x_i−x_j)·ω)≠sgn((W_i−W_j)·ω)}
     ≤ η + 1/N + 4 ε_N/η².
Choose η→0 slowly enough, e.g. ε_N^{1/4}+1/N, to make this vanish.

For nonzero vectors a,b, the σ-measure of directions with opposite signs of dot products is angle(a,b)/π: project the spherical direction onto the plane spanned by a,b, whose azimuth is uniform by rotational invariance, and count the two angular wedges. This holds also for parallel/antiparallel vectors by direct check. Thus |U(a)−U(b)|=2sin(angle/2)≤ angle ≤π times the sign-mismatch probability. If a≠0 and b=0, this probability is one and the same inequality holds with D=1. If both are zero (our self pairs), D=0. It follows that
  d_N=N^{-2}Σ_{i,j}D_{ij}→0.                                (B)

## 5. Selecting anchors and recovering normalized coordinates

For each i let d_i=N^{-1}Σ_j D_{ij}. Because ν_N→σ, the probability for uniform i,j that |W_i−W_j|≥1 tends to 3/4 (for independent σ points the dot product is uniform [−1,1], and this event is t≤1/2). Product weak convergence follows from polynomial/tensor tests or compactness; the equality-distance boundary has zero σ⊗σ mass. In particular the probability p_N is bounded away from zero. Conditional expectation of d_i+d_j+D_{ij} on this event is at most 3d_N/p_N by (B). Select a pair a=a_N,b=b_N in this event with
  |W_a−W_b|≥1,  d_a+d_b+D_{ab}≤3d_N/p_N→0.
The anchors are distinct, and |x_b−x_a|>0. Define a legitimate translation plus positive scale by
  λ_N=|W_b−W_a|/|x_b−x_a|>0,  y_i=W_a+λ_N(x_i−x_a).
Then y_a=W_a, and
  e_N:=|y_b−W_b|=|W_b−W_a| D_{ab}≤3 D_{ab}→0.
Define L_N as the affine line through W_a,W_b.

It suffices to prove the asserted empirical convergence on a subsubsequence of any subsequence: since W_a,W_b lie in compact B with separation ≥1, pass to a subsubsequence where they converge to A,B_0, |A−B_0|≥1. (B_0 denotes a point, not the ball.) Their affine lines then converge to line L through A,B_0, with the distance-to-line functions converging uniformly on the compact ball. For every δ>0, Portmanteau and ν_N→σ give
  limsup_N N^{-1}#{i: dist(W_i,L_N)≤δ} ≤ σ{w:dist(w,L)≤2δ},
which tends to zero as δ↓0 because the intersection of a line with S² has at most two points.

Fix δ>0, and consider i with dist(W_i,L_N)>δ. Let u=U(W_i−W_a), v=U(W_i−W_b); both defined and nonzero. The sine of their mutual angle is
  s=|u×v|=|W_b−W_a| dist(W_i,L_N)/(|W_i−W_a| |W_i−W_b|) ≥ δ/9,
since all W vectors have norm ≤3/2. Let z=y_i−W_i. For unit r write P_{r^⊥} for orthogonal projection onto its perpendicular plane. The first anchor gives
  |P_{u^⊥}z|=|P_{u^⊥}(y_i−y_a)|≤D_{ia}|y_i−y_a|≤D_{ia}(|z|+3).
The second gives
  |P_{v^⊥}z|≤D_{ib}|y_i−y_b|+e_N≤D_{ib}(|z|+3+e_N)+e_N.
These follow because chord directions of y equal those of x (positive λ_N), and projection is norm-nonincreasing; projection of W_i−W_a or W_i−W_b onto the respective normal plane is zero.

For any z and two unit directions u,v with s>0, decomposing z=(z·u)u+P_{u^⊥}z gives
  s |z·u|≤ |P_{v^⊥}z|+|P_{u^⊥}z|,
hence |z|≤(2/s)(|P_{u^⊥}z|+|P_{v^⊥}z|). Thus, for all large N with e_N≤1 and D_{ia}+D_{ib}≤τ,
  |z|≤(18/δ)[τ(|z|+4)+e_N].
If τ≤δ/36, this implies
  |y_i−W_i|≤(36/δ)(4τ+e_N).                               (C)

For each fixed τ>0, the fraction of i with D_{ia}+D_{ib}>τ is at most (d_a+d_b)/τ→0. Given ρ>0 and any desired discarded fraction, first choose δ>0 small enough to make σ{dist(w,L)≤2δ} tiny, then τ≤δ/36 so small that 144τ/δ<ρ/2, then use e_N→0 in (C). This shows N^{-1}#{i:|y_i−W_i|>ρ}→0 on the chosen subsubsequence. If the convergence failed on the full sequence, a violating subsequence would admit such a subsubsequence, contradiction. Thus convergence in empirical probability holds for the whole sequence.

Finally for any bounded Lipschitz f on R³, |N^{-1}Σ_i f(y_i)−N^{-1}Σ_i f(W_i)|→0 (separate indices with error ≤ρ and then send ρ→0). From ν_N→σ, bounded-Lipschitz characterization of weak convergence proves N^{-1}Σ_i δ_{y_i}→σ. This establishes the original geometric conjecture in the explicit asymptotic density sense and does not need compactness of the original point clouds or assumed size/shape normalization.

## Historical precursors and prior work

An important earlier physical source is T. K. Rebane, "Energy of a system of gravitating bosons," Soviet Physics JETP 72(6) (1991), 924–929; Russian original Zh. Eksp. Teor. Fiz. 99 (1991), 1658–1667. English PDF https://jetp.ras.ru/cgi-bin/dn/e_072_06_0924.pdf . On pp.926–927 Rebane derives the same geometric angular maximum from boson ground-state energy, and computes the sphere average angle cosine 4/9, implicitly extrapolating optimality from regular-polyhedron configurations. That extrapolation is not a global proof (the regular cube is not even optimal for N=8 by Mouchet's own 2005 comparison). Rebane gives no arbitrary-configuration inequality with coefficient 4/9 or empirical rigidity argument.

T. K. Rebane, "Energy bounds for a system of gravitating bosons", Theoret. Math. Phys. 162:3 (2010), 347–351, DOI 10.1007/s11232-010-0027-1; primary Russian version TMF 162:3, 416–421, DOI 10.4213/tmf6479, full PDF https://www.mathnet.ru/links/c1e5e8abc17bcc69d1026a6285e9d13c/tmf6479.pdf . On pp.418–419 formula (16) and Figure 1, the same angular objective is investigated by further numerical configuration optimization, with 4/9 given as the limiting sphere asymptote. The only arbitrary-N analytic upper bound derived there is the elementary triangle bound (14) with 1/4 coefficient in F_N. The numerical plot is explicitly labeled numerical optimization, and it contains no arbitrary-configuration proof of the 4/9 average-angle limit, nor uniform-density rigidity. This provides direct independent historical interest and further prior work after Mouchet 2005/Hiriart-Urruty 2009.

Targeted search phrases "Mouchet angular energy asymptotic", "Mouchet 2/9 cosines sphere", "Rebane sum of cosines gravitating bosons angular bound", "spatial ranks trace 4/9 maximum covariance", "mean squared spatial rank upper bound dimension projection", and site-constrained Mouchet angular-energy queries for conjectures.io, palomar.ai, delphi, Hexagon, aiXiv, Papex, LTS/GitHub found no direct competing C∞ proof. This is provisional not exhaustive indexing; exact registry full-text accessibility is not guaranteed. Jinze Zhao C8 Oct2026 remains the only exact recent resolution located in this conjecture group, distinct from C∞.

## Additional related prior work (9 December 2026)

Rupert L. Frank and Ryan W. Matzke, [*Minimizers for an Aggregation Model with Attractive–Repulsive Interaction*](https://doi.org/10.1007/s00205-025-02084-1), Arch. Rational Mech. Anal. 249, 15 (2025), Theorem 1 (the case d=3, α=2, β=1), proves the uniform sphere is a minimizer of the pair interaction energy with potential r²/2−r. This earlier result also implies the leading angular-energy upper coefficient: writing V for the variance of a probability measure and D for its mean pair distance, the energy after scaling by t is t²V−tD; optimizing over t and comparing to the uniform sphere gives D²≤16V/9. Applying the distance-sum/gradient duality to finite empirical measures yields the corresponding asymptotic upper coefficient 2/9. Thus the leading coefficient should not be presented as wholly independent of this earlier aggregation-energy result. The present proof provides a direct exact finite angular-energy deficit identity and an explicit empirical near-optimizer rigidity argument in the original angular formulation. No priority assertion is made for implications already contained in earlier work.

The mean-distance inequality used in this implication in fact predates Mouchet's formulation: Andreas Buja, B. F. Logan, J. A. Reeds, and L. A. Shepp, [*Inequalities and Positive-Definite Functions Arising from a Problem in Multidimensional Scaling*](https://doi.org/10.1214/aos/1176325376), Ann. Statist. 22 (1994), 406–438 ([full text](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Positive-definite-functions.pdf)), establish the maximizer of mean Euclidean distance at fixed second moment; in dimension three it is the uniform sphere. Mattner (1993) is also credited for the fixed-moment result in Bernard–Müller's [2020 account, Theorem 10](https://arxiv.org/abs/2004.11770). These earlier results imply the leading coefficient by the same duality. The contribution here is the direct finite angular-deficit identity and the explicit normalized empirical angular-optimizer argument; the antecedent fixed-moment theorem is not claimed as new.

The earlier distance theorem's uniqueness also gives an alternative route to the limiting distribution of the normalized gradient cloud, though a transfer back to the original angular configuration is still required. In the notation of this proof, let G_i = Σ_{j≠i} (x_i−x_j)/|x_i−x_j| and W_i = 3G_i/(2N). Near angular optimality gives Σ_i |G_i|² ∼ 4N³/9, with bounded W_i and their second moments tending to one. Convex distance duality gives Σ_{i<j}|G_i−G_j| ≥ Σ_i|G_i|², while the classical fixed-second-moment distance theorem gives the upper bound (2/3)N^(3/2)(Σ_i|G_i|²)^(1/2). Thus the W-cloud's mean pair distance tends to 4/3. Compactness and uniqueness of the classical optimizer imply its empirical measures converge to uniform sphere measure. The vanishing duality gap controls the directional discrepancy of corresponding chords; after excluding chords of small W-length, the two-anchor argument in §5 transfers this to the original x-cloud. Consequently the angular rigidity can be obtained by combining the classical uniqueness theorem with this additional angular-to-distance and geometric transfer. The direct projection-rank defect proof above is an alternative exact derivation, including a finite-N deficit identity.
