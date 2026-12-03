# Trace-entropy constraint at a sharp universal threshold (03 Dec, 02:59 UTC)

A stronger consequence of the geometric selector method, requiring no high-role swaps.

Let c∈(0,1/2] be any valid universal Frankl abundance constant and 0≤p<c. Let W_1,...,W_b be nonempty finite union-closed families on a common finite private ground V, and suppose every nonempty multiway join of these families has at most M distinct records. If their equally weighted average coordinate frequencies are at most p, then

    (1/b) Σ_i log |W_i| ≤ [(1−c)/(1−p)] log M.

The same holds for every weighting by nonnegative real numbers totaling one, by arbitrarily close rational approximation (zero-weight families can be omitted).

Proof: if the inequality fails, let L be the left-hand side, choose rational q strictly between (1−c)/(1−p) and L/log M, and replicate each nonmarker label sufficiently often so the nonmarker fraction q is exact. The other labels are markers with singleton full private ground. Replicate labels and use independent private slots indexed by all permutations. For each nonempty selector subset S, assign each private slot its complete multiway join of the permuted label families. This is union-closed, because repeating a labelled family can be absorbed using its own union closure, and union of rows with selectors S and T lands in branch S∪T. Singleton log product ranks all equal |Sym| q L. For ℓ≥2, a uniform permutation hits only nonmarker labels with probability at most q^ℓ. A marker-containing join has rank1, while every marker-free join has rank≤M, by hypothesis and UC closure of repeated labels. Hence its mean log rank ≤ q^ℓ log M≤q² log M<q L. Power the private slots, so actual rows concentrate equally on singleton selectors. All private frequencies tend to mixtures whose upper bound is q p+1−q<c; each selector tends to 1/#labels<c. This is a finite UC counterexample with no empty row for sufficiently large power. Contradiction. The trivial M=1 case is equality.

For actual UC F, high mask H⊆U, trace T=A∩H of uniform row A, let W_t={A\\H:A∈F, A∩H=t}, n_t=|W_t|, M=max_t n_t. Every multiway fibre join lies in the fibre of the union of its traces by UC closure, hence rank≤M. Take mixture weight n_t/N (exactly rational). If all roles outside H have frequency≤p, their mixture private profile is precisely the original marginal (roles of H have zero private frequency). Thus

    E log n_T ≤ [(1−c)/(1−p)] log M
    H_entropy(T)=log N − E log n_T
       ≥ log N − [(1−c)/(1−p)] log M
       ≥ [(c−p)/(1−p)] log N.

In particular the high-coordinate joint trace necessarily carries a positive fraction of total row entropy, stronger than mere high-role count. For h=|H|, H_entropy(T)≤h log2, so h≥[(c−p)/(1−p)] log_2 N. This improves the previous log3 marker-swap constant, throughout c≤1/2, 0≤p<c. Taking row labels gives the rational weighting automatically.

Additional actual-fibre consequence: dividing by log M>0, write r_t=log n_t/log M. For any mixture µ, let r=Eµ r_t and p=max private marginal. The theorem (trivial if p≥c) gives r(1−p)≤1−c, hence p≥r−(1−c), since r≤1. Finite minimax implies a common coordinate weighting λ with E_{W_t} weighted incidence≥r_t−(1−c) for every trace t. This constrains high-rank fibres simultaneously.

For context, see Das and Wu, [arXiv:2412.03862v3](https://arxiv.org/html/2412.03862v3), Theorem 1.5 and §4.2; the qualitative propagation at any universal threshold was established in the previous notebook. This is not a full half-bound. At a hypothetical extremum where all frequencies approach c, choosing all high roles leaves no private entropy. Need force effective low-role entropy while preserving near-optimality, or derive contradiction from rank heterogeneity itself. A tempting augmentation attaches private optional cubes at each nonempty trace t, saturated above t, absent elsewhere; this fails UC when t⊂A∨B but t⊄A,B, since union lacks the required saturated block. Using saturation whenever A is not contained in a fixed upper mask does preserve joins, but for typical small traces that saturation event is too frequent. No claimed priority; formalization completed as described below.

## Strict completion and direct near-extremal consequence (03 Dec, 03:08 UTC)

The whole finite rank theorem, actual trace bridge, conditional log lower bound, improved frequency count and real convex mixture certificate now pass Lean 4.36.0 with only propext, Classical.choice, Quot.sound:
- FranklGeo.variable_marker_counterexample (VariableGeoMarkerWF.lean)
- FranklGeo.rank_profile_transfer (GeoRankProfileWF.lean)
- FranklGeo.trace_rank_constraint (GeoTraceWF.lean)
- FranklGeo.conditional_log_lower and FranklGeo.frequency_count_stronger (GeoTraceEntropyWF.lean)
- FranklGeo.rank_profile_certificate and FranklGeo.subfamily_rank_certificate (GeoRankCertificateWF.lean)

The last theorem takes every nonempty actual UC subfamily W⊆F as a test family, collectively of multiway rank cap N=|F|. One fixed probability weighting λ on original coordinates satisfies

    E_W gλ ≥ c + log(|W|/N)/log N

for EVERY such W, where gλ(A)=Σ_{x∈A} λ_x. Derivation of real common certificate: let r_i=log |W_i|/log M, and r=Eµ r_i, p=max coordinate mixture frequency. Transfer gives r≤(1−c)/(1−p) when p<c, and r≤1 always. For p≤c, (1−c)/(1−p)≤1−c+p by the identity (1−c+p)(1−p)−(1−c)=p(c−p). Thus max coordinate of mixed (freq−r_i) ≥ c−1 for every finite empirical mixture, and real mixtures by simultaneous finite approximation. Apply finite minimax (all actual finite sets, no weighted closure assumptions). The source proves this for arbitrary real c in (0,1) satisfying universal abundance, not only half.

**Concentration consequence (mathematical derivation from strict certificate):** assume every frequency p_x≤c+ε<1, where c is sharp (or any valid c). Let pbar=E_F gλ∈[c,c+ε]. Each avoidance subfamily F_x^0={A:x∉A} is nonempty and UC, so E[gλ|x=0]≥c+log(1−p_x)/log N. Then exact covariance identity

    Cov(gλ,1_x)=(1-p_x)(pbar−E[gλ|x=0])
    Var(gλ)=Σ_x λ_x Cov(gλ,1_x)
       ≤ ε + 1/(e log N),

using 0≤q log(1/q)≤1/e for q∈(0,1]. On the other hand, for independent uniform A,B∈F, E[gλ(A∨B)]=Σλ_x(2p_x−p_x²)≥(2−c−ε)c. In a near-extremizer, the weighted score of most uniform rows is narrowly concentrated around c, while a union of two independent rows has expected score larger by a constant ≈c(1-c). This is an actual closure tension, but not a contradiction without bounding the entropy loss of the union distribution. No half claim.

A separate elementary support entropy obstruction: if all p_i∈[1−1/√2,1/2), choose positively correlated independent-across-coordinate Bernoulli pairs (X,Y) with the prescribed p_i and OR marginal 1/2. The coordinate noise kernels are positive semidefinite, hence P(X,Y∈F)≥P(X∈F)^2. UC gives N/2^n≥μ_p(F)^2≥N² exp(−2Σ H(p_i)) by Jensen. Thus log N≤2Σ H(p_i)−n log2, a strictly stronger necessary support entropy deficit than the ordinary bound. Combining it with score concentration is unresolved: score concentration alone does not rule out collective long-range constraints or extremely sparse support. No claim of novelty for this familiar noise-stability argument.

Direct attempt via quotient of upper lattice ideal: collapsing a nontrivial upper ideal creates a smaller join semilattice; old meet-irreducible roles outside the collapsed ideal become less frequent by top-count removal. But previously meet-reducible elements can acquire only one cover in the retained downset, becoming new abundant roles. A contradiction would require controlling these newly created meet-irreducibles; the role-frequency propagation only guarantees they are numerous, not that they are absent. No descent proof.
