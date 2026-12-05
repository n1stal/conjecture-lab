# The sharp logarithmic correction scale for the cofactor-set problem
## Erdős problem 539 — mathematical research note, 4 December 2026

**Status:** a complete proposed mathematical proof of the matching logarithmic-scale estimate, derived independently below. It is not an estimate of the leading constant in the exponent and does not establish the exact multiplicative asymptotic of the unknown function. No new Lean verification has yet been undertaken.

For a nonempty finite set of positive integers A, write

    Q(A)={a/gcd(a,b): a,b∈A},   H(n)=min_{|A|=n}|Q(A)|.

The theorem proved below, combined with the published upper construction cited in §6, is

    H(n) = √n exp(Θ(√(ln n))).                                    (1)

Equivalently there are absolute positive c,C and n₀ such that

    √n exp(c√(ln n)) ≤ H(n) ≤ √n exp(C√(ln n))     (n≥n₀).

Thus ln(H(n)/√n)=Θ(√ln n). This closes the scale of the formerly unmatched subexponential correction, not the precise multiplicative Θ-order of H(n) itself, nor an asymptotic leading constant for ln(H(n)/√n).

The new lower argument is a finite-dimensional geometric theorem followed by the established weak integer polynomial Freiman–Ruzsa theorem. The geometry uses local positive and negative projections at a common pivot, rather than the entire difference set at each induction step.

## 1. Definitions and a one-sided local baseline

For finite nonempty F⊂ℝ^d, put z⁺=(max(z_i,0))_i and

    D(F)={(x−y)⁺:x,y∈F},
    a_F(x)=|{(x−y)⁺:y∈F}|,
    b_F(x)=|{(y−x)⁺:y∈F}|,
    g(F)=max_{x∈F} √(a_F(x)b_F(x)).

The map y↦((x−y)⁺,(y−x)⁺) is injective, since its difference recovers x−y. Consequently g(F)≥√|F| and g(F)≤|D(F)|. If F'⊂F, then local counts at points of F' can only decrease upon restriction. Coordinate projection cannot increase g: lift a given projected pivot to a point in F and observe that both projected local-label sets are exactly the coordinate projections of the original local-label sets.

For integers n≥1 define

    L(n)=1+⌊log₂ n⌋,   Z(n)=16L(n).

**Lemma 1 (prefix regularization and one-sided local baseline).** If |F|=n and d≥1, then

    max_x a_F(x) ≥ 2^(−3d/2) L(n)^(−d/2) √n,                      (2)

and the same bound holds for max_x b_F(x).

Proof. Fix any ordering of the d coordinates. View F as the leaves of its prefix trie: the occupied length-i prefixes are the depth-i nodes. Beginning at depth d−1 and going upward to the root, partition the currently occupied nodes of that depth according to the dyadic band [2^j,2^(j+1)) of their positive number of children. There are at most L(n) bands. Keep a band with maximum total number of descendant leaves and discard the nodes outside this band, with all their descendant leaves. This retains at least a 1/L(n) fraction each step; deleting an ancestor later never changes the branching count of a surviving node already processed.

The resulting nonempty set F' has m≥n L(n)^(−d) leaves, and for each i=1,…,d there is B_i≥1 such that every occupied depth-(i−1) node has between B_i and 2B_i children. Thus m≥∏_i B_i. For any set I of coordinates and any fixed values on I, the number of compatible leaves is at most ∏_{i∉I}(2B_i): traverse the trie, using at most one child when the coordinate is specified and at most 2B_i children otherwise.

Partition all m² ordered pairs (x,y)∈F'² by the comparison type I={i:x_i≥y_i}. Some I has at least m²/2^d pairs. There exists a first endpoint x with at least m/2^d second endpoints of this type. At this fixed pivot x, the positive label (x−y)⁺ determines y's projection on I, including equality coordinates. Hence, writing M₊=max_{x∈F'} a_{F'}(x),

    M₊ ≥ m / [2^d ∏_{i∉I}(2B_i)].

There also exists a second endpoint y with at least m/2^d first endpoints of the same type; at pivot y the reverse positive label (y−x)⁺ determines x's projection on the complementary coordinates. Thus

    M₊ ≥ m / [2^d ∏_{i∈I}(2B_i)].

Multiplying and using ∏ 2B_i≤2^d m gives M₊²≥2^(−3d)m. Monotonicity under restriction gives (2). Applying (2) to −F proves the b version. ∎

**Corollary 2 (one common pivot).** There exists x₀∈F such that both local counts are at least

    √n / B_d(n),   B_d(n):=2^(1+3d/2) L(n)^(d/2) ≤ Z(n)^d.      (3)

Indeed, if the subset of points where a_F(x)<√n/B_d had size at least n/4, apply (2) to that subset; its positive-local maximum would be ≥2^(−3d/2) L(n)^(−d/2)√(n/4), a contradiction. The same holds for b, and the union of the two bad subsets has size less than n/2. The displayed inequality for B_d follows directly since Z=16L and d≥1. This uses cardinal comparisons over real n/4, so no rounding exceptions for small n.

## 2. A product estimate for the local geometric mean

This is the combinatorial multiplication step. Suppose dimensions p,q are positive, and suppose for all finite nonempty S⊂ℝ^p (respectively ℝ^q) of size at most N we have

    g(S) ≥ c_p |S|^A     (respectively g(S) ≥ c_q |S|^B),

where A,B>0 and c_p,c_q>0 may be fixed lower constants for those sizes. If E⊂ℝ^p×ℝ^q is finite nonempty, |E|=m≤N, X=π₁(E), Y=π₂(E), x=|X|, y=|Y|, then

    g(E) ≥ 2^(−1/4) c_p c_q m^(A+B)
                       / [(12L(N)y)^A (4x)^B].                (4)

Proof. For u∈X denote the row Y_u={v:(u,v)∈E}, of size r_u. Discard rows of size less than m/(2x), removing fewer than m/2 points. In every retained row, at least half its points v obey

    √(a_{Y_u}(v)b_{Y_u}(v)) ≥ c_q (r_u/2)^B ≥ G,
    G:=c_q (m/(4x))^B.

For if the subset of row points violating the first inequality had size at least r_u/2, its own hereditary g bound would contradict the strict violation at every one of its points. Altogether at least m/4 points are good.

At each good point the ratio a_{Y_u}(v)/b_{Y_u}(v) lies in [1/m,m]. Partition the good points into dyadic ratio bands [2^j,2^(j+1)). At most 2L(N)+1≤3L(N) bands suffice, so some band [r,2r) contains at least m/(12L(N)) good points. For every such point we have

    a_{Y_u}(v) ≥ G√r,        b_{Y_u}(v) ≥ G/√(2r).              (5)

There is a column v₀ containing at least m/(12L(N)y) marked points of this band. Let U⊂X be the set of their row indices. By the p-dimensional bound, some u₀∈U satisfies

    √(a_U(u₀)b_U(u₀)) ≥ c_p |U|^A.

For each distinct positive label (u₀−u)⁺ with u∈U select one witnessing row u. Since (u,v₀) is marked, varying v∈Y_u gives at least a_{Y_u}(v₀)≥G√r distinct labels in the second block, keeping the first label fixed. The concatenated labels are actual elements ( (u₀,v₀)−(u,v) )⁺ of the local positive-label set of E. Distinct first labels give disjoint sets. Similarly use each distinct reverse label (u−u₀)⁺ and vary v∈Y_u to get at least b_{Y_u}(v₀)≥G/√(2r) reverse local labels. Thus

    a_E(u₀,v₀) ≥ a_U(u₀) G√r,
    b_E(u₀,v₀) ≥ b_U(u₀) G/√(2r).

Taking their product square root, and substituting G and |U|≥m/(12L(N)y), yields (4). No product-structure assumption on E is made. ∎

## 3. Fixed-dimensional theorem, with the constants needed for growing dimension

**Theorem 3.** Every finite nonempty F⊂ℝ^d (d≥1), |F|=n, satisfies

    g(F) ≥ 2^(−32d) Z(n)^(−32 log₂(2d)) n^(α_d),
    α_d := 1/2 + 1/(6d−4).                                    (6)

In particular the same lower holds for |D(F)|. All logarithms in exponents involving n below are natural unless explicitly base 2.

Proof by strong induction on d. For d=1 choose a median point of the finite ordered set. Both local-label counts are at least n/2, so g(F)≥n/2; α₁=1 and (6) follows.

Suppose d≥2 and all smaller positive dimensions have been proved for every size. Set M=g(F), Z=Z(n), R=ln Z, T=ln n, δ_j=1/(6j−4), so α_j=1/2+δ_j. First, if

    T ≤ 48 d R,

then δ_d T≤24R because 6d−4≥2d. The elementary M≥√n already implies (6). So assume in the rest of the induction that

    T > 48 d R.                                                (7)

Choose the pivot x₀ from Corollary 2. Both positive and negative local counts at x₀ are ≥√n/B_d and their product ≤M². Hence each is at most B_d M²/√n.

Partition F into its 2^d sign types relative to x₀, with equal coordinates consistently assigned to one of the two sides. Retain a largest class E of size m≥n/2^d. If all coordinates of this class have the same weak sign, its corresponding one-sided local count at x₀ is ≥m (the label determines the whole point). The opposite local count is ≥√n/B_d. Therefore

    M ≥ n^(3/4) 2^(−d/2) B_d^(−1/2).

Since α_d≤5/8 for d≥2, the exponent surplus over α_d is at least 1/8. By (7), T/8>6dR, whereas (d/2)ln2+(1/2)ln B_d≤dR. This gives (6) in that case.

Otherwise split the two sign groups into positive dimensions p,q, with d=p+q. Relabel the groups if necessary so that p≤q; this only permutes coordinates, not signs. Let X,Y be the projections of E onto these groups, x=|X|, y=|Y|. Projection onto each sign group at this fixed pivot is injectively encoded in the corresponding one-sided label, so

    xy ≤ M²,      x,y ≤ B_d M²/√n.                               (8)

Set A=α_p, B=α_q, so 1/2≤B≤A≤1. The hereditary induction bounds for sizes ≤n in dimensions p,q permit fixed constants

    c_j=2^(−32j) Z^(−32 log₂(2j))  (j=p,q),

because Z is nondecreasing in the size. Apply (4) to E with N=n. Since g(E)≤M, and by (8),

    x^B y^A=(xy)^B y^(A−B)
          ≤ B_d^(A−B) M^(2A) n^(−(A−B)/2).

Combining with m≥n/2^d gives

    M^(1+2A) ≥ 2^(−d(A+B)−1/4) c_p c_q
                (12L(n))^(−A) 4^(−B) B_d^(−(A−B))
                n^((3A+B)/2).                                (9)

The resulting power exponent is

    e := (3A+B)/(2(1+2A))
       = 1/2 + (δ_p+δ_q)/(4+4δ_p).

Let a=6p−4, b=6q−4, c=6d−4=a+b+4. (These temporary lower-case letters are scalar denominators, not local-label counts.) Exact algebra yields

    e−α_d = [(a−b)²+4a] / [4b(a+1)c] ≥ 0.                     (10)

The crucial point is that the severe branching-regularization cost only appears in (9) multiplied by the asymmetry A−B. It can be absorbed without paying a factor of ln ln n in the dimensional error.

If q≤2p, then d(A−B)≤d δ_p≤3p/(6p−4)≤3/2. Hence

    (A−B) ln B_d/(1+2A) ≤ (3/4)R,                             (11)

because ln B_d≤dR and 1+2A≥2.

If q>2p, then b≥2a and c≤2b (indeed q≥2p+1 and b≥14). Formula (10) gives

    e−α_d ≥ (b²/4)/[8b²(a+1)]
          = 1/[32(a+1)] ≥ 1/(192p).

On the other hand δ_p≤1/(2p), so

    (A−B) ln B_d/(1+2A) ≤ dR/(4p).

By (7), the last quantity is at most (e−α_d)T. Thus in this case the exponent surplus absorbs the entire B_d penalty in (9).

It remains to check all other logarithmic losses in the induction, in either case. Dividing the logarithm of (9) by 1+2A≥2, the dimension part of the induction constants contributes at most 16d ln2. The other constant factors 2^(−d(A+B)−1/4) and 4^(−B) contribute at most d ln2+(9/8)ln2. Since d≥2 this total is at most 32d ln2. Moreover

    [log₂(2p)+log₂(2q)]/2 ≤ log₂ d

by 4pq≤d². So the logarithmic part of the induction constants contributes at most 32 log₂ d · R. The factor (12L(n))^(−A) contributes at most R/2 because 12L≤Z and A≤1. If q≤2p there is additionally the loss at most (3/4)R in (11); if q>2p it has already been absorbed by the exponent surplus. These extra logarithmic losses are at most (5/4)R≤32R. Thus the full loss is at most

    32 d ln2 + 32 log₂(2d) R,

as required by (6). This proves the induction. ∎

The exact dependence in (6) is what allows d to grow proportionally to ln K below: the term 32 log₂(2d) ln Z, rather than a crude O(d ln Z), is lower order at the relevant scale.

## 4. Weak integer polynomial Freiman–Ruzsa input and passage to arbitrary dimension

We use the established weak integer PFR theorem in the following explicit form: for a finite nonempty set F⊂ℤ^D with |F−F|≤K|F|, K≥1, there exists F₀⊂F such that

    |F₀| ≥ |F| K^(−17),         affrank_ℝ(F₀) ≤ 40 log₂ K.     (12)

The source is the weak integer PFR result following the resolution of the polynomial Freiman–Ruzsa conjecture in bounded-torsion groups; the explicit constants above are in the existing public formalization `weak_PFR_int` in Kenta Kitamura's repository for the earlier Erdős 539 lower result. See the references and exact source note below. This is an external established input, not reproved here.

For arbitrary finite nonempty F⊂ℤ^D, |F|=n≥2, write Q=|D(F)| and K=Q²/n. The ordinary difference map z↦(z⁺,(−z)⁺) is injective on F−F, so |F−F|≤Q²=Kn, and K≥1. By (12) take a subset F₀, n₀=|F₀|≥n/K^17, affine rank d≤40 log₂ K.

If d=0 then n₀=1, hence K≥n^(1/17), stronger than the desired subexponential lower for large n. Otherwise d≥1. There are d original coordinate indices such that their projection π is injective on the affine span of F₀: choose d independent rows of a matrix whose columns form a basis for the direction space of that affine span. Coordinate projection commutes exactly with the positive-part map. Thus π(F₀) has n₀ points in ℤ^d and |D(π(F₀))|≤Q. Applying (6) and using Z(n₀)≤Z(n),

    ln Q ≥ α_d(ln n−17 ln K)
               −32 d ln2 −32 log₂(2d) ln Z(n).

Since ln Q=(ln n+ln K)/2, this implies

    δ_d ln n ≤ (17α_d+1/2)ln K
                   +32 d ln2 +32 log₂(2d) ln Z(n).             (13)

We have α_d≤1, δ_d≥1/(6d), and d≤40 ln K/ln2. In particular t:=ln K>0. Multiplying (13) by 6d therefore gives, for absolute constants C₁,C₂>0,

    ln n ≤ C₁ t² + C₂ t log₂(2d) ln Z(n).                       (14)

For completeness, the first two terms in the right side are bounded using 6d·(35/2)t≤(4200/ln2)t² and 192d² ln2≤(307200/ln2)t²; the third term is ≤(7680/ln2)t log₂(2d) ln Z(n). These provide explicit choices of C₁,C₂.

Put s=ln n. If t≥√s, the required lower already holds. Otherwise d≤(40/ln2)√s and log₂(2d) ln Z(n)=O((ln s)²) as s→∞. Thus (14) implies

    s ≤ C₁ t² + O(√s (ln s)²).

The second term is o(s), uniformly under t<√s. For all sufficiently large s, it is ≤s/2. Therefore t≥√(s/(2C₁)) in this case. Including d=0, we have an absolute c'>0 with

    ln K ≥ c' √(ln n)

for every sufficiently large n and every ambient dimension. Recalling Q²=Kn yields

    |D(F)| ≥ √n exp((c'/2)√(ln n)).                              (15)

## 5. Literal number-theoretic formulation

Take the finite set of all primes dividing at least one member of A, and map a to its vector of prime valuations. The map is injective, and unique factorization gives the exact identity between the prime-exponent vectors of a/gcd(a,b) and the componentwise positive parts of the differences of the corresponding valuation vectors. Consequently (15) proves the lower half of (1) for the actual positive-integer cofactor set. Conversely every finite integer vector set can, after a coordinatewise translation, be encoded by distinct fixed primes, so the formulations are equivalent. If A consists only of 1 the n=1 case is irrelevant to the asymptotic result; no zero-integer convention is needed.

## 6. Upper bound, prior work and exact scope

The upper bound in (1) is not new. Schmitt, Gehrunger, Dekoninck, Bérczi, Kreitner, Price and Holmes, *ProofCouncil: An LLM Agent for Solving Open Mathematical Problems*, arXiv:2607.09474v1 (10 July 2026), Appendix A, Theorem A.1, gives

    H(n) ≤ √n exp(C √ln n)

by iterating the separated suspension construction from the classical two-dimensional antidiagonal strip. Their proof explicitly distinguishes the full subexponential upper from the weaker formalized power-exponent conclusion. Citation: https://arxiv.org/html/2607.09474v1#A1 . That manuscript also documents an earlier unpublished Bollobás–Leader announcement about the n^(2/3) question, without specifying an exact estimate.

Erdős asks for the behavior of the minimum |Q(A)| in *Problems and results on combinatorial number theory* (1973), p.125, https://www.renyi.hu/~p_erdos/1973-21.pdf . The current problem ledger is https://erdosproblems.com/539 and https://erdosproblems.ai/wiki/problems/integer_sequences/E0539 . The earlier exponent question ln H(n)/ln n=1/2 was already settled by the ProofCouncil construction and elementary square-root lower; we do not claim that part.

Granville–Roesler, *The set of differences of a given set*, American Math Monthly 106 (1999), 338–344, DOI 10.1080/00029890.1999.12005050, give the positive-projection formulation and the two-dimensional lower exponent 2/3, matching the classical Freiman–Lev construction. Holzman–Lev–Pinchasi, *Projecting difference sets on the positive orthant*, CPC 17 (2008), 681–688, DOI 10.1017/S0963548308009139, https://holzman.net.technion.ac.il/files/2012/09/project.pdf , prove fixed-dimensional exponents 3/5 (d=3) and 6/11 (d=4, with a logarithmic factor). Their projection/fiber techniques are relevant antecedents. Our fixed-dimensional exponents need not improve those for small d; the growing-dimensional control with δ_d~1/d is the point.

Kenta Kitamura's September 2026 repository, https://github.com/KitaKen1/erdos-539-sqrt-disproof , already proves H(n)/√n→∞ using weak integer PFR and fixed-dimensional estimates. Its README expressly retracts earlier provisional specific logarithmic-rate estimates. The exact weak-PFR input here is its public `weak_PFR_int` theorem (in the upstream source, lines 13946–13954 when checked), with symmetric constants 17 and 40 for equal input sets. The general weak integer PFR background is Gowers–Green–Manners–Tao, arXiv:2311.05762, and Green–Manners–Tao, arXiv:2306.13403. The use of a low-dimensional coordinate-injective subset follows the prior Kitamura reduction; the genuinely additional ingredient here is Theorem 3, which closes the growth-scale gap after that reduction.

The previous private cube-root-log and square-root-(log/loglog) estimates in this research program are superseded by (1). They are not separate results for filing. Our bounded literature searches have not located a preceding theorem matching the full lower scale of (15); this is not an exhaustive priority certificate. The exact function H(n) up to multiplicative constants and the optimal coefficient of √ln n in ln(H(n)/√n) remain open. There is no assertion that the original broad question has been fully resolved in those stronger senses.

No Lean proof of Theorem 3 or (15) has been completed in this note. The mathematics and the prior theorem statement need independent review before any external claim.
