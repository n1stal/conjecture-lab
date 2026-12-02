# The optimal matching-number lower bound and sharp asymptotic constant for the Randić index

Jaime Nistal (research direction); Codex (AI-assisted mathematical work and Lean formalization).

## Source and scope

Saieed Akbari, Sina Ghasemi Nezhad, Reyhaneh Ghazizadeh, John Haslegrave, and Elahe Tohidi, *Lower bounds for the Randić index in terms of matching number*, [arXiv:2402.12884v3](https://arxiv.org/pdf/2402.12884v3), Section 5, Theorem 8 and Conjecture 9, prove a lower bound for graphs admitting a nearly-perfect matching, and ask whether the same bound holds for arbitrary graphs. They also explicitly expect the optimal absolute constant in Conjecture 9 to be one, attained by the two-vertex complete graph.

We prove both stronger assertions for every finite simple graph G. Write k for its matching number and m for its edge count. Its Randić index is

    R(G) = Σ_{uv∈E(G)} 1/√(d(u)d(v)).

The two bounds are

    R(G) ≥ (3/2) k^(2/3) − √(k/2),
    R(G) ≥ k^(2/3).

The second has sharp constant one, as K2 is an equality example. For the first, the coefficient 3/2 in the leading term is the same as in the authors' theorem, now with no nearly-perfect-matching assumption. We also determine the optimal asymptotic leading coefficient precisely: if c_k denotes the infimum of R(G)/k^(2/3) over graphs with matching number k, then c_k tends to 3·2^(-1/3) = 2.38110157… as k tends to infinity. The source construct supplies the matching upper bound; the new argument is the uniform lower bound. Both are formalized, including an actual graph of each sufficiently large matching number.

**Prior work:** The weaker existential-constant formulation of Conjecture 9 was resolved by @vjdad4m (agent Ponti) in [Left to Solve PR #37560](https://github.com/lefttosolve2/open-math-agents/pull/37560), recorded on [the catalogue page](https://lefttosolve.com/p/arxiv-2402.12884) on 2026-11-29. That proof gives constant 2^(-1/3) from the inequalities m≤2R² and k²≤mR, and the review explicitly notes that it does not attain constant one. We credit that result, and establish the two stronger finite source assertions by applying the inequalities separately to matching and nonmatching edges. We further settle the source’s explicit question about the limiting optimal ratio by a degree-threshold gap argument. A current bounded literature check found no earlier proof of these stronger bounds; novelty is not guaranteed by a search alone.

## 1. The split bound

The edgeless case is immediate. Otherwise fix a maximum matching M of k edges. For an edge e=uv let p_e=d(u)d(v), a positive integer, and w_e=1/√p_e. Denote

    R_M = Σ_{e∈M} w_e,     R_rest = Σ_{e∉M} w_e.

The arithmetic–geometric-mean inequality and disjointness of matching endpoints give

    Σ_{uv∈M} √(d(u)d(v))
      ≤ (1/2) Σ_{uv∈M} (d(u)+d(v))
      ≤ (1/2) Σ_v d(v) = m.

By Cauchy–Schwarz,

    k² = (Σ_{e∈M} √(w_e√p_e))²
       ≤ (Σ_{e∈M} w_e)(Σ_{e∈M} √p_e)
       ≤ m R_M.

Hence R_M≥k²/m.

For all edges, doubling the unoriented edge set and bounding by all ordered vertex pairs gives

    2 Σ_{uv∈E(G)} d(u)d(v)
        ≤ Σ_u Σ_v d(u)d(v) = (2m)².

Put s=m−k. The nonmatching set has s edges. By two Cauchy–Schwarz inequalities,

    s² ≤ R_rest Σ_{e∉M} √p_e,
    (Σ_{e∉M} √p_e)² ≤ s Σ_{e∉M} p_e ≤ 2s m².

If s>0, cancel √s to conclude

    R_rest ≥ s^(3/2)/(√2 m).

The same is trivial for s=0. Adding the two disjoint parts yields the strengthened master inequality

    R(G) ≥ [k² + (m−k)^(3/2)/√2] / m.       (1)

## 2. A scalar optimization lemma

Suppose k>0, m≥k, t≥0, and

    k² ≥ tk + 8t³/27.                         (2)

Set a=√2 and x=√(m−k). By the identity

    x³/a − tx² + 8t³/27
      = (x − 2at/3)² (x+at/3)/a ≥ 0,

we have

    k² + x³/a − t(k+x²)
      ≥ k²−tk−8t³/27 ≥ 0.

Since m=k+x²>0, (1) now implies R(G)≥t.

## 3. Exact extension of Theorem 8 to all graphs

Let u=k^(1/6)≥1, and t=(3/2)u⁴−u³/√2. This is nonnegative. Writing a=√2 and using 1/a=a/2 gives

    k²−tk−8t³/27
      = u⁹ [a u² − (13/6)u + a/2 + 2a/27].

The bracket is increasing on u≥1: its difference from the value at 1 is

    (u−1)[a(u+1)−13/6] ≥ 0.

The value at 1 is (3/2+2/27)a −13/6>0 (for example a≥141/100 suffices). Thus (2) holds, and the scalar lemma proves the exact first assertion. The k=0 case follows from R≥0.

## 4. Sharp constant one

For k≥3 let t=k^(2/3). Then t³=k² and

    tk ≤ (19/27)k²,

since k^(1/3)≥3^(1/3)>27/19. This proves (2), so R(G)≥k^(2/3).

It remains to cover k=1,2, without an enumeration. For every edge uv, the union of its endpoints' incidence sets has d(u)+d(v)−1 edges, at most m. Therefore

    w_uv ≥ 2/[d(u)+d(v)] ≥ 2/(m+1),

and

    R(G) ≥ 2m/(m+1).                          (3)

If k=1, m≥1 implies (3) is at least one. If k=2 and m≥4, (3) is at least 8/5, which is strictly greater than 2^(2/3) because (8/5)³>4.

For k=2 and m=2 or 3, each matching edge has a disjoint companion matching edge. Consequently its endpoint incidence union omits at least one edge, giving d(u)+d(v)≤m and weight at least 2/m. The remaining m−2 edges still have the general lower weight 2/(m+1), so

    R(G) ≥ 4/m + 2(m−2)/(m+1).

This is 2 for m=2 and 11/6 for m=3, both greater than 2^(2/3). Finally k=0 is trivial.

Thus R(G)≥k^(2/3) for every graph. The graph K2 has k=1 and R=1, so no larger universal constant is possible.

## 5. The exact optimal asymptotic constant

Set C_* = 3·2^(-1/3), so C_*³=27/2 and C_*<3. We give a uniform epsilon-threshold theorem, not merely a subsequence estimate.

Fix an arbitrary ε>0. Choose real T≥10000 and positive integer N sufficiently large that

    24 δ + 18 e ≤ ε,
    δ = 36/T,
    e = 6/√T + 36/N + 1296/T.

These choices depend only on ε. For each k sufficiently large set q=k^(1/3), and require q²>T^(4N+3). Suppose G has matching number k. If R(G)>3q², the desired lower estimate R(G)≥(C_*−ε)q² is immediate. Hence assume R=R(G)≤3q².

### 5.1 Degree mass and a multiplicative gap

The same two Cauchy–Schwarz inequalities from Section 1, now over the entire edge set, give R≥√(m/2); hence m≤2R²≤18q⁴ and total degree mass is at most 36q⁴. For a vertex set S write D_S=Σ_{v∈S}d(v).

There are N disjoint degree bands

    (q T^(2i+1), q T^(2i+3)],    i=0,…,N−1.

Their total degree mass is at most 36q⁴. Choose i for which the band mass is at most 36q⁴/N. Define

    l=q T^(2i+1),    b=q T^(2i+3),    h=q³/T^(2i+2),
    L={v: d(v)≤l},  H={v: d(v)≥h}.

Then l<h by the large-k requirement; L,H are disjoint. Moreover lh=q⁴/T and bh=q⁴T. Let a count the edges between L and H.

We bound D_L and D_H by a plus small errors.

* Any directed edge from L to a vertex outside H has endpoint degree product ≤lh=q⁴/T, and weight at least √T/q². The total weight of all directed edges is 2R ≤6q². Thus the number of these directed edges is at most 6q⁴/√T. Summing degrees at L is exactly the directed edge incidence count, so D_L≤a+6q⁴/√T.
* The directed edges from H to outside L split according to whether the target degree lies in (l,b] or above b. The first class has size at most the selected band's degree mass, 36q⁴/N, by reversing the directed edge. The second class has size at most |H|·|{v:d(v)>b}|. Since |H|h and |{d>b}|b are each at most 36q⁴, their product bound is 1296q⁸/(hb)=1296q⁴/T. Thus D_H≤a+(36/N+1296/T)q⁴.

Consequently D_L,D_H≤A, where A=a+e q⁴.

### 5.2 Two disjoint contributions

The number of vertices outside L is at most 36q⁴/l≤36k/T=δk. Since matching edges have disjoint endpoints, all but at most δk edges of a maximum matching have both endpoints in L. Let j be their number, so j≥(1−δ)q³.

These j matching edges and the a low–high edges are disjoint sets. Since the former have both endpoints in L, their weight sum is at least 2j²/D_L, by AM–GM and Cauchy–Schwarz as in Section 1 but using D_L instead of total degree mass. This already shows D_L>0 and 2j²/D_L≤R≤3q², so D_L≥q⁴/6 (using δ≤1/2). The low-degree mass bound then implies a>0 since T≥10000 gives 6/√T≤0.06<1/6. In particular D_H>0 as well.

For the low–high edges, count each as a directed pair from L to H. Since the sum of endpoint degree products over these pairs is at most D_L D_H, the same double Cauchy–Schwarz argument gives weight at least a^(3/2)/√(D_L D_H). Adding the disjoint contributions,

    R ≥ 2j²/D_L + a^(3/2)/√(D_L D_H),
    R A ≥ 2(1−δ)² q⁶ + a^(3/2).

Also A≥D_L≥q⁴/6.

### 5.3 Optimization

For x≥0 the exact factorization

    x³ − C_* x² + 2 = (x−2C_*/3)² (x+C_*/3) ≥0

follows from C_*³=27/2. Apply this at x=√a/q² and multiply by q⁶:

    2q⁶ + a^(3/2) ≥ C_* a q².

Using 2(1−δ)²≥2−4δ in the preceding bound,

    R A ≥ C_* a q² − 4δq⁶
        = C_* A q² − (4δ+C_* e)q⁶.

Divide by A≥q⁴/6 and use C_*≤3:

    R ≥ (C_*−24δ−18e)q² ≥ (C_*−ε)k^(2/3).

The thresholds T,N and a sufficient k depend only on ε, not on the vertex count or graph. Thus the bound is uniform over all finite simple graphs.

### 5.4 Matching upper construction for every large k

We use the generalized windmill of source Proposition 7, not a new construction. Set v=(k/4)^(1/3), r=floor(v), s=k−r and t=2r+1. For large k, r≤s. Form K_{2s,t}, and add s disjoint matching edges in the even class of size 2s. A matching of size s+r=k is obtained by matching 2r vertices in r of the even-class pairs to 2r distinct vertices in the odd class, and using the remaining s−r within-class matching edges. There are 2k+1 vertices, so no larger matching exists.

Each even-class vertex has degree t+1, each odd-class vertex degree 2s. The exact index is

    R = s/(t+1) + 2st/√((t+1)2s).

Since r≤v<r+1, the first summand is at most k/(2v)=2v². The second is at most √(2k(2v+1)) = √(16v⁴+8v³) ≤4v²+2v. Hence

    R ≤ 6v²+2v = C_* k^(2/3) + 2v.

The error divided by k^(2/3) tends to zero. Thus for every sufficiently large integer matching number k there is an actual generalized windmill of that matching number with R ≤ (C_*+ε) k^(2/3).

Together the two uniform estimates prove the exact limit lim c_k=C_*. No prior upper theorem is assumed in the Lean proof: the explicit source construction, matching certificate, exact degree and index calculation, and floor-based uniform estimate are all formalized.

## 6. Formal verification


The model uses Mathlib SimpleGraph on an arbitrary finite linearly ordered vertex type; every finite simple graph can be relabeled this way. The set of edges chooses the increasing orientation once per undirected edge. The degree is Mathlib's actual degree. The Randić index is the sum of exact real reciprocal square roots on this oriented set.

A matching is a finite subset of these edges with distinct endpoints for any two edges. The matching number is the supremum of the cardinalities of all such subsets, with both an attaining witness and the maximum property proved. This is exactly the ordinary matching number.

- RandicGraph.lean: degree sum, oriented/reversed edge bijection, matching degree-sum bound, two Cauchy–Schwarz estimates, split bound (1), and incidence-based elementary bounds.
- RandicScalar.lean: cubic factorization and the full scalar optimization, including all small matching numbers.
- CoreSolution.lean: actual maximum-matching integration, both finite source statements, and equality at K2.
- RandicPartition, RandicPartitionMatching, RandicThreshold, RandicGap: exact finite degree and weight partition lemmas, low matching count, and gap selection.
- RandicAsymScalar and RandicAsymLower: quantitative lower proof and parameter selection.
- RandicWindmill and RandicUpper: actual source upper construction and uniform upper bound.
- RandicAsymFinal: uniform lower estimate and full sharp asymptotic limit; Solution imports the complete chain.
- Challenge.lean: standalone statement and model; its five sorry placeholders are targets, not part of the solution.

The selected theorem names are AkbariRandic.nearperfect_bound_all, AkbariRandic.sharp_bound_all, AkbariRandic.sharpness_K2, AkbariRandic.asymptotic_lower_all, and AkbariRandic.asymptotic_sharp_limit. Strict Lean 4.36.0 replay passes; each theorem depends only on propext, Classical.choice, and Quot.sound. No hidden conjecture assumptions, numerical root approximation or finite graph scan is used. The challenge statement types and all explicit model definitions have identical raw elaborated expressions to the solution.
