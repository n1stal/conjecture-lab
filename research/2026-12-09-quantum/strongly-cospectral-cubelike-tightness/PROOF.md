# Non-tightness and an improved bound for strongly cospectral sets in cubelike graphs

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Original target and priority

Arnbjörg Soffía Árnadóttir and Chris Godsil, *Strongly cospectral vertices in normal Cayley graphs*, arXiv:2109.07568v1 (Sep 2021), v2 Jan 2023, Discrete Mathematics 346(5) (2023), 113341, DOI 10.1016/j.disc.2023.113341. Exact primary statement §11, first open question, page 20 (PDF p19): whether the cubelike upper bound of Corollary 8.3 is tight in every dimension. The actual displayed bound is 2^{ceil(d/2)−1} for d≥3 (PDF p12 screenshot confirms ceiling; web text versions sometimes misrender). It gives two for d=3,4, four for d=5,6, and eight for d=7,8. Authors expressly state they tried unsuccessfully to find eight. The 2022 doctoral thesis *State Transfer & Strong Cospectrality in Cayley Graphs*, §5.6 and §7.2, Table 5.1 p65, reports unknown d=7,8 and unsuccessful computational/construction attempts; https://www.uwspace.uwaterloo.ca/items/31387044-fbf0-4a85-9659-44622677fb6a.

**Answer: NO.** At d=7, no cubelike graph has eight pairwise strongly cospectral vertices; in fact maximum equals four, from the existing Árnadóttir–Godsil Theorems 10.2/10.3 existence of four in every d≥5 plus subgroup structure below. Since the original question is universal over dimensions, one rigorously excluded dimension fully answers it, not a special-case claim. This does not assert the exact new optimal bound for all d.

Peter Sin, *Large sets of strongly cospectral vertices in Cayley graphs*, arXiv:2207.05211, Theorem 4.4, constructs arbitrarily large such subgroups in cubelike graphs via extremely rapidly growing factor dimensions. This answers a distinct unboundedness question, explicitly noted in the 2023 final §11 as far from their upper bound. It does not resolve d=7 tightness or universal tightness.

Priority screen 12:28 UTC Dec9: primary-title exact and author/dimension-seven/eight-size/128-vertex searches find only the original unknown status, thesis, Sin construction, and unrelated strongest-cospectrality work. Search domains Conjectures.io, Delphi/Palomar, LTS, TrureTuring yielded no direct target solution (TrureTuring's Monterde 2022 multiplicity counterexample concerns non-Cayley K_{2,3}, distinct question); LTS results index only unrelated cospectrality/dimension question. Full LAIF 194-page PDF arXiv:2612.01141 text finds neither “cospectral” nor “cubelike”. Registry-wide APIs inaccessible; priority remains provisional, not an exhaustive assertion. Primary links:
- https://arxiv.org/pdf/2109.07568
- https://doi.org/10.1016/j.disc.2023.113341
- https://arxiv.org/pdf/2207.05211
- https://arxiv.org/pdf/2612.01141

## 1. Fourier characterization

Let V=F₂^7, C⊆V\{0}, n=|C|. Cubelike Cayley graph adjacency acts by (A f)(x)=Σ_{c∈C} f(x+c). The orthonormal characters φ_w(x)=128^{-1/2}(-1)^{w·x} for w∈V are adjacency eigenvectors with real integer eigenvalues λ_w=Σ_{c∈C}(-1)^{w·c}=n−2w_C(w), where w_C(w)=#{c∈C:w·c=1}. Character orthogonality is elementary by cancellation along any coordinate on which w differs.

The spectral projection onto each λ groups precisely those characters with λ_w=λ. For vertex 0 vs h, all character coordinates of e_0 are positive constant 128^{-1/2}, and those of e_h are (-1)^{w·h} times this. Hence strong cospectrality holds exactly when any two characters with λ_u=λ_v satisfy u·h=v·h. This is the genuine spectral definition, not a surrogate. Thus the set
K_C={h∈V : (u+v)·h=0 whenever λ_u=λ_v}
is a vector subspace; all equivalence classes are its translates by graph translations. If any eight pairwise strongly cospectral vertices exist, |K_C|≥8. Let σ=Σ_{c∈C}c in F₂. Since w_C(w) mod2 =w·σ and equal eigenvalues imply equal w_C, one has σ∈K_C. Choose a three-dimensional subspace H≤K_C containing σ (possible if |K_C|≥8; if σ=0 choose any). This proof doesn't assume H maximal.

## 2. Complement reduction, including disconnected/Perron collisions

If C'=V\({0}∪C), denote complement eigenvalues λ'_w. For every w≠0, λ'_w=−1−λ_w; for w=0, λ'_0=127−n. In particular, a collision of two nonzero characters in the complement preserves their restrictions to K_C. It remains to prove collisions with the zero character do not lose K_C.

If C'=∅, original is complete graph, all nonzero characters share λ=−1. For every w≠0 choose a∉{0,w}; then a,a+w are nonzero and collide, so w·h=0 for every h∈K_C. Thus K_C={0}, already excluded. Also C=∅ gives no nontrivial strong cospectrality by every character colliding.

Suppose C'≠∅, and let W=span(C'), a nonzero subspace. If w∈W^⊥, choose a∉W^⊥ (exists as W≠0). Then a and a+w are both nonzero and have same complement eigenvalue because every c'∈C' is orthogonal to w. They therefore also have same original eigenvalue, yielding w·h=0 for h∈K_C. This proves W^⊥⊆K_C^⊥, or K_C⊆W. Now λ'_w=λ'_0=|C'| if and only if w∈W^⊥ (sum of |C'| signs equals |C'| iff all are +1); every such w restricts to zero on K_C. Thus any complement collision, including Perron eigenvalue when complement disconnected, preserves K_C. We conclude K_C⊆K_{C'} for nonempty complement. In particular, replace C by its complement if n≥64, preserving existence of ≥8 pairwise strongly cospectral vertices; now 1≤n≤63. The argument does not require either graph connected, and no external bound in lower dimensions is needed.

After replacement select new H≤K_C of dimension three containing the new σ. This matters because complement σ might change; independently σ∈K_C for every C.

## 3. Eight disjoint Fourier fibers and their means

Choose V=H⊕Y with dim Y=4, dual labels (a,b)∈F₂^3×F₂^4. Here dot refers to the evaluation pairing on dual basis, not requiring the chosen primal basis orthonormal. Restriction of character to H is a. For every distinct a,a', eigenvalue supports of the two fibers must be disjoint by definition H≤K_C. Each fiber has 16 eigenvalues counted with repetition; hence every global eigenvalue has multiplicity ≤16.

Parseval for the Boolean function 1_C (or trace A²) gives
Σ_{a,b} λ_{a,b}²=128n.
The character w=0=(0,0) has λ=n. Remove this one entry, leaving nonnegative total square budget B(n)=128n−n²≤4096, with 15 eigenvalues in a=0 and 16 in every other fiber. This does not require n simple; other copies may remain.

Summing within a fiber and using orthogonality on Y,
Σ_{b∈F₂^4} λ_{a,b}
 =16 Σ_{x∈C∩H} (-1)^{a·x}=16 μ_a.
Only C∩H (subset of the seven nonzero H elements) determines the eight means μ_a. In residual fiber a=0 the sum is 16μ₀−n, and in every other it is 16μ_a. Further all eigenvalues satisfy |λ|≤n≤63, and λ_{a,b}≡ n−2 (a·σ) mod4 because w_C mod2 equals (a,b)·σ and σ∈H.

### σ=0 is impossible

All 127 remaining entries lie in one residue class modulo four, with multiplicity ≤16 per integer. Their sum of squares is at least the cost of greedily filling the seven nearest lattice values with 16 copies and the eighth with 15 copies. Extending lattice to [-63,63] weakens the constraint and gives the exact four possible lower costs (for residues 0,1,2,3):
    11008, 10655, 10556, 10655.
All exceed 4096. This arithmetic can be checked from eight smallest squared magnitudes: residue 0 gives 0,16,16,64,64,144,144,256; residue 1 or3 gives 1,9,25,49,81,121,169,225; residue 2 gives 4,4,36,36,100,100,196,196. Contradiction.

### σ≠0: two groups of four fibers

Choose basis for H with first basis vector σ, and represent a and x by 3-bit masks; then a·σ=a&1. There are four fibers of residue n mod4 (a=0,2,4,6), one of size15 and three of size16, and four fibers of residue n−2 mod4 (a=1,3,5,7) all size16. The two residues are disjoint, so endpoints across groups can be allocated independently.

## 4. Exact integer lower bounds through chord endpoints

For any finite list of N real numbers v_i in a lattice with sum S, choose l as greatest support value ≤S/N and u as least support value ≥S/N. If S/N is itself supported, choose l=u=S/N; otherwise l<u and the list has no support strictly between these endpoints. For every list entry v_i, (v_i−l)(v_i−u)≥0, so
    Σ_i v_i² ≥ S(l+u)−N l u.
No assumption of only two values actually occurring is made. Across different Fourier fibers these endpoint sets are disjoint because spectra disjoint.

Therefore existence of actual C implies feasibility of the following entirely discrete necessary model:
- n∈{1,...,63}; take C₀⊆F₂³\{0} (128 masks). Compute μ_a by finite exact signs.
- In each of two residue groups, assign one pair of integer endpoints l≤u, both in [-63,63] and correct residue, to each of its four fibers, with Nl≤S≤Nu; allow equality. These pairs viewed as sets must be disjoint within group.
- Total chord lower-bound cost over eight fibers is at most B(n). All costs nonnegative since μ∈[l,u]; minimum is computable with exact integer additions/multiplications only.

The accompanying 157-line Python standard library certificate [certificate.py](certificate.py) exhausts this relaxed model, not exponential graph enumeration. It relaxes individual |λ|≤n to [-63,63] and does not prohibit remaining n despite degree entry removed, so no hidden connectivity requirement.

Algorithm:
1. Enumerate all 128 masks C₀ and sort μ values inside each residue group, preserving μ₀ in distinguished position. This gives 22 distinct patterns. Sorting is valid since constraints within group depend only on (N,S), with all N=16 except a=0.
2. The residue-0 group has 63 entries, residue-1 group 64. Multiplicity≤16 gives independent crude minimum from 4 nearest squared magnitudes. If their sum exceeds B(n) (or μ₀>n), reject immediately.
3. For each group, build the list of all pairs l≤u from the corresponding lattice with Nl≤S≤Nu and nonnegative chord cost ≤current budget. For each fiber this is at most 32·33/2=528 pairs. Encode pair endpoint sets by integer bits indexed by allowed lattice values.
4. Exact depth-four minimization: order fibers by number of options (only acceleration). For each fiber options sorted by cost. Enumerate all pairwise disjoint choices, pruning when current cost plus sum of remaining individual minima ≥ current best. Because each cost nonnegative and remaining individual minima lower-bound every allowed completion (ignoring endpoint overlap), and options are sorted, all pruning is rigorous. Return minimum if ≤ supplied limit, otherwise None.
5. Compute residue-0 minimum up to B(n)−crude_floor(group1), excluding group if none. Compute residue-1 minimum up to B(n)−computed_min0. If none, impossible. Because groups' lattices disjoint, exact minima combine independently; if actual feasible model existed, both searches would return minima within budget. Each of 1386 (63×22) cases is excluded.

**Independent V8 JS implementation of these exact loops** (BigInt endpoint masks, all costs small exact safe integers) returned:
    σ=0 floors [11008, 10655, 10556, 10655]
    nonzero sigma canonical cases 1386
    excluded by crude floor/degree 572
    excluded by residue-0 endpoint minimum 357
    excluded by residue-1 endpoint minimum 457
    feasible 0
The accompanying exact checker is provided for reproduction.

This disproves the existence of eight pairwise strongly cospectral vertices in EVERY cubelike graph on 128 vertices. Larger strongly cospectral sets would contain eight; group size power of two implies maximum≤4. Original existence theorem for four at d=7 gives exact maximum four. Consequently Corollary 8.3 universal tightness (original §11 open question) is false.

## Note on why this is not the same as the authors' multiplicity bound

Existing proof only uses global eigenvalue parity, multiplicity and Parseval; in dimension 7 it yields upper 8, and attempts to improve raw largest-multiplicity bound were reported fruitless. Our correction uses full Fourier-restriction fiber structure imposed by hypothetical strong cospectral subgroup, all means dictated by C∩H and the mod4 refinement dictated by σ∈H. Chord relaxation removes need to classify actual connection sets. That is why only 1386 finite patterns rather than 2^127 graphs suffice.

## 5. Analytic non-tightness in every odd dimension d≥29 and asymptotic upper bound

The dimension-seven certificate above is not essential for the negative answer: the same Fourier structure gives an **unconditional computation-free multiplicity/fiber bound** valid in every dimension, which strictly improves the quoted tight bound for sufficiently large odd dimensions.

Let V=F₂^d, N=2^d, H a strongly cospectral subgroup of cardinality s containing σ=Σ C. If H is maximal it contains σ automatically, as in §1. If needed replace C by complement when n>(N−1)/2 and choose a subgroup of the same size s containing the new σ. The complement proof in §2 applies verbatim for any d≥2, with 127 replaced by N−1. (Alternatively σ is unchanged by complement for d≥2, since the sum of all nonzero vectors is zero.) Thus n≤(N−1)/2 and after removing character (0,0), total square energy B=Nn−n²≤N²/4. Exclude the distinguished fiber a=0 entirely for the next lower bound. The s Fourier fibers now each have M=N/s entries before exclusion. Their supports are disjoint; their means μ_a=Σ_{x∈C∩H}(−1)^{a·x}, and precisely by Fourier Parseval on H,
    Σ_a μ_a² = s |C∩H| ≤ s(s−1) < s².
Their spectra lie in at most two residue classes modulo 4, with each entire fiber in one class, since σ∈H. All eigenvalues have the same parity globally.

Fix any threshold T>0. Call a fiber good if a≠0, |μ_a|≤T, and its spectral support contains no λ with |λ|≤T. There are fewer than s²/T² fibers violating the mean condition by the last displayed bound. At most T+1 fibers contain an eigenvalue in [−T,T], since eigenvalues globally lie in one parity class (spacing two), so there are at most floor(T)+1 possible such integer values and each belongs to at most one fiber. Excluding a=0 adds at most one. Thus the number t of good fibers satisfies
    t ≥ s − s²/T² − T − 2.

For each good fiber, its mean in [−T,T] and no support there imply existence of both negative and positive endpoints l<−T and u>T, chosen nearest surrounding its mean as in §4. The exact chord estimate gives
    (sum of squares in fiber)/M ≥ μ(l+u)−lu
      = μ²+(μ−l)(u−μ)
      ≥ (−l−T)(u−T).
Within a single residue class modulo 4, let t_j good fibers occur. Their chosen negative endpoints are distinct, as are chosen positive endpoints. The sorted nonnegative sequences of shifted magnitudes −l−T and u−T each have successive gaps at least 4, hence their i-th elements (zero-index i) are at least 4i. By the rearrangement inequality (elementary adjacent swaps), the sum of paired products is minimized when one sequence is reversed. Therefore the sum over these t_j fibers of the last lower bound is at least
    16 Σ_{i=0}^{t_j−1} i(t_j−1−i) = (8/3) t_j(t_j−1)(t_j−2).
This formula also gives zero correctly for t_j∈{0,1,2}. Let t_1+t_2=t, allowing an empty second class if σ=0. Each f(j)=j(j−1)(j−2)≥max(j−2,0)^3. Since for nonnegative p,q, p³+q³≥(p+q)³/4, and max(t_1−2,0)+max(t_2−2,0)≥max(t−4,0), summing over both groups shows
    B ≥ (2/3) M max(t−4,0)^3.
Combining inequalities gives the main quantitative bound
    (2/3) (N/s) max(s − s²/T² − T − 6, 0)^3 ≤ N²/4       [any T>0].

**Explicit analytical refutation of universal tightness.** For odd d=2k+1, the printed Corollary 8.3 bound is s≤2^k. Suppose it is attained, so s=2^k, N=2s² and M=2s. Set T=s/20. If k≥14, then s≥16384≥12180, so s/30≥406. Consequently
    t−4 ≥ 19s/20 − 406 ≥ 11s/12.
Then the lower bound on square energy gives
    B ≥ (2/3)·2s·(11s/12)^3 = (1331/1296) s⁴ > s⁴ = N²/4,
contradiction. Hence the original bound is non-tight for every odd d≥29. In those dimensions, since a strongly cospectral equivalence class is a subgroup coset and has power-of-two size, the maximum is at most 2^{(d−3)/2}, a factor-two improvement on the author's upper bound. This is a complete original yes/no answer using only Fourier arithmetic, Parseval and rearrangement, with no finite verification whatsoever. The exact d=7 maximum four established above is a separate sharp low-dimensional refinement, not necessary for the result.

**Asymptotically uniform upper bound.** Choose T=s^{2/3}. Then
    (s−2s^{2/3}−6)_+³ ≤ (3/8) N s.
Equivalently if x=2s^(−1/3)+6/s, then s(1−x)_+^{3/2}≤sqrt(3N/8). For all x≥0 the convexity inequality (1−x)_+^{3/2}≥1−(3/2)x holds (for x≥1 the latter is negative; for 0≤x≤1 the tangent line of y^(3/2) at y=1 lies below its graph). Hence
    s − 3s^{2/3} − 9 ≤ sqrt(3N/8).
Using the already known original bound s<√N for d≥3 yields explicit
    s ≤ sqrt(3N/8) + 3 N^{1/3} + 9.
In particular for any sequence of cubelike graphs, limsup s/√N ≤ sqrt(3/8)≈0.61237, strictly below the √N coefficient implicit in original general real-valued bound and below 1/√2 (the attainable odd-d conjectured coefficient). Even without invoking that older bound, for s≥1728 the negative terms above sum≤s/2, forcing s=O(√N) and hence the same asymptotic coefficient with O(N^{1/3}) error. This does not claim optimal asymptotic magnitude; Sin lower construction still far smaller. It does show a genuinely stronger global spectral obstruction than merely refuting tightness with dimension seven.
