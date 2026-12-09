# Balanced fractional revival between noncospectral vertices — Godsil–Zhang's literal published Q7.2 answered yes

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Exact primary question

Chris Godsil and Xiaohong Zhang, *Fractional revival on non-cospectral vertices*, Linear Algebra and its Applications 654 (2022), 69–88, DOI https://doi.org/10.1016/j.laa.2022.08.024. Primary preprint https://arxiv.org/pdf/2110.07762v2 §6 Q6.2 (PDF p20, lines1502–1508), published version Q7.2 (printed further questions section; full published text also reproduced at https://www.academia.edu/109489756/Fractional_revival_on_non_cospectral_vertices). Literal question: Can balanced fractional revival occur between non-cospectral vertices? The published ScienceDirect preview may number it Q6.2 like the preprint; cite both conventions and DOI. Section4 preprint (lines1301–1304) defines balanced as |U(τ)00|=|U(τ)01|=1/√2. Original Theorem4.1/Lemma4.1 shows necessary γ=2 in the periodic noncospectral setting and Corollary4.2 rules it out in the previous stellar-fusion class X(a,k,c). We give an actual ordinary finite graph and establish exactly the defining amplitudes.

## 1. Rational quotient

Define the symmetric integer matrix J=[[-1,1],[1,1]], satisfying J²=2I, and B=(25/8)I+J. Then μ±=25/8±√2 are the two eigenvalues of B; both eigenvectors have both root coordinates nonzero. Put a=45/16, A=a²=2025/256, b=4/45, z=497/81. (Here A is a scalar temporarily, not graph adjacency.) Define middle and distal blocks
    D=b B+z I,       H=3 B−D.
Their exact entries are
    H=[[163/3240,131/45],[131/45,19027/3240]],
    D=[[5123/810,4/45],[4/45,5267/810]].
All entries are positive.

Choose five middle-to-distal coupling matrices C0,...,C4 with rational nonnegative entries as follows. Set
    α=348680003/41990400,
    β=2681/14580,
    R=4956871151/680244480.
Take C0=I+(β/2)J, and C1,...,C4 respectively 137463/58320 I, 14031/58320 I, 74520/58320 I, 11755/58320 I. Their exact four-square identity is
    137463²+14031²+74520²+11755²=24784355755,
    24784355755/58320² = R.
All coupling entries nonnegative, and C0 strictly positive because 0<β/2<1. Since J²=2I, C0²=(1+β²/2)I+βJ. Direct rational arithmetic gives
    R=α−1−β²/2,
    W:=Σ_{j=0}^4 Cj² = αI+βJ = H D−A I−3 B²+32 I.
The latter identity follows by expanding H D=(3b−b²)B²+(3−2b)z B−z²I, and using B²=((25/8)²+2)I+2(25/8)J. All terms commute. This is exact, no numerical approximation.

Let Q be the real symmetric rational 14×14 block matrix with seven layers of size two: root layer, middle layer, distal layers j=0,...,4. Root diagonal block is zero, root-to-middle aI, middle diagonal H, middle-to-distal j Cj, each distal diagonal D. No other nonzero blocks. In particular Q has no root loop/edge. All non-root entries nonnegative.

## 2. Exact root-visible spectrum

Every block is a polynomial in J. Decompose each 2D layer into the orthogonal ±√2 eigendirections of J; Q therefore reduces into two orthogonal sectors of dimension 7. In a sector indexed by μ=25/8±√2, write u=H(μ)=3μ−v, v=D(μ)=bμ+z, and c_j=Cj(μ). Then W(μ)=∑_j c_j²>0: C1 alone is positive. The span of root basis, middle basis and the normalized distal vector (c_j)_j/√(W(μ)) is invariant. Its orthogonal complement consists of distal-only vectors with eigenvalue v and is invisible to the roots. On this root-visible invariant three-dimensional subspace, Q is precisely
    Tμ=[[0,a,0],[a,u,√W(μ)],[0,√W(μ),v]].
Its trace is 3μ, second elementary symmetric coefficient is uv−A−W(μ)=3μ²−32, determinant is −A v=μ(μ²−32). For the last identity, μ²−(25/4)μ+497/64=0, so
    μ³−32μ = −(45/64)μ−12425/256
              = −A(bμ+z),
as A b=45/64 and A z=12425/256.

Thus the characteristic polynomial is
    (x−μ)((x−μ)²−32),
and the three eigenvalues are μ−4√2, μ, μ+4√2. They are distinct in each sector, distinct across sectors (coefficient of √2 is respectively −3,1,5 and −5,−1,3), and each eigenvector has nonzero root coordinate: a>0 and √W(μ)>0 allow the tridiagonal recurrence to propagate zero root to every component. Since the two J-eigenvectors have both coordinates nonzero, both roots support all six eigenvalues and no other graph-support eigenvalues after lifting below.

At t0=π/(2√2), the three exponentials e^(−i t0 λ) agree in each sector. The phase for μ+ is −i e^(−i t0·25/8), and that for μ− is +i e^(−i t0·25/8). Hence e^(−it0 Q) preserves the root plane, and on it acts as
    −i e^(−it0·25/8) J/√2.
All four root-block amplitudes have modulus exactly 1/√2; all other amplitudes from either root are zero. Both roots return to themselves at 2t0 up to common phase, as expected from original Lemma4.1. The distinct cubic root diagonal moments are
    (Q³)00=A H00,  (Q³)11=A H11,
because Q root diagonal zero and the only two-step round route via middle; H00≠H11. Thus marked vertices noncospectral.

## 3. Actual ordinary graph, not weighted substitute

Use scale M=116640 and N=(M a)²=328050²=107616802500, a positive even integer. Graph G has two singleton root vertices and 12 disjoint cells each indexed by Z_N: two middle cells L0,L1 and two distal cells R_{j,0},R_{j,1} for each j=0,...,4. Its vertex count is exactly 2+12N=1291401630002. The large order is not a minimum-size claim.

Join root i to every vertex of L_i, never to other cells or the other root. For every nonroot cell whose quotient diagonal weight is k=M H_ii or M D_ii, place a k-regular *simple* circulant: for even k use ±1,...,±(k/2), with no loops; for odd k also use N/2 and the first (k−1)/2 pairs. Here all k are actually even. Between two distinct nonroot cells whose symmetric quotient entry is k≥0, join cyclic position x of the first to positions x,x+1,...,x+k−1 mod N in the second (for k=0 no edges). This is simple k-regular on each side (a biregular graph) with no duplicates. Include precisely those within/between-cell blocks prescribed by Q. Exact integer scaled weights:
    MH00=5868, MH11=684972, MH01=339552;
    MD00=737712, MD11=758448, MD01=10368;
    MC0=[[105916,10724],[10724,127364]];
    MC1=274926I, MC2=28062I, MC3=149040I, MC4=23510I.
Every nonroot within-cell weight is <N−1, every between-cell weight ≤N, so constructions are feasible. All cross cells have disjoint vertices, no multiplicity or weights. Both middle cells connect to each other by positive cross degree, both roots connect to corresponding middle cells, and every distal cell connects to a middle cell positively. Thus G is connected (each individual vertex in each cell has a route to a root). Graph ordinary finite simple undirected unweighted.

Let P be the 0/1-singleton and N^(−1/2)-constant-cell embedding from R^14 into R^{V(G)}; its columns are orthonormal. Let A_G be the actual adjacency matrix. Equitable adjacency counts give A_G P=P(M Q). Indeed nonroot cell sizes all N and each corresponding (bi)regular degree is precisely M times its Q entry. Root-to-middle normalized entry is √N=M a, from complete star, while root-to-root entry zero. Hence power-series exponential gives exactly e^(−it A_G)P=P e^(−iMt Q) for every real t. Root plane embeds onto the *actual two standard basis vectors* and no other graph support appears.

At τ=t0/M=π/(2√2·116640)>0, actual root block is precisely −i e^(−it0·25/8) J/√2, and amplitudes from either root to any other vertex vanish. This is proper balanced fractional revival, with nonzero probabilities exactly 1/2 at each marked vertex. Convention e^(+it A_G) in original paper gives conjugate amplitudes with identical probabilities at the same positive τ. The actual A_G³ diagonal moments differ by M³ A (H00−H11) = −M³ A·2(3−b)≠0. Therefore a,b noncospectral (cospectral vertices have identical closed-walk moments). This fully answers Q7.2 positively, with an explicit graph. Scaling M by any positive even-compatible integer factor gives more connected examples.

## 4. Novelty scope and independent verification

Exact primary citation checked and Q7.2 literal scope as above. Search exact phrase "balanced fractional revival" "non-cospectral" plus "noncospectral", "unweighted graph", and targeted registry Conjectures.io found only Godsil–Zhang original unresolved question, prior impossibility in their X(a,k,c), older cospectral balanced antipodes, and Laplacian variants. The 2026 Kirkland–Zhang threshold graph Laplacian FR paper concerns Laplacian rather than adjacency, distinct. 2026 Minh–Sriwongsa zero-divisor graph arXiv:2605.00518 studies (mostly strongly cospectral) adjacency families; it does not give balanced noncospectral existence. Full priority search is provisional, not exhaustive. Our earlier Q7.3 quartic example has phases non-antipodal and is not balanced, distinct target. Expanded searches are not exhaustive; two independent mathematical and primary-scope audits passed.

---

## Compact explicit 10,370-vertex witness for Godsil–Zhang Q7.2

This smaller explicit witness strengthens the preceding existence proof. Both independent mathematical audits passed; native Lean verification is pending.

Let J=[[-1,1],[1,1]], so J²=2I. Set B=36I+6J, H=22I+15J=[[7,15],[15,37]], D=86I+3J=[[83,3],[3,89]]. Three coupling blocks C0=30I+J=[[29,1],[1,31]], C1=C2=12I. Construct the symmetric integer 10×10 block matrix Q, with five layers of size two: root block zero; root-to-middle 36I; middle diagonal H; middle-to-distal j C_j (j=0,1,2); each distal diagonal D; all other blocks zero.

Exact identities:
    H+D=3B,
    B²=1368I+432J,
    HD=1982I+1356J,
    W:=Σ C_j² = (902+144+144)I+60J =1190I+60J
               = HD−1296I−3B²+4608I.

Every block is a polynomial in J. Split into orthogonal ±√2 eigendirections, each a five-dimensional sector. For μ=36±6√2, write u=H(μ), v=D(μ), c_j=C_j(μ). The root-visible three-dimensional subspace is spanned by root, middle, and normalized distal direction (c0,c1,c2)/√(Σ c_j²). It is invariant because all distal diagonal entries in the sector equal v; its orthogonal complement is distal-only and root-invisible. The matrix on it is Tμ=[[0,36,0],[36,u,√W(μ)],[0,√W(μ),v]]. Here W(μ)>0 from the two C_j=12I. Trace=3μ, second elementary coefficient=uv−1296−W(μ)=3μ²−4608, determinant=−1296v. Also μ²−72μ+1224=0 and v=68+μ/2, hence
    μ³−4608μ = (72²−1224−4608)μ−72·1224
               = −648μ−88128 = −1296v.
The characteristic polynomial is (x−μ)((x−μ)²−4608). Its three eigenvalues are μ−48√2, μ, μ+48√2. All six root-visible eigenvalues are distinct, and each eigenvector has nonzero root coordinate by the nonzero tridiagonal offdiagonals. Both J-eigenvectors have both coordinates nonzero. Thus both marked roots support exactly these six eigenvalues.

At τ=π/(12√2), the eigenphases of each sector coincide since τ·48√2=4π; the phases of μ+=36+6√2 and μ−=36−6√2 are respectively −i and +i times common ζ=exp(−iτ·36). Consequently exp(−iτQ) preserves the actual root plane, acting there as −iζ J/√2. All four root-block entries have modulus 1/√2 and all other entries in those columns vanish. The two cubic diagonal moments are 1296 H00=9072 and 1296 H11=47952, hence different.

### Actual ordinary graph

Take N=1296 and two singleton roots a,b. Add eight disjoint cells of size N, indexed by Z_N: middle L0,L1, and distal cells R_{j,0},R_{j,1} for j=0,1,2. Join root i to all of L_i, never to any other cell or the other root. Within each nonroot cell with its prescribed Q diagonal k (7,37,83,89), put the simple k-regular circulant with shifts ±1,...,±((k−1)/2) plus antipode N/2. All k odd and k<N, N even, so this is actual simple and degree exact. Between distinct nonroot cells with prescribed Q entry k≥0, join x in the first to x,x+1,...,x+k−1 in the second (mod N), yielding simple k-biregularity, no multiple edges. The only nonzero between-cell entries are H01=15 for middle pair; D01=3 for each distal pair; C0=[[29,1],[1,31]] for middle to distal j=0; C1=C2=12I for the other two. All k≤N, so feasible.

The graph has exactly 2+8N=10,370 vertices and 416N=539,136 edges: roots 2N, middle 22N internal+15N cross, each distal pair 86N internal+3N cross, and middle-distal 62N+24N+24N. Every distal vertex connects to a middle vertex; both middle cells connect to their root and to each other; therefore graph connected. No loops, weights, parallel edges, or hidden adjacency assumption.

The normalized equitable cell embedding P (root singleton vectors, other cell-constant vectors with entries 1/36) is orthonormal, and actual adjacency A_G obeys A_G P=P Q by exact cell degree counts; the root-to-middle normalized entry is √N=36. Thus exp(−itA_G)P=P exp(−itQ) for every real t. At the same positive τ, the actual marked basis vectors therefore exhibit balanced fractional revival, since their two amplitudes each have squared modulus 1/2 and all others vanish. The cubic diagonal moments of true A_G are 9072 and 47952, so roots are noncospectral. The original positive-exponent convention simply conjugates this root matrix, leaving absolute amplitudes unchanged.

This is a direct compact witness to the same original published 2022 Q7.2, no minimum-order claim. No search evidence is part of proof; every coefficient is explicitly rational/integral with elementary checks.
