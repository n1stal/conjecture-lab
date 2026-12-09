# infinitely many connected rank-two average-mixing graphs

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Original problem
Coutinho–Guo, *Selected open problems in continuous-time quantum walks*, Special Matrices 12 (2024), DOI [10.1515/spma-2024-0025](https://doi.org/10.1515/spma-2024-0025), Section 4, Open Problem 4.1, asks whether there are only finitely many graphs whose average mixing matrix has rank 2. The immediately preceding paragraph states no infinite family is known. They define adjacency continuous-time walk U(t)=exp(itA) and average Mhat=sum E_j∘E_j over distinct adjacency eigenvalue projections. Connected finite simple graphs are the intended setting; our family is exactly that. Answer: NO, explicitly infinitely many, with 2*16*4^r vertices for every integer r≥1.


Earlier exact formulation: Coutinho–Godsil, *Graph Spectra and Continuous Quantum Walks* (2021), Question 18.6.1, p. 337 ([course notes](https://www.math.uwaterloo.ca/~cgodsil/quagmire/Fields24/pdfs/GrfSpc3.pdf#page=349)). The April 2024 preprint's OP4.1 has different numbering; this proof answers the published journal's OP4.1.

## Seed
Write F_2^4 as integers 0..15 with binary xor and real characters χ_x(y)=(-1)^{popcount(x & y)}. Two sign functions F,G have these exact values in index order:
F = [1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
G = [1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1,-1,-1,-1]
Fixed toggle set D={4,5,6,7,8,9,10,11} (embedded in all later groups).

For any seed character x, define
a(x) = -sum_y F(y)χ_x(y)/2,
b(x) = -sum_y G(y)χ_x(y)/2,
d(x) = sum_{y∈D} F(y)χ_x(y).
Direct finite integer Walsh transform gives:

|x|a|b|d|
|---:|---:|---:|---:|
|0|0|2|0|
|1|2|-2|-4|
|2|-2|-4|0|
|3|4|0|-4|
|4|0|-2|0|
|5|-2|-2|4|
|6|-2|0|0|
|7|0|0|-4|
|8|0|-4|0|
|9|2|0|-4|
|10|-2|-2|0|
|11|-4|2|4|
|12|0|0|0|
|13|-2|0|4|
|14|-2|2|0|
|15|0|2|4|

All 16 triples (a,b,d) are different. All a,b even, |b|≤4, d∈{0,−4,4}, d(0)=0. F(0)=G(0)=1.
This small seed table is checked by exact integer sums, not heuristic. The seed graph itself need not have any special spectrum.

## Recursive sign code
For integer r≥1 put H_r=F_2^4×(F_2²)^r (H_0 is seed). Define bent sign g(y1,y2)=(-1)^{y1*y2}; its Walsh transform at w=(w1,w2) is 2s(w), where s(w)=(-1)^{w1*w2}. Let e1=(1,0),e2=(0,1).

Given F_{r-1},G_{r-1}:H_{r-1}→{±1}, start F_r(x,y)=F_{r-1}(x)g(y), G_r(x,y)=G_{r-1}(x)g(y). Flip the value of F_r at the single point (0,e1), and G_r at (0,e2). F_r(0)=G_r(0)=1 for all r; F_r(0,e2)=1. At any embedded base point x≠0 the value F_r(x,0,...,0) equals F(x).

Define virtual integer Fourier coefficients a_r(χ)=−(1/2)Σ F_r(x)χ(x), b_r(χ)=−(1/2)Σ G_r(x)χ(x). For χ=(v,w) in the dual direct product:
a_r(v,w)=2s(w)a_{r−1}(v)+α(w),  α(w)=(-1)^{w1};
b_r(v,w)=2s(w)b_{r−1}(v)+β(w),  β(w)=(-1)^{w2}.
Reason: tensor gives product of Walsh coefficients, flipped value originally +1 changes Walsh sum by −2 times the character of the flipped point, exactly +α or +β in the −1/2 coefficient. d(v,w)=d(seed-v), unchanged by embedding.

All virtual a_r,b_r are odd for r≥1. If two characters give equal triple (a_r,b_r,d) then modulo4 the common parity of a_{r−1},b_{r−1} (both even at r=1, odd thereafter) makes α,β uniquely recoverable: each lies in ±1, with distinct residues mod4, while 2s a_old always ≡2p mod4 where p is the old parity. Thus recover w, s(w), then a_old,b_old by subtracting α,β and dividing by 2s. Induction on r, seed table: the map χ→(a_r,b_r,d) is injective on *all virtual characters*, including the zero character.

Also |b_r|≤2^r*4+(2^r−1)=5·2^r−1=:B_r, by the recurrence.

## Actual unweighted graphs
Let N=|H_r|=16·4^r, r≥1. Vertices H_r×{0,1}. This is an undirected simple graph, specified by the following three honest subsets:
S_A={x:F_r(x)=−1}; S_B={x:G_r(x)=−1};
S_C=S_A Δ (D_embedded ∪ {(0,e2) in the last pair}).
The set D_embedded excludes 0, and (0,e2) is nonzero and distinct from them. All internal sets S_A,S_C exclude 0. Join (x,0),(y,0) iff x+y∈S_A; join (x,1),(y,1) iff x+y∈S_C; join (x,0),(y,1) iff x+y∈S_B. Addition is xor, so this is symmetric, zero-one, loopless. Translation by any element of H_r is an automorphism preserving each orbit.

Each real group character χ gives an invariant two-dimensional subspace consisting of vectors (χ(x)u,χ(x)v) on the two orbits. Orthogonality of Walsh characters gives a direct orthogonal decomposition of the full real vertex space into these subspaces. In normalized character basis, the adjacency restriction is:
K_χ = [[a, b], [b, c]], with
a = a_r(χ)+(N/2)·1_{χ=0},
b = b_r(χ)+(N/2)·1_{χ=0},
c = a+δ,
δ = d(seed χ)+ε, ε=β(last pair).
Indeed indicator of sign −1 is (1−F_r)/2, and toggling adds F_r(x) times the character at each toggled point. The base toggles contribute d, the last e2 toggle contributes β, because F_r=+1 there. These identities hold for every χ including 0.

For every χ, a,b odd (N/2 even), δ∈{−5,−3,−1,1,3,5}. Characteristic polynomial:
X²−sX+p,  s=2a+δ, p=a(a+δ)−b²;
discriminant Δ=s²−4p=δ²+4b².
Because b,δ odd, Δ≡5 mod8, so every polynomial irreducible over Q, with two distinct real roots.

### Decode the invariant pair (s, Δ)
For nonzero χ, these two invariants uniquely determine the full character:
1. b odd ⇒ 4b²≡4 mod32. The residues of δ² mod32 for |δ|=1,3,5 are 1,9,25 respectively. Thus Δ mod32 uniquely determines |δ|.
2. a odd ⇒ s−2≡δ mod4. Opposite odd signs have different mod4 residues, so recover signed δ. Then a=(s−δ)/2.
3. d divisible4 and ε∈{−1,1} ⇒ δ mod4 identifies ε, and d=δ−ε.
4. Recover |b| from (Δ−δ²)/4. Since the old b parity is fixed p_old (0 if r=1, 1 otherwise), b_r≡2p_old+ε mod4. Odd b has two opposite signs in distinct mod4 classes, hence signed b recovered.
5. Since χ≠0, actual a,b equal virtual a_r,b_r. We now know the injective triple (a_r,b_r,d), recovering χ as proved by induction.

Consequently all characteristic polynomials of nonzero characters are different.

For χ=0, N/2=8·4^r. Actual b≥N/2−B_r>B_r (check r≥1 by division by 2^r: 8·2^r >10−2/2^r). Invariant decode steps 1–3 still recover |δ| and |b|; |b| is strictly larger than every nontrivial character's bound B_r. Hence its polynomial differs as well.

Every polynomial is monic irreducible over Q, so different polynomials cannot share a root. Each has two distinct roots. Thus the actual 2N-vertex graph has simple spectrum.

### Connectedness
At zero character, b is the cross degree and b>B_r≥0, so every vertex has an edge into the other orbit. Every connected component therefore meets the first orbit. Group translations act transitively on first-orbit vertices, so they act transitively on components: all connected components are graph-isomorphic. More than one component would force repeated adjacency eigenvalues, contradicting simple spectrum. Hence connected.

### Rank exactly two
For simple adjacency eigenvalues with real orthonormal eigenbasis v_j, the average mixing matrix Mhat equals Σ_j (v_j∘v_j)(v_j∘v_j)^T. Its rank is the dimension of the span of the squared-coordinate vectors w_j=v_j∘v_j. Every v_j belongs to a single Walsh-character subspace (the corresponding K_χ root unique), so its absolute coordinate values are constant on each orbit: v_j(x,0)=χ(x)u/√N, v_j(x,1)=χ(x)v/√N. Therefore all w_j lie in the 2D space of vectors constant on the two orbits.

Their sum is the all-ones vector by completeness of the orthonormal eigenbasis. In the trivial-character block, diagonal difference δ=d(0)+β(0)=0+1=1 and b>0. No eigenvector (u,v) can have |u|=|v|: if u=0 also v=0 (not eigenvector), else v=±u would force equality of both diagonal entries via the two eigen equations. Hence at least one w_j is nonconstant, and together with 1 spans the 2D orbit-constant space. Thus rank Mhat=2 exactly.

Since |V|=2N=32·4^r is unbounded, the graphs form an infinite nonisomorphic family. This completely answers OP 4.1 negatively, for connected finite simple unweighted graphs, not merely weighted or disconnected ones.




## Reproducibility
The integer Walsh-signature checker is [verify.py](verify.py). Exact finite checks through 32,768 vertices agreed with the proof; the theorem itself is the infinite induction above.
