# Severini's 2010 connected cubic perfect-state-transfer conjecture — complete proof

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Exact original scope and prior art

Simone Severini, *The 3-dimensional cube is the only periodic, connected cubic graph with perfect state transfer*, J. Phys.: Conf. Ser. 254 (2010) 012012, DOI 10.1088/1742-6596/254/1/012012, arXiv:1001.0674v2 (20 October 2010), https://arxiv.org/pdf/1001.0674v2. Abstract and printed p4 lines425–437 explicitly conjecture that the 3-dimensional cube is the only connected cubic graph having perfect state transfer, without requiring graph-wide periodicity. The adjacency dynamics is explicitly exp(−itA), ordinary finite simple graph; the single-excitation Hamiltonian scale is immaterial because transfer time existential. Their set G^R_{D,3} uses distance D and regular degree3; the conjecture states Q3 for D=3 and no other graphs or distances. Our theorem proves both graph and transfer pairs, stronger all times.

**Crucial historical caution:** the first arXiv version Jan5 2010 erroneously claimed the FULL theorem; v2 expressly states result weakened after Matthew Russell found an error, https://arxiv.org/abs/1001.0674 lines16–18. Some bibliographies/DBLP still show the obsolete v1 title without “periodic”; these are not evidence of an already valid full proof. The actual revised proof only classifies integral/periodic connected cubic graphs using the thirteen known integral cubic graphs; it expressly notes regular nonperiodic graphs may have PST. Stevanović's 2011 chapter *Applications of graph spectra in quantum physics* §6 Thm6.1 (https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf) likewise explicitly includes periodic in the theorem, gives Russell's nonperiodic regular PST example. Cvetković–Simić 2012 survey similarly restricts to integral cubic. Diameter-regular cubic subclass elsewhere is not the unrestricted conjecture.

Expanded Dec9 exact name/title/“Severini conjecture cubic PST”/“only connected cubic graph” searches, recent 2023–26 preprints, Conjectures.io, TrureTuring, Delphi/Palomar public index, MathDB, LAIF, LTS, ProofXiv/Hexagon found no later general valid proof; registry-wide coverage incomplete, priority provisional. TrureTuring “Cubic Grover walks cannot have twice an odd period” is discrete-time Grover, not adjacency. 2026 Song oriented/mixed/unicyclic and abelian Cayley classifications distinct. The proof below is elementary and may have been implicit in later general methods; do not assert exhaustive novelty until expert review.

## Theorem

Let G be a finite connected simple undirected 3-regular graph with native ordinary 0/1 adjacency A. Suppose distinct vertices a,b have adjacency perfect state transfer: there exist t>0 and |γ|=1 with exp(−itA)e_a=γe_b. Then G is isomorphic to Q3, and a,b are opposite vertices (graph distance3). Conversely Q3 has PST exactly between opposite vertices and at positive odd multiples of π/2 (up to phase). No graph-wide periodicity, vertex transitivity, distance regularity, or integral full spectrum is assumed.

## 1. Integral eigenvalue support at the given vertex

Let S={θ: E_θ e_a≠0} be the distinct real eigenvalues supported at a, with E_θ the real orthogonal spectral projectors of A. Projecting the transfer gives e^(−itθ)E_θe_a=γE_θe_b. Because both projected vectors are real and the factor has absolute value1, E_θ e_b=ε_θ E_θ e_a for some ε_θ∈{−1,+1}; also supports of a,b equal. The all-ones vector is an eigenvector of A at eigenvalue3. Its eigenspace is exactly constant vectors by the connected-graph averaging equation: any real eigenvector at3 attains a maximum, all its three neighbors have same value, and propagate across connected G. Therefore E_3 e_a=E_3 e_b=(1/n)1, n=|V|, so 3 belongs to S with sign +. Every eigenvalue θ lies in [−3,3] (take a maximum-absolute-coordinate of a nonzero eigenvector), and hence 3 is largest supported. From the phase equality,
 t(3−θ)/π∈Z and its parity determines ε_θ. There must be at least one negative sign, since otherwise summing projectors gives e_a=e_b. In particular S has at least two values.

The monic minimal polynomial relative to vector e_a is p(x)=∏_{θ∈S}(x−θ). Indeed a polynomial q(A)e_a=0 iff it vanishes at every supported eigenvalue, by orthogonality of the nonzero components. Its coefficients are rational: solve the unique monic annihilator linear system in the integer vectors A^j e_a at degree |S|; lower powers are linearly independent, so rational Gaussian elimination gives the unique solution in Q. Thus S is stable under the Galois group of a splitting field of p over Q. Each θ is an algebraic integer since it is an eigenvalue of integral A.

Put δ=3−min(S)>0. The transfer ratio relation above implies every 3−θ is a rational nonnegative multiple of δ. For every automorphism σ of the finite splitting field, σ(δ)=3−σ(min S) is nonzero (σ injective, δ≠0) and positive since σ(min S)∈S lies ≤3. It equals rδ for a positive rational r. The automorphism has finite order h, so δ=σ^hδ=r^hδ, and r=1. Thus every automorphism fixes δ; a splitting field in characteristic zero is Galois, so δ∈Q. All θ are then rational algebraic integers and hence integers.

This is the supported-spectrum integrality only; it does not assert that all eigenvalues of G are integers. It also follows from standard PST ratio/regular-support results; the argument is included to avoid relying on external prerequisites.

## 2. The gap gcd is an even integer

Let g=gcd{3−θ: θ∈S}, positive since S has at least two values. By Bézout applied to the integers 3−θ and the phase equations, t g/π is an integer L>0. The signs obey
 ε_θ = (−1)^(L(3−θ)/g).
Because at least one sign is negative, L is odd. Thus ε_θ=(−1)^((3−θ)/g), and in particular t can be replaced by π/g without changing the transfer pair (only global phase changes).

If g were odd, the supported + sign eigenvalues would all be odd integers (since θ≡3 mod2 for even quotients), while the − sign eigenvalues would all be even. Form monic integer polynomials P_+(x)=∏_{εθ=+1}(x−θ) and P_−(x)=∏_{εθ=−1}(x−θ), with both products nonempty. The real eigenspace decomposition gives
 P_+(A)(e_a+e_b)=0 and P_−(A)(e_a−e_b)=0.
Reducing these exact equations modulo2, both annihilate the same nonzero vector e_a+e_b (since a≠b). But P_+≡(x+1)^r and P_−≡x^s over F2, where r,s≥1, hence coprime. Polynomial Bézout in F2[x], evaluated at the matrix A mod2 and applied to that vector, would give e_a+e_b=0, a contradiction. Therefore g is even. Since a nonzero supported gap is at most 6, g∈{2,4,6}. Consequently every supported eigenvalue belongs to {−3,−1,1,3}, regardless of which even g occurs.

## 3. Exclude support without −3; force bipartite and all four signs

Let p_θ=||E_θ e_a||². They are nonnegative, positive precisely on S, sum1, and p_3=1/n from the constant eigenspace. The first two spectral moments are
 Σ p_θ θ=A_aa=0,  Σ p_θ θ²=(A²)_aa=3.
If −3 is absent, all remaining supported values other than 3 have square1, so second moment becomes 3=9/n+(1−1/n)=1+8/n, giving n=4. A simple cubic graph on four vertices is K4. Its adjacency is J−I and U(t)=e^(it)[I+((e^(−4it)−1)/4)J]; between distinct vertices the amplitude has magnitude ≤1/2. Hence no PST for K4, contradiction. This excludes all such support subsets at once.

Thus −3 is supported. A connected cubic graph admitting eigenvalue −3 is bipartite: take a real nonzero −3 eigenvector and a coordinate of maximum absolute value M>0. The eigenvector equation and triangle inequality force all three neighbors to have coordinate of magnitude M with opposite sign. Repeating along paths, every coordinate is ±M and neighbors have opposite signs. Let D be diagonal with ±1 on the two bipartition parts. Then DAD=−A and De_a=±e_a, so eigenvalue support S is symmetric under negation (D maps E_θ to E_(−θ)). As ±3 alone would give second moment9, impossible, ±1 must both belong. Therefore S={−3,−1,1,3}, and its gap gcd is g=2.

## 4. The transfer polynomial determines the graph

Since g=2, the signs ε at eigenvalues 3,1,−1,−3 respectively are +,−,+,−. The polynomial f(x)=(x³−7x)/6 has precisely these values. The supported spectral decomposition gives
 f(A)e_a=Σ_{θ∈S} ε_θ E_θ e_a=Σ_{θ∈S}E_θ e_b=e_b,
i.e.
                  (A³−7A)e_a=6e_b.                       (∗)
This identity holds regardless of eigenvalues outside S. Likewise the supported annihilator (A²−I)(A²−9I)e_a=0 gives A⁴e_a=10 A²e_a−9e_a. There cannot be a vertex at distance4 from a because the RHS entry there is zero while the length-four walk count on the left is positive. Connectedness then implies every vertex at distance at most3 from a.

At b, equation (∗) gives (A³)_{ba}=6+7A_{ba}>0, hence b has odd distance at most3 from a because G is bipartite. If b were adjacent, the required length-three walk count would be 13, impossible: there are exactly three choices for the first neighbor u of a, and at most three length-two walks from any u to b (common neighbors of u,b, at most degree3; if u=b, exactly three). Thus (A³)_{ba}≤9. Hence dist(a,b)=3. At any other vertex z of distance3, equation (∗) makes its length-three walk count zero, impossible. So b is the unique vertex at distance3.

Let L_i be the vertices at distance i from a. We know L_0={a}, |L_1|=3, L_3={b}, and no further vertices. In a bipartite graph, all edges join consecutive distance layers (edges change distance by at most1; parity rules out equal distance). Each vertex of L_1 has one neighbor a and exactly two in L_2, so the number of L_1–L_2 edges is 6. The vertex b has three distinct neighbors in L_2. Summing degrees in L_2 gives
 3|L_2|=6+3=9.
Therefore |L_2|=3 all adjacent to b, and each has exactly two neighbors in L_1. The induced bipartite subgraph between L_1,L_2 is 2-regular simple on two 3-element parts. Equivalently it is K_{3,3} minus a perfect matching (each vertex missing exactly one cross edge). This is a 6-cycle. The whole graph is Q3: label a as 000, the three L_1 vertices as 100,010,001, the L_2 vertices by their missing coordinate basis neighbor, namely 011,101,110 respectively, and b as111. Edges are exactly single-bit changes. This gives isomorphism and antipodal transfer requirement.

## 5. Exact converse and times

For Q3 adjacency A=X_1+X_2+X_3 where X_j flips coordinate j. They commute and each squares to identity. Thus exp(−itA)=∏_{j=1}^3(cos t I−i sin t X_j), with entry to opposite bitstring equal (−i sin t)^3. Its modulus is1 iff |sin t|=1, i.e. positive odd multiples of π/2. No other distinct pair can have PST by the necessity theorem (or explicit product amplitudes). This establishes literal full conjecture.

## Alternative short integrality proof
In §1, the finite Galois argument can be replaced by a shorter trace-of-support calculation. Let δ₀=π/t>0 and integer q_θ=t(3−θ)/π≥0 for θ∈S. Some q_θ>0. Since p(x)=∏_{θ∈S}(x−θ) has rational coefficients, its x^(|S|−1) coefficient shows ∑_{θ∈S}θ∈Q. Summing 3−θ=δ₀q_θ yields
δ₀ = (3|S|−∑_{θ∈S}θ)/(∑_{θ∈S}q_θ) ∈ Q.
Thus every θ rational, and as roots of integer adjacency characteristic polynomial all are integers. This avoids any algebraic number fields beyond rational algebraic-integer fact. The preceding Galois proof remains valid but this replacement is preferred. Independent IDP and ED audits passed full original proof; primary v2 exact and explicit v1 correction confirmed by IDP.

## Shorter final classification from the second moment

Once the preceding argument gives bipartiteness and support exactly {−3,−1,1,3}, the graph classification can be shortened. In a connected cubic graph the normalized spectral weight of the Perron eigenvalue 3 at any vertex is 1/n. Bipartite symmetry gives the same weight at −3. The squared eigenvalue is 1 on the remaining support. Since (A²)_{aa}=3,

  3 = 9/n + 9/n + (1−2/n) = 1+16/n.

Thus n=8 immediately. The two parts have equal size four, and every vertex has degree three into the other part. The graph is K_{4,4} minus a perfect matching, which is the three-dimensional cube. This independently audited shortcut avoids the longer walk-counting classification in §4; no other assumptions are needed.
