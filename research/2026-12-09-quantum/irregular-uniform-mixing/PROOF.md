# Godsil–Zhan Question 6: infinite Cartesian-prime irregular graphs with global instantaneous uniform mixing

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

All formulas are exact and apply to ordinary simple unweighted undirected graphs, not signed, oriented, weighted, locally mixing, approximate, or time-averaged graphs.

## 1. Exact original problem and historical scope

Chris Godsil and Hanmeng Zhan, *Uniform Mixing on Cayley Graphs*, Electronic Journal of Combinatorics 24(3) (2017), #P3.20, DOI 10.37236/6855, arXiv:1504.00721 (first submitted April 2015), §12 Open Problems, Question 6, asks: “Are there more irregular graphs that admit uniform mixing?” The following sentence identifies the already-known star K_{1,3} and its Cartesian powers and asks for other irregular graphs with global uniform mixing. In §1 they define the walk U(t)=exp(itA) for the ordinary adjacency matrix A; uniform mixing means |U(t)_{uv}|² is the same for every pair of vertices u,v, hence 1/|V|. They explicitly distinguish this from local uniform mixing (one column). §11 gives the previously known star (claw) mixing and Cartesian-power family. The question is literal existential, not a classification; a graph not isomorphic to a Cartesian power answers it, and the infinite Cartesian-prime family below is stronger.

Primary original sources:

- https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i3p20
- https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p20/pdf (published §12, p. 26, Q6)
- https://arxiv.org/html/1504.00721v3 (arXiv §12, lines 978–981; §1 line 65 and §11 lines 910–949)
- https://arxiv.org/abs/1504.00721

The following construction proves the literal full answer and a nontrivial infinite-family strengthening: for every odd d≥3 there is a connected irregular graph on 4^d vertices that has global instantaneous uniform mixing and is Cartesian-prime (not a nontrivial Cartesian product of any graphs). All the graphs have the same explicit mixing time τ=2π/(3√3).

## 2. Exact star calculation

Use labels 0,1,2,3 for the claw C=K_{1,3}, where 0 is the center and the other three are leaves. Its real symmetric adjacency matrix is
  A = [[0,1,1,1],
       [1,0,0,0],
       [1,0,0,0],
       [1,0,0,0]].
Direct multiplication gives A³=3A. In particular the spectrum is contained in {0,√3,−√3}; all three occur, but that is not needed here. For every real t the matrix exponential is
  exp(itA)=I+[i sin(√3 t)/√3] A+[(cos(√3 t)−1)/3] A².
This follows either by summing the exponential series using A³=3A or by evaluating the polynomial on each of the three possible eigenvalues and applying the real symmetric spectral theorem.

At τ=2π/(3√3), the trigonometric factors give
  exp(iτA) = I + (i/2)A − (1/2)A²
            = (1/2)[[-1, i, i, i],
                     [ i, 1,-1,-1],
                     [ i,-1, 1,-1],
                     [ i,-1,-1, 1]].
Thus every entry has modulus 1/2. This reproduces the known exact star mixing; it is not itself a new result.

## 3. Construction of the new simple graphs

For d≥3 let V={0,1,2,3}^d. For each nonempty subset S⊆[d], define the real matrix
  A_S = B_1⊗...⊗B_d,
where B_j=A if j∈S and B_j=I_4 otherwise. Let F be an arbitrary nonempty collection of odd-cardinality subsets of [d] of size at least three. Define
  H_(d,F) = ∑_{j=1}^d A_{ {j} } + ∑_{S∈F} A_S.

This is the adjacency matrix of an actual finite simple undirected graph G_(d,F):
* Each A_S is a symmetric 0/1 matrix with zero diagonal, since S is nonempty and A has zero diagonal.
* For vertices x,y∈V, (A_S)_(x,y)=1 iff precisely the coordinates in S change, each changing along an edge of C. Indeed, outside S the identity factor requires equality, while in S the zero-diagonal adjacency factor requires distinct adjacent labels. Therefore supports of different A_S are disjoint, so their matrix sum remains 0/1 rather than weighted or multigraph adjacency.
* All singleton subsets are included. The graph contains the Cartesian power C^{□d} as a spanning subgraph; changing coordinates one at a time along the connected star shows connectivity.
* Every S used has odd cardinality. Each changed coordinate switches between center and a leaf, so parity of the number of center coordinates changes on each edge. The graph is bipartite, although bipartiteness is not needed for the original question.

These are special non-complete extended p-sums (NEPS) of claws. The underlying NEPS operation is classical; the choice of odd higher tensor terms here is what preserves the entire mixing unitary.

## 4. The exact full quantum-walk identity

Every pair A_S,A_T commutes: in each tensor coordinate the factors are I or the same matrix A, and tensor multiplication is coordinatewise. The exponential of a sum of commuting finite matrices is their product (by the series identity, or simultaneous diagonalization).

For a subset S with k=|S|, the eigenvalues of A_S are products of k eigenvalues of A and d−k copies of 1. They are contained in {0,+3^(k/2),−3^(k/2)}. This also follows from A_S³=3^k A_S and symmetry. If k≥3 is odd then
  τ · 3^(k/2) = 2π · 3^((k−3)/2),
an integer multiple of 2π. Consequently all exponential eigenvalues of exp(iτ A_S) are exactly 1, including those from eigenvalue zero, so
  exp(iτ A_S)=I_{4^d}     for every S∈F.

For the singleton j,
  exp(iτ A_{ {j} }) = I_4⊗...⊗exp(iτ A)⊗...⊗I_4,
as follows directly from the exponential series with identity tensor factors.

Hence the full, actual walk of G_(d,F) obeys
  exp(iτ H_(d,F))
   = (∏_{j=1}^d exp(iτ A_{ {j} })) (∏_{S∈F} exp(iτ A_S))
   = exp(iτ A)^{⊗d}.
Every entry of the right-hand side is a product of d numbers of modulus 1/2. Thus for every ordered pair x,y∈V,
  |exp(iτ H_(d,F))_(x,y)|² = (1/2)^{2d} = 1/4^d = 1/|V|.
The identity holds for the whole transition matrix, not merely a single initial vertex or a coarse equitable quotient. This proves global instantaneous uniform mixing exactly.

## 5. Irregular, new up to graph isomorphism, and Cartesian-prime infinite family

Let q_i(x)=3 if x_i=0 and 1 otherwise. Since the different tensor edge supports are disjoint, the degree at x is exactly
  deg(x) = ∑_{i=1}^d q_i(x) + ∑_{S∈F} ∏_{i∈S} q_i(x).
Both terms are strictly increasing in each coordinate q_i through the singleton term. The minimum and maximum are attained at all-leaf and all-center vertices, respectively:
  δ(G_(d,F)) = d+|F|,
  Δ(G_(d,F)) = 3d+∑_{S∈F} 3^|S|.
In particular it is irregular. If F≠∅ then Δ>3d, whereas the Cartesian power C^{□d} on the same 4^d vertices has maximum degree exactly 3d. Any other Cartesian power has different order, so G_(d,F) is not isomorphic to any Cartesian power of the claw. Already d=3,F={{1,2,3}} is an explicit 64-vertex example, with minimum degree 4 and maximum degree 36.

For a stronger family, take
  F_all(d) = { S⊆[d] : |S| odd and |S|≥3 }.
Then the graph is the NEPS of claws using every nonempty odd subset. The minimum degree is the number of odd subsets, 2^(d−1). The maximum degree is
  ∑_{k odd} binom(d,k) 3^k
    = [(1+3)^d−(1−3)^d]/2
    = [4^d−(−2)^d]/2.
For all odd d≥3 this equals (4^d+2^d)/2, which is strictly greater than N/2 for N=4^d.

Claim: a graph on N vertices with maximum degree greater than N/2 cannot be a nontrivial Cartesian product of simple graphs. Indeed if G≅X□Y, with a=|V(X)|≥2 and b=|V(Y)|≥2, then N=ab and
  Δ(G)=Δ(X)+Δ(Y) ≤a+b−2 ≤ab/2=N/2,
where the last inequality is equivalent to (a−2)(b−2)≥0. Thus every G_(d,F_all(d)) for odd d≥3 is Cartesian-prime. This property rules out not only old star powers but every possible nontrivial Cartesian-product construction. Different d give different orders, so this is an infinite family.

There are also many pairwise nonisomorphic choices at fixed order: for each odd k between 3 and d fix one specified k-subset S_k. Choose any nonempty subcollection of the S_k. The maximum degree equals 3d plus a sum of distinct powers 3^k and hence determines the chosen subcollection by its unique base-three expansion. There are 2^floor((d−1)/2)−1 such distinct new irregular uniform-mixing graphs on 4^d vertices. This is optional strengthening, not needed for Q6.

## 6. Novelty scope and cross-checks

This is not a claim to characterize all irregular uniform-mixing graphs or to resolve the cycle, root-of-unity, or arbitrary Cayley-graph conjectures. It answers the specifically stated Godsil–Zhan Q6 about existence of new ordinary irregular graphs, with an explicit infinite prime family.

Primary literature screen, 2026-12-09:
- Godsil–Zhan 2017 article and arXiv v3 exact §12 Q6 confirm that the historical examples are only the claw and its Cartesian powers.
- Ada Chan, "Instantaneous Uniform Mixing", 2021 workshop slides, p.30, explicitly asks the more precise question whether a nonregular graph other than the claw or its Cartesian products admits instantaneous uniform mixing: https://www.math.uwaterloo.ca/~cgodsil/quagmire/may21workshop/slides/ada_chan.pdf. The new family satisfies this exact strengthened wording.
- Hermie Monterde, *Local epsilon-uniform mixing in continuous quantum walks*, arXiv:2603.20977v1, §1 (March 2026), https://arxiv.org/html/2603.20977v1, gives the current literature overview and mentions the Cartesian claw powers as the known nonregular family; the later new families referenced there are regular Hamming-scheme graphs or oriented normal nonabelian Cayley graphs, not ordinary irregular global mixing graphs. Its results about local mixing obstructions do not give another family.
- Levine, Mesapam, Mustico, Tamon, Tucker, Zhan, *Uniform Mixing in Chiral Quantum Walks*, arXiv:2605.04414v3 (Nov 30 2026), https://arxiv.org/html/2605.04414v3, discusses improving mixing time with oriented graphs and producing flat states via measurement at stars. That is a different model; its table and introduction continue to list the original Cartesian claw powers as the pertinent undirected irregular family.
- Broad direct NEPS/tensor literature searches ("NEPS uniform mixing", "non-complete extended p-sum uniform mixing", "NEPS claw", "uniform mixing tensor star", "uniform mixing Cartesian tensor irregular", "Godsil Zhan irregular graphs", "switching uniform mixing") found classical definitions of NEPS and perfect-state-transfer results on NEPS of P3, NEPS of complete graphs/Cayley products, and complex-Hadamard-diagonalizable graph results; none supplied this star-NEPS global-mixing construction. Complex-Hadamard-diagonalizable connected undirected graphs are necessarily regular (flat Perron eigenvector with positive real entries), so those specific results cannot include this irregular family. The general commuting-product identity is standard, and we make no novelty claim for it in isolation.
- Exact public domain-indexed searches for the problem title/wording on Conjectures.io, Delphi/Palomar, TrureTuring, Left to Solve returned no matching result. LAIF arXiv:2612.01141v1 full HTML exact find "uniform mixing" had no match. Registry-wide searches may require unavailable access, so this is an indexed public literature and registry screen, not an exhaustive certification of every private or unindexed claim.

Further adversarial novelty check should focus on explicit star NEPS (also called non-complete extended p-sum, weak/tensor/direct product) with odd-coordinate terms whose walk is periodic at the original star mixing time, and especially the Cartesian-prime maximum degree family. If a prior general theorem already explicitly states these ordinary irregular examples, do not claim priority.
