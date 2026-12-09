# Succinct polynomial-time characterization of perfect state transfer in cubelike graphs

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original question and novelty screen (2026-12-09)

Chris Godsil, *Quantum Walks: Open Problems*, University of Waterloo, 2021, item 5 (https://www.math.uwaterloo.ca/~cgodsil/quagmire/QuantumWalks/problems/open-probs): asks for a characterization of the connection sets of the cubelike graphs admitting perfect state transfer that is polynomial-time in the size of the connection set. Gabriel Coutinho's doctoral thesis *Quantum State Transfer in Graphs* (Waterloo, 2014), §8.4 Problem 4, printed p.119 (PDF page 125), earlier asks an efficient test for the nontrivial case where the connection vectors sum to zero (https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/cd208a19-a827-448b-bbc3-b12116d3eada/content). The proof below answers both literal questions in full, not merely polynomial in graph vertex count 2^d.

Relevant existing results (must credit):
- Bernasconi–Godsil–Severini (2008) show PST at π/2 iff the vector sum of the connection set is nonzero. Cheung–Godsil, *Perfect State Transfer in Cubelike Graphs*, LAA 435 (2011), 2468–2474, https://arxiv.org/html/1010.4721v2 §§2–4, give the exact spectral/code criterion and minimum times. This is NOT our novel part. The criterion ordinarily quantifies all 2^d codewords. Their Theorem 4.1/Corollary 4.2 use weight divisor and code center, with examples via Royle's exhaustive cubelike graphs.
- Tan–Feng–Cao, *Perfect State Transfer on Abelian Cayley Graphs*, develop exact spectral criterion, prove weight divisor power-of-two and minimum time bounds, with bent-function examples. Our elementary power-of-two lemma is included for completeness and not claimed new.
- Coutinho–Godsil, *Perfect state transfer is poly-time*, 2016 arXiv:1606.02264 / QIC 17(5–6) (2017) 495–502, theorem polynomial in explicit matrix size (2^d), not succinct connection set. Their general theorem does not answer this question.
- 2022 monograph *Eigenvalues of Cayley Graphs* Thms 233–235 still reports the Cheung–Godsil weighted codeword divisibility and intersection criteria, not a succinct algorithm. Khalilipour–Ghorbani–Arezoomand 2025 review (Journal of Discrete Mathematics and Its Applications 10(1), 87–142) surveys exact cubelike spectral/valuation criteria and bent constructions; no succinct polynomial characterization located.
- Ward's divisibility criteria and McEliece's cyclic-code divisibility methods are old, and tests via all small Schur products may be quasipolynomial if naively enumerated. Generic weighted-automata equivalence over a finite ring uses module closure in the literature (e.g. Droste–Kuske *Weighted automata*, Handbook of Automata Theory, 2021, §8), so the basic finite-module method should not be described as a new algebraic technique. The application here is explicit small-modulus diagonal sign orbit closure, with actual polynomial bound and no graph expansion. Below includes a fully elementary modular elimination routine, not depending on a sophisticated HNF theorem or generic automata theorem.
- Searches for the exact Godsil question/title, cubelike connection set efficient/poly-time PST, weight divisibility algorithms and HNF, 2025–26 cubelike computational work, Conjectures.io, Delphi/Palomar, Left to Solve and LAIF arXiv:2612.01141 yielded no indexed exact prior solution. Registry-wide API access is incomplete and the bibliographic screen is not exhaustive. Priority provisional.

## Theorem

Input: a finite set C={c_1,...,c_m} of distinct nonzero vectors in F_2^d, encoded as m binary columns of length d. Define the ordinary unweighted simple undirected Cayley graph X, vertices F_2^d, edges x~y iff x+y∈C. There is a deterministic algorithm polynomial in d and m (hence in explicit connection-list bit length), which decides whether X has perfect state transfer between distinct vertices in its continuous adjacency quantum walk. On yes it returns the unique transfer displacement b≠0, the exact minimum positive transfer time π/(2D), and thus every pair x,x+b. In fact all PST times are odd multiples of that time. A no membership/weight test can be witnessed by an actual character a. The algorithm never enumerates the vertex set or computes a 2^d by 2^d matrix.

For connected input, d≤m because C spans the vertex space, so the arithmetic/bit complexity is also polynomial in the degree m alone after reading the input. For disconnected input the same formulas work as stated; alternatively retain only span(C) via Gaussian elimination and translate displacement back. If m=0, adjacency is zero and no distinct-vertex transfer is possible; return NO, including d=0.

## 1. Spectral reduction (known criterion, elementary derivation)

Assume m≥1. For each character a∈F_2^d, put χ_a(x)=(-1)^{a·x} and w(a)=#{i:a·c_i=1}. Here a·x is over F_2, while w is an ordinary integer in [0,m]. Orthogonal characters diagonalize the adjacency A, with real integer eigenvalue λ_a=Σ_i χ_a(c_i)=m−2w(a). Thus

  U(t)_{b,0}=2^{-d} Σ_a e^{it(m−2w(a))} (-1)^{a·b}.

All terms of the normalized sum have modulus 1. Equality |U(t)_{b,0}|=1 holds iff all terms have one common phase; the a=0 term fixes that phase to e^{imt}. Therefore PST from 0 to b≠0 iff

  e^{-2it w(a)} = (-1)^{a·b} for every a.                (1)

Translations imply the same displacement from every vertex. Set D=gcd{w(a):a∈F_2^d}, positive because some c is nonzero and some coordinate character detects it. Squaring (1), then Bézout for all finitely many weights, yields e^{-4itD}=1, so t=πk/(2D), integer k. Since t>0, k≥1. If k even, all signs in (1) are +1, forcing b=0 by nondegeneracy of the dot product. If k odd, (1) is exactly

  w(a)/D ≡ a·b (mod 2), for every a.                    (2)

Conversely (2) with b≠0 gives exact PST at all odd positive multiples of π/(2D). In particular this is the earliest PST time and the displacement is unique (evaluate at each coordinate e_j).

## 2. Determine the only possible divisor directly

Choose any c∈C. Orthogonality and distinct/nonzero columns show

  Σ_a w(a) (-1)^{a·c}
    = (1/2) Σ_a [m−Σ_i(-1)^{a·c_i}] (-1)^{a·c}
    = −2^{d−1}.

Consequently D divides 2^{d−1}, so D is a power of two, with D≤m.

Let r_j=w(e_j)=number of 1s in input row j. Some r_j>0. Compute

  δ = 2^{min{ν_2(r_j):r_j>0}},   b_j=(r_j/δ) mod 2.

Zeros contribute b_j=0 and can be ignored in the minimum. By definition b≠0, δ≤m, and δ divides all r_j. D is a power of two dividing δ. If PST occurs, (2) holds with nonzero b, so for at least one coordinate j one has w(e_j)/D odd. This gives ν_2(r_j)=ν_2(D), hence δ=D. Moreover that transfer displacement is the computed b. Thus every possible PST has this single candidate time and displacement.

Conversely, if

  w(a)−δ(a·b) ≡ 0 (mod 2δ) for every a,                (3)

where a·b is lifted to 0 or 1, then all w(a) are divisible by δ. Hence δ|D, and D|δ as above, giving D=δ. Equation (2) follows, and b already nonzero. We need only test (3) in succinct polynomial time.

## 3. Diagonal sign-span compression

Let ℓ=m+2 and q=4δ, with q a power of two and 4≤q≤4m. Put R=Z/qZ. For any a define the row vector

  v(a)=(1, (-1)^{a·c_1},...,(-1)^{a·c_m},(-1)^{a·b}) ∈ R^ℓ.

Define the R-linear functional

  F(v)=m v_0−Σ_{i=1}^m v_i−δ(v_0−v_{m+1}).

For every a, F(v(a)) is the residue modulo q of 2[w(a)−δ(a·b)]. Since q=4δ, (3) is equivalent to F(v(a))=0 for all a.

For j=1,...,d let T_j be the diagonal R-linear involution with coordinate signs (1, (-1)^{(c_1)_j},...,(-1)^{(c_m)_j},(-1)^{b_j}). By multiplicativity of characters,

  v(a+e_j)=T_j v(a).

Maintain a set S_j of actual character vectors (with their bit masks) whose v(a) span the same R-module as ALL 2^j signs with support in first j coordinates. Start S_0={0}. At step j freeze a snapshot S_{j-1}. For every a in that snapshot inspect v(a+e_j)=T_j v(a). If it does not belong to the R-span of the signs currently retained, append the actual mask a+e_j to the working set. Do not process appended vectors again at this step. End as S_j.

Proof invariant by induction. The complete set of j-coordinate signs is union of the previous complete signs and their T_j images. Since T_j is R-linear, its image module is spanned by T_j applied to the previous retained generators. Each tested image is either kept or already in the current span. The span therefore equals the span of all complete signs; every retained sign itself is actual and supported in first j bits. No untested characters needed.

Every append strictly enlarges a finite additive group contained in R^ℓ, so increases cardinality by at least a factor of two (index is an integer ≥2). Hence

  |S_d| ≤ 1+⌊ℓ log_2 q⌋ = O(m log(m+1)).

This bound holds throughout all d steps, not only in each one. The crucial gain is that there is a small list of actual characters sufficient to check this universal congruence. We test F(v(a))=0 for the retained masks. If any residue nonzero, (3) fails on an explicit character and return NO. If all vanish, linearity and span invariant show F(v(a))=0 for every a, so return YES, b and symbolic τ=π/(2δ). In fact can reject immediately when any appended generator violates F.

## 4. Exact polynomial algorithm for span membership over Z/(2^k)

Given a matrix B∈R^{ℓ×s} with current generating vectors as columns, and target y∈R^ℓ, determine whether Bx=y has a solution for x∈R^s. Do not use Gaussian elimination that assumes every nonzero residue invertible.

An elementary diagonalization suffices:
1. If the active submatrix is zero, stop. Otherwise choose an entry with least 2-adic valuation among nonzeros, using residues 0,...,q−1 (valuation infinity for zero). Swap its row and column to the first active row and column. Write entry 2^r u, u odd, 0≤r<k. Multiply pivot row by u^{-1} mod q to make its entry 2^r. Row operations are simultaneously applied to y; column operations are changes of unknowns.
2. Every active entry is divisible by 2^r modulo q because the chosen valuation was minimum; row scaling by a unit preserves this. For any entry in pivot column, choose integer g with that entry ≡ g 2^r mod q (take its least nonnegative residue divided exactly by 2^r). Subtract g times pivot row to clear the entry. This also preserves divisibility by 2^r in every remaining entry.
3. For each other entry in pivot row, choose quotient as above and subtract its multiple of pivot column from the corresponding column. Because pivot column is already zero in other active rows, this clears pivot row without changing the trailing block.
4. Recurse on trailing block, leaving completed rows/columns intact.

All swaps, unit multiplications and adding multiples of rows/columns are invertible over R (no division by nonunits performed). At most min(ℓ,s) pivots, after which system is diagonal with pivots powers of two. Existence now iff each transformed RHS entry in a pivot row is divisible by that pivot (over R) and every nonpivot row RHS is 0. Indeed pivot equation 2^r x=y mod2^k is solvable iff its representative is divisible by 2^r; extra unknowns arbitrary. This is exact.

All arithmetic is reduced modulo q≤4m, bit size O(log(m+1)), and unit inverses are computed by integer Euclid. Selecting pivot and clearing takes O(ℓs) modular operations per pivot, so O(ℓ^2 s) per membership. Thus with s≤1+ℓ log_2 q, at most d s membership tests and O(d ℓ^2 s^2)=O(d m^4 log^2(m+1)) modular operations, each on O(log(m+1))-bit integers. Actual masks require O(d s) storage; signs O(ℓ s); each image via known diagonal sign in O(ℓ) modular operations. Computing row weights, δ,b and preprocessing costs ordinary polynomial work. Therefore total deterministic Turing bit complexity is polynomial in d,m (e.g. schoolbook arithmetic O(d m^4 log^4(m+1)) is a safe loose implementation bound); no hidden graph-size term. No appeal to the hardness of minimum weight or full weight enumerator.

Equivalent variant via HNF: maintain full-rank integer lattice Λ_j=span_Z(v(a):support(a)⊂[j])+qZ^ℓ. Initialize span_Z(v(0),qI), compute row HNF after stacking current basis and T_j image. Because qI⊂Λ_j, its index≤q^ℓ and canonical HNF entries have O(ℓ log q) bits; standard polynomial HNF algorithm (Kannan–Bachem 1979, SIAM J Comput 8(4) 499–507, https://doi.org/10.1137/0208040) also gives polynomial time. But direct ring pivots above avoid external algorithm and give actual tested signs.

## 5. Pseudocode

    Input d,m and distinct nonzero columns C
    if m == 0: return NO
    r_j = count of 1 bits in matrix row j
    δ = 2^min(v2(r_j) over r_j>0)
    b_j = (r_j / δ) % 2
    q = 4δ
    S = [(0, all-ones sign vector of length m+2)]
    for j=1,...,d:
        old = snapshot(S)
        Dj = diagonal signs from row j of [0 | C | b]
        for (a,v) in old:
            w = Dj*v mod q
            if not modular_span_member(w, [v' for (_,v') in S], q):
                S.append((a+e_j,w))
    for (a,v) in S:
        if (m*v[0] - sum(v[1:m+1]) - δ*(v[0]-v[m+1])) % q != 0:
            return NO, explicit violating a
    return YES, b, π/(2δ)

Note code criterion can be audited by enumerating actual tiny test cases, but completeness and complexity are proved for arbitrary input. In particular, if connection vector sum is nonzero, at least one row weight odd and δ=1; b is exactly Σ_i c_i, all checks follow from parity, recovering classical π/2 result. The sum-zero case δ≥2 is also fully handled, including higher valuations, not merely self-orthogonal even codes.


## Reproducibility
The [standalone exact Python implementation](cubelike_pst.py) implements the modular membership algorithm and emits certificates. `python cubelike_pst.py --self-test` passes 60 modular membership comparisons and 68 exhaustive small-graph reference comparisons (58 positive cases), including divisors 2 and 4 and a nominal dimension-80 sparse input. This is not a Lean verification of the complexity theorem.
