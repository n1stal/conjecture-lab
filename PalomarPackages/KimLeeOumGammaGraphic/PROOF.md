# The missing cardinality obstruction in Kim–Lee–Oum's Γ-graphic delta-matroid conjecture

Donggyu Kim, Duksang Lee, and Sang-il Oum, *Γ-graphic delta-matroids and their applications*, Combinatorica 43 (2023), 963ff., [arXiv:2104.11383](https://arxiv.org/abs/2104.11383), Conjecture 1.9 (earlier conference version: Conjecture 9). The conjecture classifies when every Γ-graphic delta-matroid is representable over a finite field. The paper's Theorems 1.6–1.7 and Corollary 1.8 already establish the sufficiency, and the exact group/field type in the necessity direction. The remaining question is whether the elementary abelian group rank k is at most the field extension degree ℓ.

We prove the stronger cardinality obstruction:

> For every finite abelian group Γ and finite field F, if |Γ| > |F|+1, there exists an ordinary Γ-labelled cycle whose Γ-graphic delta-matroid is not representable over F.

This proof does not require a field-characteristic assumption. It supplies the missing implication in the original conjecture: by Kim–Lee–Oum Theorem 1.7, universal representability forces Γ ≅ (Z/pZ)^k and F ≅ GF(p^ℓ) for one prime p. Then p^k ≤ p^ℓ+1. Since ℓ≥1 and p≥2, k>ℓ would give p^k ≥ p p^ℓ > p^ℓ+1. Thus k≤ℓ. The sufficiency is exactly Theorem 1.6 of the original paper. This concludes Conjecture 1.9 affirmatively. The two previously published theorems are used only in this final mathematical comparison; the novel obstruction and its prime-power consequence are checked independently in Lean, without those theorems as axioms.

## 1. Construction of a labelled cycle

Write N=|Γ|. In the only nontrivial case N>|F|+1, N≥4. Choose an arbitrary cyclic enumeration g_0,...,g_{N-1} of every group element, with no repetitions. Take the cycle on vertices i∈Z/NZ, whose edge e_i joins i-1 to i. Give vertex i the label

    γ_i = g_i − g_{i-1}.

Every label is nonzero, and the sum of all labels is zero by telescoping.

Recall that for a graph whose vertex labels are all nonzero the source's feasible edge sets are exactly spanning forests all of whose connected components have nonzero label sum. This is the special case of the definition preceding Theorem 1.1, where the exception for entirely zero-labelled components never occurs.

Let S be an edge set with N−2 edges. It is obtained by removing two distinct edges e_i,e_j. The remaining graph consists of two paths, possibly with one-vertex components. With cyclic orientation, the vertex-sum on one arc is g_{j−1}−g_{i−1}, and on the other its negative. Both are nonzero because the enumeration is injective. Thus **every** (N−2)-element edge set is feasible.

No edge set of size N−1 is feasible: deleting just one edge leaves a spanning path whose label sum is zero. The full N-edge set is infeasible as well (it contains a cycle and the whole label sum vanishes). The empty set is feasible since each isolated vertex has nonzero label.

Consequently the maximum-cardinality feasible sets are precisely the bases of the uniform matroid U_{N−2,N}. The lower-dimensional feasible sets are not needed.

## 2. Any twisted representation can be normalized

The source defines a representable delta-matroid by nonsingular principal minors of a symmetric or skew-symmetric matrix, possibly twisted by a fixed edge set X. Since the empty set is feasible, the principal submatrix on X is nonsingular. The paper's Proposition 2.3 allows a normal representation without a twist. We give a direct proof of the particular algebra used, and check it in Lean.

Write A^T = σ A, where σ is +1 or −1, hence σ²=1. Define two square matrices D,C by specifying their rows:

- D_i = A_i for i∈X and D_i = e_i^T otherwise.
- C_i = −σ e_i^T for i∈X and C_i = A_i otherwise.

The nonsingularity of A[X] implies that D is nonsingular: if Dx=0, then x vanishes outside X, and the equations on X are A[X]x_X=0, so x=0.

Let B=CD^{-1}. The entries of H=D^T C satisfy

    H_ij = 1_{i∉X} A_ij − σ 1_{j∈X} A_ji
         = (1 − 1_{i∈X} − 1_{j∈X}) A_ij.

Therefore H^T=σH, and B=D^{-T}HD^{-1} also satisfies B^T=σB.

For any edge subset S, put T=S△X. A[T] is singular exactly when there exists a nonzero vector x supported on T with (Ax)_i=0 for all i∈T. Under the invertible change z=Dx we have Bz=Cx. At indices of X, D swaps the input coordinate with the A-output coordinate, and C swaps the output with the input, up to the nonzero factor −σ; outside X the coordinates are unchanged. These relations are exactly the statement that z is supported on S and (Bz)_i=0 for i∈S. Thus B[S] is singular exactly when A[S△X] is singular. This proves that the untwisted matrix B has the same feasible sets, including in characteristic two.

## 3. The projective-line obstruction

Suppose a symmetric or skew-symmetric matrix B on N coordinates represents the above normal feasible family.

Every principal minor of order r=N−2 is nonzero, and every principal minor of larger order vanishes. Choose any r indices and put them first. Write B in blocks

    B = [ P  Q ]
        [ R  D ]

where P is an invertible r×r principal submatrix and D is 2×2. The Schur complement W=D−RP^{-1}Q is a 2×2 matrix satisfying W^T=σW.

Each principal submatrix obtained by adjoining just one of the two remaining indices to P is singular. Its determinant is det(P) W_ii, so both diagonal entries of W are zero. The full determinant is det(P) det(W)=0, whence W_01 W_10=0. Since W_10=σ W_01 and σ is nonzero, W=0.

For either standard coordinate vector t∈F², the vector

    x(t) = (−P^{-1}Qt, t)

lies in the kernel of B. Let u=x((1,0)) and v=x((0,1)). These are independent.

For any two distinct indices i,j, a kernel vector vanishing in both those coordinates must vanish everywhere: its remaining coordinates are supported on the complement S of {i,j}, and B[S] is nonsingular. Thus every coordinate projection from span(u,v) onto a pair of coordinates is injective.

Map each coordinate i to a point of the projective line F ∪ {∞} by

    i ↦ ∞             if v_i=0,
    i ↦ u_i/v_i       otherwise.

This map is injective. Two equal infinite values would make the nonzero kernel vector v vanish on both coordinates. Two equal finite values c would make u−cv vanish on both coordinates, yet that vector is nonzero because its first remaining-block coordinate is 1. These contradictions prove N≤|F|+1. (Equivalently, the uniform upper matroid is represented over F, whose dual U_{2,N} cannot exceed the projective-line cardinality.)

Combining Sections 1–3 proves the theorem, and the original paper's two published results then establish Conjecture 1.9.

## Checked scope

The Lean files construct ordinary simple cycle graphs with their actual unordered edge sets (not just an abstract uniform basis family), show all labels nonzero, prove the two-arc component partition and telescoping label sums, verify normality and maximum feasible size, handle arbitrary representation twists exactly, and establish the finite-field cardinality conclusion via explicit kernel vectors. No numerical search is part of the proof. The final cardinality and same-prime-exponent theorems depend only on propext, Classical.choice, and Quot.sound. The earlier source Theorems 1.6 and 1.7 are credited as prior mathematical results and are not claimed to have been re-formalized here.
