# Multilinear representability of coordinate q-matroids

## Source and exact result

Gluesing–Luerssen and Jany, *q-Polymatroids and Their Relation to Rank-Metric Codes*, J. Algebraic Combin. 56 (2022), 725–753, DOI 10.1007/s10801-022-01129-y, arXiv:2104.06570v3, §4, Example 4.8 and immediately following paragraph (PDF p.13), ask which of their nonrepresentable q-matroids from the Vámos, non-Pappus, Fano in odd characteristic, and non-Fano in even characteristic examples can be represented by ordinary F_q-linear matrix rank-metric codes.

The general structural theorem below uses the coordinate q-matroid correspondence of Andrew Fulcher, *A cyclic flat embedding theorem for transversal q-matroids*, arXiv:2603.13550v1, §3. It is a multilinear analogue of the characteristic-compatible scalar representability assertion. The scalar statement was already proved by Rozhon and Zámečník, *Characteristic-Compatible Lifting and Natural Direct-Sum Presentations for q-Matroids*, Project Diderot OA:953fb228 (July 17, 2026); it is not claimed here as new.

Let F be a finite field, E a finite set and M a classical matroid on E. Let Q be a q-matroid on F^E whose cyclic flats are exactly the coordinate subspaces corresponding to cyclic flats of M, with the matching ranks. Then **Q is representable by an F-linear matrix rank-metric code (of some positive width) if and only if M is multilinearly representable over F (of some positive block size).** Thus the whole coordinate-lift class has an exact reduction to ordinary multilinear representation theory. Width may increase, and no claim of fixed-width equality is made.

The forward construction in fact accepts an ordinary block representation over any finite field K equipped with an embedding F→K, and then restricts scalars after a further finite extension. For the converse, the field is F itself.

For the three remaining negative examples of GLJ Example 4.8, no such matrix code exists, over every indicated field and every positive width. For non-Fano the omitted line can be arbitrary among the seven Fano lines. The non-Pappus positive example is supplied by our earlier strict proof of the non-Pappus q-matroid; it is not duplicated or claimed anew here.

## General theorem

Write r_M(S) for the ordinary rank, and E_S for the span of the coordinate vectors indexed by S. The exact cyclic-flat reconstruction theorem is proved in the included modules:
[
 r_Q(U)=\min_{S\subseteq E}\bigl(r_M(S)+\dim_F U-\dim_F(U\cap E_S)\bigr),
 \qquad r_Q(E_S)=r_M(S).
]
This follows by reconstructing rank as the minimum over cyclic flats of rank plus the dimension gap (for Q) or cardinality gap (for M), using the two-way cyclic-flat correspondence. The proof verifies those reconstruction lemmas for arbitrary q-rank and ordinary actual Mathlib Matroid, rather than assuming the displayed formula.

### Ordinary multilinear representation implies matrix code

Suppose A_e is an R×B block over a finite extension K of F, |B|=m>0, with concatenated column rank
[
\operatorname{rank}_K[ A_e:e\in S]=m r_M(S).
]
Choose a column matrix Y over F spanning a given U; write N_Y for the vector matroid of the rows of Y (after extension to K). Projection rank-nullity gives
[
r_{N_Y}(S^c)=\dim U-\dim(U\cap E_S).
]
Consequently r_Q(U)=min_S(r_M(S)+r_{N_Y}(S^c)).

Introduce independent variables t_{e,b} for all e and b. The matrix indexed by R and columns (j,b) is
[
 B(t,Y)_{i,(j,b)}=\sum_{e\in E} (A_e)_{ib}t_{e,b}Y_{ej}.
]
Every specialization has rank at most m r_Q(U): split the sum at a minimizing S. The first part factors through the concatenation of its block columns, hence has rank at most m r_M(S). The second part factors through the complementary row matrix tensor the identity on B, hence has rank at most m r_{N_Y}(S^c). The rank of the scaled blocks does not exceed the original block rank.

Here is the exact lower-bound route implemented in Lean. Explode E into E×B. Let A' be the vector family of individual columns of A_e, and Y' the vector family of rows of Y tensored with the standard B-vectors. For an arbitrary cut X⊆E×B let a_e=|X∩({e}×B)| and S_j={e:a_e>j}, j=0,...,m−1. A nested greedy basis of M meets each S_j in a basis. Indeed one constructs a basis of the smallest level and repeatedly extends it to a basis of the next larger level; the intersection with a preceding level remains the old basis by maximality. All selected columns indexed by this independent coordinate set are linearly independent because the entire blocks on an independent set have full concatenated column rank. Hence
[
\operatorname{rank} A'(X)\ge\sum_{j=0}^{m-1}r_M(S_j).
]
For the other family, the full block forms Y⊗I_m have normalized rank function N_Y, and the complementary cut has levels S_{m−1−j}^c. Thus
[
\operatorname{rank} A'(X)+\operatorname{rank}Y'(X^c)
\ge m r_Q(U).
]
The included strict vector-matroid intersection proof (derived via dual representation and vector Rado) gives a common independent set I⊆E×B of size at least m r_Q(U). Specializing the diagonal variable to 1 on I and 0 outside I gives a product of a full-column-rank matrix with a full-row-rank matrix; its rank is |I|. Accordingly some appropriate minor of the generic product is nonzero. The proof picks one such polynomial minor for every needed test. Their finite product is nonzero, and over the algebraic closure of K there is a simultaneous nonzero evaluation. Its finitely many coordinates generate a finite extension T of K. This produces a single t whose specialized matrix has exactly rank m r_Q(U) for every U.

Scale each actual block column by this chosen t_{e,b} and take the row-generated matrix code over T, viewed as an F-linear code by expanding each of its B entries over an F-basis of T. This is an F-linear subspace C of F^{E×w}, w=m[T:F]>0. For each U, the rank of the restriction map by Y equals [T:F] times the extension-field block rank; rank-nullity identifies this rank exactly with dim_F C−dim_F(C∩orthCode(U)). Hence its normalized column q-rank is r_Q, for *all* F-subspaces U. No extension-field linearity of the resulting width-w code over F_{q^w} is asserted.

### Matrix code implies ordinary multilinear representation

Let C≤F^{E×w} be an F-linear code representing Q. Choose an actual F-basis of C and for each coordinate e form a block A_e consisting of the e-rows of the basis matrices (indexed by basis vector and width position). Inspection of the restriction map on E_S identifies its image rank with the concatenated block-column rank. Thus
[
\operatorname{rank}_F[A_e:e\in S]=
\dim C-\dim(C\cap\operatorname{orthCode}(E_S))
=w r_Q(E_S)=w r_M(S).
]
This is an ordinary multilinear representation over F. Both directions are formalized for arbitrary finite field, ordinary matroid, and q-rank satisfying the exact source correspondence.

## Exact negative examples in GLJ 4.8

For a family H of k-subsets with pairwise intersections of size at most k−2, the paper defines the q-rank to be k−1 on the designated coordinate k-spaces and min(k,dim U) elsewhere (Proposition 4.6). The included source model is precisely this rank function, with actual coordinate subspaces and actual matrix code. Restricting any alleged matrix code to coordinate sets yields subspaces whose sum dimensions are m times the ordinary rank of Proposition 4.5.

### Vámos

Use the source labels and blocks A={1,4}, B={2,3}, C={5,6}, D={7,8}. All four individual block spans have dimension 2m. Every pair except C+D has dimension 3m; C+D and A+B+C and A+B+D have dimension 4m. Then A∩B has dimension m, but (A+C)∩(B+C) has dimension 2m and contains C, so equals C. Thus A∩B⊆C, and similarly A∩B⊆D. Since C∩D=0 this is impossible for m>0. This is the familiar ordinary Vámos/Ingleton obstruction, applied exactly to the q-code rank data. It needs no assumption of scalar representability.

### Fano and non-Fano

Use the paper's seven lines 124,235,347,157,267,456,136. For the common six lines except 456, let A,B,C,D,E,F,G be the seven block subspaces, of dimension m. The first three are in direct sum (their joint rank is 3m). Every pair is disjoint. The six lines impose D≤A+B, E≤B+C, F≤A+C, and G≤D+C,E+A,F+B.

Take a nonzero g∈G. Unique direct-sum decomposition g=x+y+z with x∈A,y∈B,z∈C, and the three incidences through G, give x+y∈D, y+z∈E, x+z∈F. Pair disjointness G∩F=0 and G∩B=0 imply y≠0 and x+z≠0 respectively.

For Fano, the line 456 gives F≤D+E. Write x+z=d+e there. Unique A and C coordinates and pair disjointness D∩B=E∩B=0 force d=x+y and e=y+z. Thus 2y=0, impossible in characteristic different from 2.

For non-Fano, omit 456. In characteristic 2, the displayed vector x+z is also (x+y)+(y+z)∈D+E. It is nonzero and in F, whereas the omitted line now has rank 3m, forcing F∩(D+E)=0. Contradiction. Every other omitted line is equivalent to 456 by one of seven explicit verified permutations of the Fano lines (the source allows any omitted line).

## Scope and novelty

The generalized multilinear transfer is the main result. The three negative examples finish the cases in GLJ 2022 Example 4.8 not supplied by the earlier non-Pappus positive construction. The classical Fano and Vámos rank obstructions themselves are standard; no priority claim is made for those elementary classical arguments. The proof does not claim a characterization of arbitrary, non-coordinate q-matroids, nor preservation of an exact fixed width. It does not conflate ordinary scalar representation with ordinary multilinear representation. The standalone Lean statements use the exact q-rank reconstruction hypotheses and literal source rank functions.

Lean source checked with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with warnings treated as errors for all proof modules, no private axioms. Details in the replay receipt and manifest.

## Explicit lift and undecidability (v2)

The coordinate correspondence in the first theorem is not merely a promise about a preexisting q-matroid. For every ordinary finite full-ground matroid M define its lift by

    R_M(U) = min_{S⊆E} (r_M(S) + dim U − dim(U∩F^S)).

This finite minimum is an effective construction from an ordinary finite rank table and finite-field arithmetic. Its mathematical model is `liftRank` (minimum via Nat.sInf), and attainment and every upper bound are proved by `liftRank_attains` and `liftRank_le`.

The q-rank dimension bound follows by choosing S empty. Monotonicity follows from monotonicity of dimension modulo the fixed coordinate space. For submodularity, choose minimizing sets S,T for U,V; use S∪T for U+V and S∩T for U∩V. Matroid rank is submodular. The codimension gap inequality follows from

    (U∩F^S)+(V∩F^T) ⊆ (U+V)∩F^(S∪T)

and exact dimensional addition for subspaces, noting that the intersections of the left summands equal (U∩V)∩F^(S∩T). The coordinate identity follows by choosing S itself for U=F^S and the ordinary matroid inequality r_M(S) ≤ r_M(T)+|S−T| for each candidate T.

We verify the exact two-way cyclic-flat correspondence. Let a cyclic flat U attain the minimum at S. If U is not contained in F^S, choose a hyperplane B of U containing U∩F^S. The same term at B is exactly one smaller, violating the cyclicity of U. Thus U⊆F^S; by the preceding coordinate rank identity the ranks of U and F^S are equal. Flatness forces equality U=F^S. Ordinary cyclicity of S follows by applying cyclicity of U to each coordinate hyperplane of U, removing one point of S. Ordinary flatness follows by taking the coordinate space of the ordinary closure, which has the same rank and contains U. In reverse, for ordinary cyclic flat S, apply q-cyclic-flat reconstruction to F^S. A minimizing q-cyclic flat is F^T for an ordinary cyclic flat T, hence r_M(S)=r_M(T)+|S−T|. If e∈S−T, deleting e does not lower r_M(S) but the term at T falls by one, contradiction. So S⊆T and their ranks are equal. Ordinary flatness gives S=T. This proves the required correspondence without a promise or any additional mathematical premise.

Consequently `liftRank_multilinear_iff` is an unconditional equivalence between existence of an ordinary block representation of M over a fixed finite field F and existence of an actual F-linear rank-metric matrix code (of some positive width) representing R_M. The exact recovery of ordinary ranks is also strict Lean-checked.

**Computability corollary.** Kühne and Yashfe, *Representability of matroids by c-arrangements is undecidable*, Israel Journal of Mathematics 252 (2022), Theorem 1.3 (arXiv:1912.06123v2, p. 2), prove undecidability of ordinary multilinear matroid representability over every fixed field. Our ordinary block definition is equivalent to their subspace-arrangement definition: take column spans of the blocks, or choose bases of the subspaces and use those as block columns, padding zero blocks for loops. Therefore for each fixed finite field F, arbitrary-width matrix-code representability of finite q-matroids is undecidable, even on the explicit coordinate subclass. If an algorithm decided matrix-code representability, computing the finite rank table of R_M and applying that algorithm would decide the published undecidable problem. In particular there is no computable bound B(n) on the minimum required code width of all representable q-matroids on F^n: otherwise enumerate widths 1..B(n) and all subspaces of the finite matrix spaces, checking their rank functions exactly, to decide representability.

The entire mathematical reduction and its explicit rank-function construction are independently machine-checkable in Lean. The undecidability consequence uses the published Kühne–Yashfe theorem as a prior theorem; its own uniform-word-problem proof, machine semantics, and implementation of the finite enumerator have not been formalized here. Do not imply otherwise.
