# Higher chain characteristic evaluations as real face towers

## Complete answer to Problem 4.1

Gary Lazzaro, Max Wakefield and Jason Weiss, [Chain characteristic polynomials of matroids](https://arxiv.org/html/2508.04789v1), Definition 1.1 and §4.1, ask for a higher real-arrangement face interpretation, specifically of the evaluation at all −1.

Let M be a finite matroid represented by real vectors v_e. Essentialize to the dual V of their span, so dim V=r(M)=r, and let H_e be the kernel of evaluation on v_e. All subarrangements below are taken in the same ambient V (they need not be essential). A face of a subarrangement indexed by A is a realized sign vector of its defining linear forms, with three signs negative, zero, positive. The signs outside A are ignored. Each face is a relatively open convex cone. Write Z(F) for the set of its zero signs, i.e. its incident hyperplanes.

A **face tower of length k** is defined recursively:
- length zero has one empty choice;
- length one chooses a chamber avoiding all the currently present hyperplanes;
- length k+2 chooses any face F of the current arrangement, then a length-k tower in the subarrangement indexed by Z(F).

The answer is
\[
\boxed{\chi_M^{(k)}(-1,\ldots,-1)=(-1)^{kr}\,\#\{\text{face towers of length }k\}.}
\]
This gives the classical signed chamber count for k=1 and total face count for k=2. It answers the question for every chain length, rank and real-representable finite matroid. A zero defining form (matroid loop) is permitted: all its signs are zero, and an avoiding chamber of an arrangement containing it does not exist.

There is also a dimension-refined multivariate identity:
\[
\chi_M^{(2m)}(-t_1,-1,\ldots,-t_m,-1)
=\sum_{(F_m,\ldots,F_1)}\prod_{j=1}^{m}t_j^{\dim F_j}.
\]
On the right the first chosen face is F_m, the next F_{m-1} in its incident-hyperplane subarrangement, and so on. Dimensions are measured in the common ambient V, not in an essentialization at each stage. This is exact for arbitrary integer t_j and consequently a polynomial identity. In particular it is a multigraded enumerator of face towers. The source's known k=2 face polynomial is the first case.

## Proof

For an index set B, let V_B be the intersection of H_e over e in B and put w(B)=(-1)^{dim V_B}. For a subspace S, the same notation relative to S means intersect in S.

**Signed face partition lemma.** For a real finite linear arrangement in a finite-dimensional real linear space S,
\[
\sum_F (-1)^{\dim F}=(-1)^{\dim S}.
\]
Here dim F is the dimension of its zero-sign subspace in S. To prove this, start with the empty arrangement (one face S), adding one hyperplane at a time. Consider an old face F and put Z equal to its zero-sign subspace. If the new form is zero everywhere on Z, the face is unchanged. If the form does not vanish on Z but does vanish at a point of F, a sufficiently small perturbation in a direction in Z on which the form is nonzero preserves all old strict signs and realizes both signs of the new form. The two open halves have zero-sign dimension dim Z and the central piece dimension dim Z−1, by rank-nullity. Their signed weights sum to the old weight. If the new form has no zero on F, it has a single sign: opposite signs would give a zero on their connecting line segment, still in F by the strict linear inequalities. Again the weight is unchanged. This proves the lemma. The same perturbation argument also shows why the zero-sign subspace is the actual span of any nonempty face: starting from a point in the face, sufficiently small displacements along every zero-space direction remain in the face, so their differences span that space.

Apply this lemma inside V_D for D⊆A. The restricted sign profiles correspond exactly to faces of the A-subarrangement whose zero set contains D, with the same zero-sign subspace dimension. Therefore
\[
 w(D)=\sum_{F\in\mathrm{Faces}(A):D\subseteq Z(F)} w(Z(F)).\tag{1}
\]

Define the chain expression with ambient rank r fixed:
\[
 C_k(A)=\sum_{A_1\subseteq\cdots\subseteq A_k\subseteq A}
 \prod_i(-1)^{|A_i|}w(A_i),\quad C_0(A)=1.
\]
Grouping by last subset yields C_{k+1}(A)=Σ_{B⊆A}(-1)^{|B|}w(B)C_k(B). This grouping is a bijection, including the empty chain.

**Boolean cancellation.** For any function g on subsets, and any finite Z,
\[
\sum_{D\subseteq Z}(-1)^{|D|}\sum_{B\subseteq D}g(B)=(-1)^{|Z|}g(Z).\tag{2}
\]
Indeed interchange sums; the coefficient of g(B) is (-1)^{|B|}(1−1)^{|Z\setminus B|}, which vanishes unless B=Z.

For the last two stages of C_{k+2}(A), substitute (1) for the last dimension weight and interchange finite sums. For each fixed face F, the last subset D ranges in Z=Z(F). Formula (2), applied to g(B)=(-1)^{|B|}w(B)C_k(B), reduces that face's contribution to
\[
 w(Z)(-1)^{|Z|}(-1)^{|Z|}w(Z)C_k(Z)=C_k(Z).
\]
Consequently
\[
 C_{k+2}(A)=\sum_{F\in\mathrm{Faces}(A)} C_k(Z(F)).\tag{3}
\]
For one stage, (1) and the elementary alternating subset sum select exactly the zero-free sign profiles; C_1(A)=(-1)^r times the number of common-ambient chambers. The zero-stage value is 1. Induction by two stages in (3) proves the signed count.

Representation fidelity: the intersection V_B is the annihilator of span(v_e:e∈B) in the dual of the full representation span. Its dimension is r−r(B), by representability and the dual-annihilator dimension formula. Hence C_k(E) is literally the source nested-subset definition evaluated at all −1.

For the refined identity use the same proof, but replace the penultimate stage weight by (-t)^{dim V_B}, keeping the last stage weight w(D). Equation (2) gives the contribution w(Z)(-t)^{dim V_Z}g(Z)=t^{dim V_Z}g(Z), since the two subset-cardinality signs cancel. Iteration proves the identity for all paired stages and arbitrary integers t_j. □

## Lean verification

- FaceModel, FaceSplit: actual realized linear sign faces, zero subspaces, sign preservation under perturbation and convex interpolation, rank-nullity.
- FacePartition, FaceRestriction: signed face partition and its exact restriction identity (1).
- FaceBoolean: Boolean interval alternating sums and (2).
- FaceTower: all-length recurrence, exact signed total.
- LiteralChain: literal monotone chains bijected with their last subsets and preceding chains.
- RealRepresentation, RealArrangement: actual Mathlib Matroid, vector representation, dual annihilator and literal rank exponents, exact source diagonal theorem.
- FaceWeighted, LiteralWeighted: refined multivariate actual nested-chain evaluation, selected support theorem `LWWReal.paired_characteristic_face_towers`.
- Statement and Solution: canonical proof-independent public face tower, exact theorem `LWWRealClaim.lazzaro_wakefield_weiss_problem_4_1`.

All proofs use only the standard Lean axioms propext, Classical.choice, Quot.sound. No geometric or topological theorem is assumed externally: the elementary sign-partition proof is formalized directly.
