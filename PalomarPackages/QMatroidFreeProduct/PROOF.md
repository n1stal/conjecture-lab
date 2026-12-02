# The free product of representable q-matroids is representable

## Statement and provenance

We settle the open representability-closure question explicitly posed
in the introduction of Andrew Fulcher, *A cyclic flat embedding theorem
for transversal q-matroids*, [arXiv:2603.13550v1](https://arxiv.org/abs/2603.13550),
13 March 2026. The free product itself was defined by Gianira N. Alfarano,
Eimear Byrne and Andrew Fulcher, *The Free Product of q-Matroids*,
Electronic Journal of Combinatorics 32(3), 2025, #P3.52
([article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i3p52),
[arXiv:2412.13025v1](https://arxiv.org/abs/2412.13025)).
Theorem 23 in the published version (Theorem 3.6 in the arXiv version)
is its exact rank formula. Section 6, question (2), asks about the
upper-right block of representations. We give a general existence
theorem for that block after extending the field, including for any
fixed full-row-rank representations of the factors over potentially
different finite extensions.

**Theorem.** Let M1 and M2 be representable q-matroids over a finite
ground field F, on finite-dimensional F-vector spaces E1 and E2.
Write r1,r2 for their rank functions and k1,k2 for their total ranks.
Fix full-row-rank representation matrices G1 and G2, over finite
extensions K1 and K2 of F, respectively. There is one finite common
extension L of these representation fields and a matrix T over L
such that the block upper triangular matrix

    G = [ G1  T  ]
        [  0  G2 ]

over L represents M1 □ M2 on all F-subspaces of E1⊕E2.

There is no restriction to uniform, transversal, nested, or coordinate
q-matroids. No claim is made that the original representation field is
sufficient, or that the extension degree is optimal. This is the
representability-closure assertion, not a claim to resolve the distinct
minimal-field problem in §6(4). The earlier Theorem 23 rank formula and
the upper triangular necessary form in the source are explicitly credited.

## Proof

Embed K1,K2 into a common finite extension K of F, keeping the embeddings
compatible with the original F-structures. This is possible by embedding
K2 in an algebraic closure of K1 over F and adjoining the finitely
many image elements. Extension of scalars preserves every matrix rank,
so the two factor representations remain valid over K.

Fix an arbitrary F-subspace U≤E1⊕E2. Let A0 be the first-coordinate
slice of U (those first coordinates u for which (u,0)∈U), and let P
be the image of U under second-coordinate projection. Choose F-bases
of A0 and P, and lift each basis vector of P to a vector of U. These
vectors together with the left-slice basis form a basis of U. In the
corresponding adapted basis its coordinate matrix is

    Y_U = [ Y_L  Y_R ]
          [  0   Z   ],

where the columns of Y_L form a basis of A0 and the columns of Z
form a basis of P. In particular Z has full column rank over F and
also over K.

Consequently the representation product is

    G Y_U = [ G1 Y_L  G1 Y_R + T Z ]
            [    0         G2 Z     ].

Put A=G1 Y_L, C=G2 Z, D=G1 Y_R, B=D+TZ. Regard these matrices
as linear maps between their respective finite-dimensional K-spaces.

### The exact block rank calculation

For any B, consider L_B:(x,y)↦(A x+B y,C y). Projection onto the second
coordinate of its image has image im C. The kernel of this projection
on im L_B is the first-coordinate space im A+B(ker C). Thus

    rank L_B
      = rank C + dim(im A+B(ker C))
      = rank A + rank C + rank(B|ker C mod im A).

Here the last rank is that of the map ker C → K^k1/im A. It is bounded
by both k1−rank A and dim ker C. The exact upper bound is

    rank A + rank C + min(k1−rank A, dim P−rank C).

This bound is attained: choose a linear map ker C → K^k1/im A
of maximal possible rank (use a basis injection into, or a surjection
onto, the smaller-dimensional space). Lift it linearly to K^k1 and
extend to the whole coefficient space of P. This specifies a map B.

Because Z is injective, it has a linear left inverse J. Choose
T=(B−D)J; then D+TZ=B. Thus for this U the exact rank upper bound
is achieved by a K-valued upper-right block, with the prescribed
diagonal blocks unchanged.

Since G1,G2 represent the factors, rank A=r1(A0) and rank C=r2(P).
Therefore the maximum rank achievable for this U is

    m_U = r1(A0)+r2(P)+min(k1−r1(A0), dim P−r2(P)),

precisely the free-product rank in source Theorem 23. This also gives
a direct description of the rank condition for any proposed
upper-right block: the residual map ker C → K^k1/im A must have
the maximal possible rank. The proof holds also at zero dimensions.

### One choice works for every U

Allow the entries of T to be independent indeterminates over K.
For each U, the preceding construction shows that some m_U×m_U
minor of G Y_U is nonzero at a K-valued block. The determinant of
that same minor is a nonzero polynomial in the indeterminates.
(For m_U=0 the empty minor is 1.)

There are finitely many U because the ground field and dimensions
are finite. The product of our chosen nonzero minor polynomials is
therefore nonzero in the polynomial ring, which is an integral
domain. Over the infinite algebraic closure of K a nonzero
multivariate polynomial cannot vanish at every point. Choose
a common tuple T where the product is nonzero. Its finitely many
coordinates lie in one finite algebraic extension L of K.

For every U simultaneously, the specialized matrix has rank at least
m_U. The preceding universal upper bound, which holds over L as well,
gives rank at most m_U. Hence the rank equals the free-product rank
on every U. At U=E1⊕E2 this rank is k1+k2, so the constructed block
matrix has full row rank. This completes the proof of representability
closure.

## Mechanical proof and source fidelity

The selected theorem is
QFreeProduct.alfarano_byrne_fulcher_free_product_matrix in Solution.lean.
It uses actual base-field subspaces, field homomorphisms and matrices.
The first slice is the comap along inclusion into the first factor;
the second projection is the map along second-coordinate projection.
Their ranks enter *exactly* the formula in Theorem 23. Matrix
representation rank is the dimension over the extension field of
the span of the matrix images of all vectors in the subspace; the
basis-matrix equivalence is proved. The matrix columns have the
literal entries [G1,T;0,G2] and row indices Fin(k1+k2). The direct
sum coordinates are identified with the product by Mathlib's linear
equivalence, and the full row rank and equality for all subspaces are
explicit in the selected theorem. A separate argument proves the
three q-rank axioms of the resulting rank.

Each ingredient, including the rank calculation, maximal residual
map, adapted basis, common extension, polynomial nonvanishing and
rank of the specialized matrix, is proved in Lean. No external
matroid intersection, representability, or finite-geometry theorem is
assumed. Some generic finite-field and matrix-rank utilities were
reused from earlier independently checked work; the present result
does not depend on the prior-credited Fulcher C3.17 theorem itself.
Jaime Nistal directed research; AI agents developed the mathematical
proof and Lean verification. No original-author endorsement or
human peer review is claimed.

## Prior-art audit

The exact open assertion still appears in the March 2026 preprint
arXiv:2603.13550v1. Earlier EJC 2025 #P3.52 treats uniform examples,
a necessary triangular form, and clubs, but does not prove arbitrary
representability closure. Its source Theorem 23 is the rank formula
used here, not a representation construction. Fulcher 2026 proves
closure for the distinct class of transversal q-matroids; our result
covers all representable factors, not just those. Alfarano--Jurrius--
Neri--Zullo's 2026 direct-sum result for uniform q-matroids concerns
the other binary operation. The known failure of representability for
general direct sums is compatible with this proof for free products.

Broad exact and alternative phrase searches through 2026-12-02,
including current literature, arXiv, Project Diderot, Palomar,
TrueTuring, Hexagon, AIxIv, the OpenAI mathematics catalogue, and
queries of GitHub/Left to Solve, found no previous full resolution.
The recent October 2026 *Construction of Regular Fat Linear Sets and
Non-Representable q-Matroids*, arXiv:2610.17055v1, mentions free
products of rank-one uniform q-matroids and studies direct sum
obstructions; it does not establish the closure theorem. The earlier
July 17, 2026 Project Diderot manuscript by Rozhon and Zámečník,
*Characteristic-Compatible Lifting and Natural Direct-Sum Presentations
for q-Matroids*, settles Fulcher C3.17 and direct-sum presentations,
not this general free-product assertion. The separate C3.17 result
is not a new claim in this package. This literature audit is not an
absolute proof of priority.

## A second open question: fixed-field evasiveness is sufficient

We also settle a distinct explicit question in Alfarano–Byrne–Fulcher,
*The Free Product of q-Matroids*, EJC 32(3) (2025), #P3.52, §6(3)
([published PDF, pp.29–33](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p52/pdf/)),
[arXiv:2412.13025v1](https://arxiv.org/pdf/2412.13025) §6(3).
The published Theorem 85 (arXiv Theorem 5.14) proves necessity of
the following condition for the free product of two uniform q-matroids;
§6(3) asks whether the condition is sufficient. The paper proves the
converse in rank one, but does not settle arbitrary ranks.

Let the specified representations of the two uniform factors be G1,G2,
over a common extension K/F, with positive row ranks k1,k2, and fix
an arbitrary upper-right block T. Put k=k1+k2 and

    G = [ G1 T ]
        [ 0 G2 ].

Let S be the F-linear image of the ground space under G, precisely the
q-system of source Notation 83; let E=K^k1⊕0. The source's
(Λ_{k−1,k1}, k−1)-evasiveness condition (Definitions 79–81) is

    dim_F(S∩H) ≤ k−1 for every K-hyperplane H with E not contained in H.

**Theorem.** The fixed matrix G represents the exact uniform free-product
rank function if and only if its q-system S is evasive in this sense.
This is a fixed-field criterion, requiring no enlargement of K, and
holds for every specified pair of uniform factor matrices and every T.

### Sufficiency

Write r_free for the rank function in Theorem 23. The block-rank inequality
proved above always gives r_G(U)≤r_free(U), for every F-subspace U.

First take U with r_free(U)=k. Put P=π₂(U). The formula for r_free(U)
implies dim_F(P)≥k2: indeed, the first rank is at most k1 and the sum of
the second rank and the minimum term is at most dim_F(P). Uniformity
of the second representation then implies that the K-span W of G(U)
projects onto all of K^k2.

Suppose r_G(U)<k. If E⊆W, projecting onto K^k2 and subtracting vectors
of E shows W=K^k1⊕K^k2. That contradicts its deficient dimension.
Consequently E is not contained in W. Select e∈E\W. A nonzero linear
functional on the quotient (K^k)/W that is nonzero on the class of e
gives a K-hyperplane H containing W but not E. Thus G(U)⊆H∩S. Because
the positive-rank uniform representations are injective on their
F-ground spaces, G is injective there too: its second component determines
the second coordinate and then its first component determines the first.
Also dim_F(U)≥r_free(U)=k, by the general per-subspace attainment result.
Therefore dim_F(H∩S)≥k, contradicting evasiveness.

This proves r_G(U)=k whenever r_free(U)=k. To obtain all ranks with no
unstated extension axiom, fix any F-subspace A. By the per-subspace
attainment result above, over this same K choose an auxiliary block T'
whose represented rank on A equals r_free(A). The corresponding
semilinear map G' has total rank k regardless of T', since the factors
have full row rank. Pick ground vectors in A whose images under G' are
a K-basis of the span of G'(A). Extend these vectors using more ground
vectors to a K-basis of the whole G' image span. Let R be the F-span of
this extended list. Then r_G'(R)=k, so r_free(R)=k by the general upper
bound. The full-rank case already proved gives r_G(R)=k. The extended
list has exactly k vectors, hence its images under G are K-linearly
independent as well. In particular the original vectors from A have
independent G-images, proving r_G(A)≥r_G'(A)=r_free(A). Together with
the upper inequality this gives exact rank equality on every A.

### Necessity (independent verification of the source's known direction)

Suppose G represents the free product and H is a K-hyperplane not
containing E. Set U=G⁻¹(H) on the F-ground space. Its first-coordinate
slice L has dimension a<k1: otherwise uniformity of G1 would make its
image span all of E inside H. If dim_F(U)≥k, its second projection P
has dimension b≥k−a by rank-nullity. In particular b≥k2. The uniform
free-product rank formula is then

    r_free(U)=a+k2+min(k1−a,b−k2)=k,

contradicting r_G(U)≤dim_K(H)=k−1. Hence dim_F(U)≤k−1.

The restriction G:U→S∩H is an F-linear bijection. Over the finite F
with q elements, this is equivalently
|S∩H|=q^{dim_F(U)}≤q^{k−1}. This is exactly the cardinal form of the
weight condition used in the source-facing formal statement:
`EvasiveQSystem` takes the genuine set intersection of the hyperplane
with the image of the matrix, not a proxy or a hypothesis about a
different q-system.

### Formal proof and scope

The Lean modules `EvasiveLinear`, `EvasiveSufficiency`,
`FullRankTest`, `EvasiveEquivalence`, and `EvasiveSource` prove
the hyperplane-extension lemma, projection and slice rank identities,
full-rank test, comparison of arbitrary represented ranks, both
directions of the criterion, and the exact finite-cardinality bridge.
The additional selected theorem is

    QFreeProduct.evasive_uniform_free_product_iff

The source assumes finite extension K and positive ranks strictly below
the ground dimensions. Our theorem also permits equality of each row
rank with its ground dimension, and K arbitrary, hence includes all
source instances. It does not address the smallest possible extension
field in §6(4).

The proof of sufficiency is independent of any unproved geometric
evasive-space equivalence; the source's necessity theorem is credited
and also reproved. Priority checks on 2 December 2026 searched the
exact question, its notation, titles and authors, subsequent q-matroid
papers, and Diderot/AI theorem catalogues. Relevant 2026 work on
transversal closure and uniform direct sums concerns different
operations or narrower classes. We found no earlier solution of either
selected full question, but literature search is not a guarantee of
priority. We claim neither human review nor original-author endorsement.
