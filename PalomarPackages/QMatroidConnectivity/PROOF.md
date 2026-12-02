# A counterexample to Ceria--Jurrius Conjecture 54

Source: Michela Ceria and Relinde Jurrius, *The direct sum of q-matroids*,
Journal of Algebraic Combinatorics 59 (2024), 291--330,
[DOI 10.1007/s10801-023-01283-x](https://doi.org/10.1007/s10801-023-01283-x),
Definitions 1, 3, 6, 50 and Conjecture 54, section 7.3.

Here the conjecture is that the common-circuit relation on one-dimensional
subspaces is an equivalence relation in at least one of a q-matroid and
its dual. Its negation requires a single q-matroid for which both
relations fail. This is not the outside-hyperplane relation in Definition
51 or the separate Conjecture 55.

## Construction and rank axioms

Let E be the four-dimensional vector space over F_2, with standard
coordinate vectors e_0,e_1,e_2,e_3. Put L = <e_0>,
H = <e_0,e_1,e_2>. For all subspaces A define

    g_S(A) = dim(A) - dim(A ∩ S)
    r(A) = min(g_L(A), 1 + g_H(A)).

The construction actually works over every field; the selected Lean
theorem uses F_2 as one concrete counterexample to the universal claim.

We prove the three q-rank axioms, without any assumption on representability.
Both terms are nonnegative, and the first is at most dim A. Each g_S
is monotone since g_S(A) = dim(A+S)-dim S.

For subspaces S≤T the dimension formula implies the mixed inequality

    g_S(A∩B) + g_T(A+B) ≤ g_S(A) + g_T(B).

Indeed (A∩S)∩(B∩T) = (A∩B)∩S, and
(A∩S)+(B∩T) is contained in (A+B)∩T. Applying
the modular dimension identity twice and cancelling yields the claimed
inequality. In the submodularity inequality for r(A),r(B), choose
the term attaining the minimum at each. If both are the L term,
use the mixed inequality with S=T=L. If both are the H term,
use S=T=H and add two. If one is each, interchange A and B as needed
and use S=L,T=H, adding one. In every case r(A∩B)+r(A+B) is bounded
above by the corresponding choice on the left, hence by r(A)+r(B).
This establishes rank axiom R3. Thus r is literally a q-matroid rank
on the full subspace lattice.

## Nontransitivity in the primal

The line L has rank zero. Every two-dimensional C within H not containing
L is a circuit: g_L(C)=2 and 1+g_H(C)=1, so r(C)=1; any proper
A<C has dimension at most one and intersects L trivially, so r(A)=dim A.

Take x=<e_1>, y=<e_2>, z=<e_1+e_0>. Both x+y and y+z
are two-dimensional subspaces of H not containing L, hence circuits.
The two pairs x,y and y,z are related. But x+z contains L and x is not
contained in L. Thus every subspace C containing x and z contains L
as a proper dependent subspace. Such C cannot be a circuit. As x≠z,
they are not related. This proves nontransitivity.

The example P_1 in the original paper, section 7.1, already uses the
same three vectors in its rank-one, dimension-three q-matroid. We
explicitly credit this mechanism: our rank-two construction makes
the obstruction occur in both primal and dual, which is what C54 asks.

## The actual dual and its nontransitivity

Take orthogonality for the standard coordinate dot product. This
nondegenerate symmetric form defines an order-reversing involution on
the full subspace lattice, a permitted choice in the source. In particular
dim A-perp=4-dim A and
(A+B)-perp=A-perp∩B-perp.

The rank of E is 2, so the literal source dual rank is

    r*(A) = dim A + r(A-perp) - 2.

For any S the dimension identity gives

    dim A + g_S(A-perp) = dim(A + S-perp).

Therefore

    r*(A) = min(dim(A+L-perp)-2, dim(A+H-perp)-1)
          = min(g_(H-perp)(A), 1+g_(L-perp)(A)),

as dim H-perp=1 and dim L-perp=3. Both terms prior to subtraction
are at least two; thus natural-number subtraction faithfully represents
the source integer expression for the whole rank. Here H-perp=<e_3>
and L-perp=<e_1,e_2,e_3>. The primal is isomorphic to its dual by
swapping e_0 and e_3; in Lean the equality of the dual rank with the
swapped flag rank is proved directly on all subspaces. This also
proves the dual rank axioms.

Repeat the circuit argument in the dual with x=<e_1>, y=<e_2>,
z'=<e_1+e_3>. The two adjacent joins are dual circuits, whereas
x+z' contains the proper dependent dual loop line <e_3>. Hence the
relation in the dual is also nontransitive. Neither relation is an
equivalence, completing the full disproof.

## Lean and provenance

Selected theorem:
QMatroidConnectivity.ceria_jurrius_conjecture54_false in Solution.lean.
It constructs the rank function on actual Mathlib submodules of F_2^4,
proves both sets of q-rank axioms, and negates Equivalence of each
literal Definition 50 relation. The dual is computed from Mathlib
bilinear-form orthogonality, not assumed. The proof uses no enumeration
of a bounded list of matroids, and resolves the entire universal
conjecture negatively rather than a numerical special case.

Six mathematical modules have passed a fresh strict Lean 4.36.0 replay
against the pinned Mathlib revision. A separately compiled Challenge
contains only Mathlib imports and the exact source-facing definitions.
Raw expression dumps of the selected theorem type and all custom
public definitions and their rank structure constructor/projections
match byte for byte. The selected theorem depends only on propext,
Classical.choice and Quot.sound; the Challenge alone intentionally
contains its statement placeholder. No human peer review or author
endorsement is claimed. Jaime Nistal directed research, and AI
assistance derived and formalized this counterexample.

## Prior-art check (2026-12-02)

The published C54 statement is still present in the original 2024
Journal of Algebraic Combinatorics article. Exact searches for
"Ceria Jurrius" with "Conjecture 54", q-matroid direct-sum
connectivity, dual circuit relation, and later counterexamples found
no earlier disproof of C54. The source P_1 example is explicitly
credited. Conca and Jany et al.'s later work *Intersecting Codes and the
Connectivity of q-Matroids*, arXiv:2602.13107v1, introduces vertical
connectivity rather than settling Definition 50's relation. The
original author's Aug 3, 2026 Matroid Union blog on direct sums
discusses the later direct-sum, cyclic-flat and representability
literature, and does not assert a resolution of C54. Relevant later
works on the decomposition and representability of direct sums
and the correction to alternate circuit axioms do not change the
literal original rank/minimal-dependent-subspace definitions used here.
This literature search is not an absolute guarantee of priority.
No claim concerning C55 or a corrected connectivity definition is made.
