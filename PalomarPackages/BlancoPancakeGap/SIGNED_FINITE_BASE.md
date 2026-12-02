# Exact finite signed-sector base

This document describes the finite calculation used in the signed multicharge
spectral-gap induction. It is part of the proof machinery, not a standalone
claim of the full spectral conjecture.

Let \(p\) assign labels to positions, and let \(R_k\) reverse the first
\(k+1\) positions. For a charge vector \(r\in(\mathbb Z/2)^n\) define
\[
L_r(p,z)=\sum_{k=0}^{n-1}
 \left(\mathbf 1_{p=z}
 - \mathbf 1_{z=R_kp}
 (-1)^{\sum_{\ell:p(\ell)\le k}r_\ell}\right).
\]
We prove \(L_r-I\) is positive semidefinite over the complex numbers when
\(n\le5\) and \(r\) has at least two nonzero coordinates. This is exactly
\(\operatorname{posNorm}(u)\le\operatorname{posEnergy}(r,u)\) for every \(u\),
using the definitions in the main proof.

## Reduction to canonical charges

A permutation of the labels reindexes the permutations \(p\) by composition.
The prefix charge sum is invariant under this simultaneous relabeling. Extend
an arbitrary equivalence of the charged-label subsets to a full label
permutation; therefore one can assume the first \(q\) labels are charged,
where \(q\) is the number of nonzero coordinates. The typed finite permutation
table is checked bijective and the integer entries are proved equal to the
actual complex sector matrix shifted by \(I\). See `SignedFiniteBase.lean`,
`SignedTables.lean`, and `SignedFiniteFast.lean`.

## Exact integer Gram certificates

For \(2\le n\le4\) and \(2\le q\le n\) we use a rational LDL factorization of
the shifted signed integer matrix. Each rational rank-one vector is replaced
by a primitive integral vector, and the positive rational coefficients are
put over a common strictly positive integer denominator \(D\). This gives
\[
D(L_r-I)=\sum_s w_s g_s g_s^{\mathsf T},\qquad
D>0,\quad w_s\in\mathbb Z_{\ge0},\quad g_s\in\mathbb Z^{n!}.
\]
The Lean proof checks the identity, dimensions, and nonnegativity exactly.
The Python generator produces candidate data but is not used as an oracle.
A zero pivot is permitted only when the final exact Gram identity still
holds; this handles singular sectors without any numerical tolerance.

## Four Fourier blocks for five labels

For \(n=5\), choose two commuting disjoint transpositions of labels,
both preserving the canonical charge: swap \((0,1)\) and \((2,3)\) for
\(q=2,4,5\), or \((0,1)\) and \((3,4)\) for \(q=3\). Their Klein four group
acts freely on the 120 permutations, producing 30 orbits. We index
each permutation by \((i,g)\) with \(i\in\{0,\ldots,29\}\) and \(g\in C_2^2\).
The orbit table, its actual relabeling law, and charge preservation are
independently kernel checked.

The shifted matrix commutes with the simultaneous action of this group:
\[
A_{(i,g),(j,h)}=A_{(i,0),(j,g\oplus h)}=:C_{ij}(g\oplus h).
\]
For the four characters \(\chi_b(g)\in\{\pm1\}\), define the 30-by-30
matrices \(B_b(i,j)=\sum_g\chi_b(g)C_{ij}(g)\). Orthogonality of the four
characters gives the exact entry reconstruction
\[
4 A=\sum_b T_b^* B_b T_b,
\]
where \(T_b(i,(j,g))=\mathbf 1_{i=j}\chi_b(g)\). For the required cases \(q=2,3\) and each of the four characters, the exact integral Gram witness proves \(B_b\succeq0\). The reconstruction then proves \(A\succeq0\). There are only eight necessary 30-by-30 block certificates, rather than two 120-by-120 factorization checks. The four additional q=4 blocks were also strictly verified independently but are redundant; the q=5 block candidates were generated but are not needed or claimed as verified.

The quotient matrix is computed using just the five signed transitions out
of each representative, with the quotient destination and group offset
checked against the actual prefix reversal. A five-update list constructor
is proved equal to the intended scaled matrix row; this allows exact
row-level checks even for large integer denominators. The signs, orbits,
matrix identities, and every factorization equation are verified by
the Lean kernel, not by `native_decide`.

## Four or more charged labels

For n=5 and q≥4, every nonempty bond fiber contains at most two distinct
labels in its prescribed bond. At least two charged labels are therefore
outside the bond. The existing good-bond Fourier restriction theorem
applies the checked four-label inequality to these two retained charge
coordinates. Every fiber satisfies fiberNorm ≤ fiberEnergy. Summing over
all bonds gives (n+1) times the original norm at most n times its energy
(here n=4), hence the desired lower bound. The proof is formalized as
`Pancake.four_charge_gap_step` and applies in arbitrary n whenever the
smaller signed-sector bound is known. This bypasses any need for further
five-label matrix certificates.

The finite-base theorem is `Pancake.many_gap_base`. Each certificate and
the final theorem uses only the standard Lean mathematical axioms
`propext`, `Classical.choice`, and `Quot.sound`.
