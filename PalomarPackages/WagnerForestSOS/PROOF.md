# A counterexample to Wagner's prescribed forest-Rayleigh sum of squares

**Theorem.** The sign-constrained identity of Wagner, as stated in
Alejandro Erickson, *Sums of squares and negative correlation for spanning
forests of series parallel graphs*, Australasian Journal of Combinatorics 52
(2012), 75–87, Definition 1.2 and Conjecture 1.3, Equation (1.3), is false.
A counterexample is the eight-vertex Möbius ladder with one marked rim edge
and one disjoint antipodal edge. The proof is an exact coefficient
obstruction modulo eight, not a numerical approximation or a search for
one unsuccessful sign assignment.

The result concerns the specified form with signs c(S,C) in {−1,+1}.
It does **not** settle whether forest Rayleigh differences admit arbitrary
positive SOS expressions, nor whether graphs are I-Rayleigh (Conjecture
1.1). In particular the weighted and unweighted negative-edge-correlation
problems remain outside the conclusion.

## 1. Graph and exact formulas

Use vertices 0,…,7, with the following ordered edge list, indexed from 0:

| index | endpoint pair |
|---:|:---|
| 0 | (0, 3) |
| 1 | (0, 6) |
| 2 | (1, 3) |
| 3 | (1, 5) |
| 4 | (1, 7) |
| 5 | (2, 3) |
| 6 | (2, 4) |
| 7 | (2, 7) |
| 8 | (4, 5) |
| 9 | (5, 6) |
| 10 | (6, 7) |
| 11 | (0, 4) |

The marked edges are e=10 and f=11. Relabeling the vertices by
(0,2,5,1,4,3,7,6) sends this graph to the cycle 0–1–…–7–0
plus edges joining antipodal vertices. The marked edges become the rim
edge 6–7 and the antipodal edge 0–4. The graph has no loops or parallel
edges. All statements about this graph, including the isomorphism,
are checked in Lean.

Represent an edge subset by the nonnegative integer whose binary
digits are its membership indicators; e=1024 and f=2048 in this
encoding. Denote the other ten edges by U. If Z is the sum of the
monomials of all acyclic edge subsets, write Z_T for the sum of y^A over
A⊆U such that A∪T is a forest. Expanding in the two marked variables gives
Z = Z_∅ + y_e Z_{e} + y_f Z_{f} + y_e y_f Z_{ef}, where subscripts in
this display denote the defined restrictions, not derivatives.
The Rayleigh difference in the source (derivatives) is therefore

    Δ = Z_{e} Z_{f} − Z_∅ Z_{ef}.

Let O,D⊆U be disjoint. Define L(O,D) to be its coefficient at the
monomial with degree one on O, degree two on D, degree zero otherwise.
Writing F(A)=1 if A is a forest and 0 otherwise, multiplication gives

    L(O,D) = Σ_{a⊆O} [
       F(a∪D∪{e}) F((O∖a)∪D∪{f})
       − F(a∪D) F((O∖a)∪D∪{e,f}) ].

For the prescribed SOS expression, call A⊆U valid if A is acyclic,
A∪{e,f} contains precisely one simple cycle C(A), and that cycle
contains both marked edges. A valid A contributes to the inner polynomial
for S exactly when S⊆C(A)∖{e,f}; the source's definition requires
uniqueness among **all** cycles in A∪{e,f}, not just cycles containing S.
If A,B are two valid sets, their term from the square at S has
exponent 1_S+1_{A∖S}+1_{B∖S}. Thus to compute the coefficient at (O,D),
we take precisely those ordered pairs of valid A,B for which

    A∪B = O∪D,  D⊆A∩B,
    S = (A∩B)∖D ⊆ C(A)∩C(B).

For each such pair, add c(S,C(A))c(S,C(B)).
These formulas are direct consequences of the original polynomials, and
their full generic forms (including the derivative formula and the
literal S- and A-families) are proved in the Lean modules
WagnerPoly, WagnerCoeff, WagnerSOSCoeff, WagnerPairCoeff,
WagnerDerivative and WagnerSourceSets.

## 2. Exact cycle and coefficient certificate

The complete simple-cycle list in binary edge-subset notation is

    180, 364, 472, 527, 699, 867, 983, 1047, 1187, 1403,
    1487, 1560, 1708, 1908, 1984, 2145, 2261, 2317, 2489,
    2670, 2778, 2818, 3190, 3266, 3354, 3502, 3789, 3861, 4001.

There are 29 simple cycles and 76 valid subsets A of U. The cycle list
is checked against the actual graph definition: a nonempty connected
two-regular edge subgraph. Because the graph is cubic, every even
subgraph has each vertex degree 0 or 2. The seven tree-edge bits are
determined by the five chord bits using the mod-two degree equations.
All 32 possibilities are checked: zero and two disconnected cases are
excluded, and the remaining 29 are connected two-regular. This provides
a complete certificate, not only a list of known cycles.
Forests and unique-cycle conditions are then checked by containment in
this list. Exact finite enumeration of valid sets and each polynomial
coefficient is performed in Lean; all computations use the kernel
(no external SAT certificate or floating-point arithmetic).

Here is the resulting 17-row certificate. O,D are binary masks,
L=L(O,D), and each listed triple (S,C,C') occurs with multiplicity m
in the half of the ordered pairs with C<C'. Its contribution to the
coefficient on the right is 2m c(S,C)c(S,C'). All 17 rows have zero
same-cycle terms. The other half consists exactly of swapped pairs,
which have equal sign product.

| O | D | L | half triples (S,C,C') × multiplicity |
|---:|---:|---:|:---|
| 12 | 370 | 2 | (0,3190,3354) |
| 20 | 426 | 2 | (0,3354,3502) |
| 22 | 424 | 2 | (2,3354,3502) |
| 30 | 352 | 2 | (18,3190,3354) |
| 67 | 652 | 2 | (64,3266,3789) |
| 68 | 426 | 2 | (0,3266,3502) |
| 70 | 424 | 2 | (2,3266,3502) |
| 198 | 48 | 2 | (66,3190,3266) |
| 198 | 296 | 2 | (130,3266,3502) |
| 255 | 512 | 6 | (66,3190,3266), (68,3190,3789), (192,3266,3789) |
| 291 | 596 | -2 | (0,3190,3861) |
| 311 | 576 | -2 | (20,3190,3861) |
| 795 | 4 | -2 | (272,3354,3861) |
| 807 | 136 | -2 | (288,3502,4001) |
| 831 | 128 | -6 | (256,3354,4001)×2, (260,3502,3861), (288,3502,4001), (272,3354,3861) |
| 859 | 132 | 0 | (0,3266,3861), (2,3266,3354), (8,3354,3789), (64,3266,3789) |
| 1023 | 0 | -2 | (32,3190,4001)×2, (20,3190,3861), (0,3266,3861)×2, (128,3266,4001)×4, (2,3266,3354)×4, (8,3354,3789), (256,3354,4001)×2, (66,3190,3266)×2, (68,3190,3789), (272,3354,3861)×2, (18,3190,3354), (130,3266,3502), (260,3502,3861), (192,3266,3789) |

The table can be reproduced by the following short integer algorithm
(where |, &, ^ are bitwise union, intersection, and symmetric difference):

    forest(a) := no cycle z has (a & z) = z.
    valid := []
    for a = 0,...,1023:
        R := cycles z with ((a | 3072) & z) = z
        if forest(a) and R = [z] and (z & 3072) = 3072:
            append (a,z) to valid
    for each displayed (O,D):
        compute L by the formula above over submasks a of O
        for (a,c),(b,k) in valid × valid:
            if (a | b) = (O | D) and (D & a & b) = D:
                S := (a & b) ^ D
                if (S & c) = S and (S & k) = S:
                    record (S,c,k)

The row data are independently checked in CertRow0–CertRow16.
The verified list of valid masks is CertificateData; MaskSubsets,
MaskBridge, FastWitness, WitnessCoeffs, PairWitness and PairBridge
prove that the efficient executable enumeration exactly evaluates the
specified finite sums. The separately written scripts
independent_m8_audit.py and independent_audit.py also enumerate the
graph and expand the polynomial products independently.

## 3. Contradiction for every sign choice

The sum of the left-hand coefficients in the table is 8. Each triple
in the half-table records a pair of sign keys (S,C),(S,C'). The total
number of half-table triples, counting multiplicities, is 50.
Every sign key occurs an even number of times among these 100 endpoints;
this assertion is checked by exact list permutation against a doubled
endpoint list in WitnessFinal.

Write a sign c=1−2b, where b is 0 or 1. For a half-table triple,
the corresponding two ordered terms satisfy

    2(1−2b)(1−2b') ≡ 2−4b−4b' (mod 8).

Because every sign key occurs an even number of times, all correction
terms vanish upon summation modulo eight. Hence **independently of every
sign choice** the sum of the 17 right-hand coefficients is congruent
to 2·50=100≡4 (mod 8). The sum of the matching left-hand coefficients
is 8≡0 (mod 8). This is impossible.

This modular argument is proved generically in SignParity and
specialized in WitnessFinal; Solution uses the actual graph and the
literal source derivative and S-set/A-set polynomials. The selected
theorem is Wagner.wagner_2012_conjecture13_false. Its axiom audit reports
only propext, Classical.choice and Quot.sound.

## 4. Existing literature and scope

The exact statement is credited to David G. Wagner (private communication),
as published by Erickson:
https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p075.pdf (pp.76–77).
The paper reports a private verification for the cube and eight-vertex
Möbius ladder. Erickson's 2008 thesis, *Negative Correlation Properties
for Matroids* (Conjecture 5.2.6), likewise reports that graph as verified.
The explicit parity certificate above contradicts that reported
verification for the literal published sign-constrained form, with the
precise source definitions; this warrants special scrutiny.
Three separate exact enumerators reproduce the obstruction; the final
Lean theorem checks the original graph and polynomial identity.
We do not infer what computation the private communication performed.

Çiçeksiz and Ravichandran,
*Negative Correlations for Forests and the
$q<1$ Random Cluster Model*, arXiv:2610.00549v1 (September 2026),
https://arxiv.org/abs/2610.00549, continue to discuss the broader SOS
question. Their version does not require the sparse, sign-constrained
structure of Equation (1.3). Our result therefore neither contradicts
their broader conjecture nor decides it.
Searches in the published literature, current preprints, mathematical
formalization catalogues, and AI theorem-discovery projects located no
previous disproof of this exact form. This is an evidence-based novelty
check, not a claim of exhaustive literature review or referee approval.

Jaime Nistal directed the research. AI-assisted agents performed the
search, mathematical reasoning, Lean verification, and independent
audits. No human peer review or author endorsement is claimed.
