# The prescribed cycle-dependent forest-Rayleigh SOS form fails even with arbitrary coefficients

**Theorem.** Wagner's combinatorial sum-of-squares conjecture, as printed
in Erickson (2012), Definition 1.2, Conjecture 1.3 and Equation (1.3), is
false on the eight-vertex Möbius ladder. In fact the obstruction is much
stronger than failure of the signs ±1: no choice of coefficients at all,
even an arbitrary coefficient for each ordered triple (S,C,C') of a
set S and two permitted unique cycles, can satisfy the prescribed
polynomial expansion.

Consequently the proposed identity cannot hold even if each inner square
is replaced by arbitrarily many squares of polynomials with arbitrary real
coefficients dependent only on S and the unique cycle C of the contributing
forest A. The argument is a linear identity of fourteen coefficients, so
holds over every characteristic-zero commutative ring. It is not an
obstruction to **unrestricted** SOS decompositions, which may permit
different supports or dependence on individual forests A rather than only
their cycles. The I-Rayleigh/negative edge-correlation conjecture also
remains unaddressed by this theorem.

This strengthens the companion 17-coefficient parity obstruction in
PARITY-PROOF.md, and corrects the published p77 reference to a private
verification for this very graph. We do not infer what computation was
performed in the private communication.

## 1. Original graph, cycle families and coefficient identity

Vertices 0,…,7 and ordered edge list:

| index | endpoints |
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

Mark e=10 and f=11. Relabeling vertices by (0,2,5,1,4,3,7,6) gives
the eight-cycle plus antipodal edges. The marks become the rim 6–7
and antipode 0–4. Edge sets are encoded as binary masks throughout,
so the unmarked edge set U has mask 1023 and the two marks have masks
1024 and 2048.

Let Z be the multivariate forest polynomial. As in the original paper,
Δ = (∂e Z)(∂f Z)−Z∂e∂f Z. Let F(A) be the forest indicator.
For disjoint O,D⊆U, use the coefficient with exponents one on O,
two on D and zero elsewhere. Its value on Δ is

    L(O,D) = Σ_{a⊆O} [
       F(a∪D∪{e}) F((O∖a)∪D∪{f})
       − F(a∪D) F((O∖a)∪D∪{e,f}) ].

This follows from direct expansion of Z in the two marked variables.

Let A be valid when A⊆U is a forest and A∪{e,f} has exactly one
simple cycle C(A), containing e and f. For S⊆C(A)∖{e,f}, A is an
A-set for S in Definition 1.2, which requires that A∪{e,f} have no
other cycle. Define the generalized pair polynomial

    G_g = Σ_S Σ_{A,B∈A(S)} g(S,C(A),C(B)) y^{S+(A∖S)+(B∖S)},

with no restrictions at all on g. The original right-hand side of
Eq.(1.3) is a special case g(S,C,C')=c(S,C)c(S,C').
Any finite sum of similarly supported squares is also a special case,
using the sum of those products. We prove Δ≠G_g for all g.

Its coefficient at (O,D) is obtained by the following finite sum:
for all **ordered** pairs (A,B) of valid sets, retain exactly those with

    A∪B=O∪D, D⊆A∩B, S=(A∩B)∖D ⊆ C(A)∩C(B),

and add g(S,C(A),C(B)). The exponent formula directly implies this
criterion: on S the exponent is one, on other common edges two,
and on remaining union edges one. The Lean module GeneralPairPoly
proves this generic coefficient formula, not just the displayed
finite cases.

## 2. Fourteen exact rows

For completeness the full list of simple cycles (binary masks) is

    180, 364, 472, 527, 699, 867, 983, 1047, 1187, 1403,
    1487, 1560, 1708, 1908, 1984, 2145, 2261, 2317, 2489,
    2670, 2778, 2818, 3190, 3266, 3354, 3502, 3789, 3861, 4001.

Every simple cycle is checked against the actual connected two-regular
edge-set definition. The graph is cubic; its seven spanning-tree edge
bits are determined by the five chord bits via the vertex parity
equations. Among the 32 possible even masks, zero and the two
disconnected nonempty masks are excluded, leaving exactly 29 cycles.
There are 76 valid sets A. The finite classifier and all row enumerations
are verified in Lean as detailed in PARITY-PROOF.md.

Below, m denotes the integer multiplier of a row and L denotes the
exact coefficient of Δ. The last column lists (S,C,C') in the half
of the ordered pairs with C<C', with multiplicities. The other half
is exactly its reversal; there are no equal-cycle terms in these rows.
Importantly, **no symmetry of g is required**: each ordered triple's
multiplicity cancels individually after applying the row multipliers.

| multiplier m | O | D | L | half triples with multiplicities |
|---:|---:|---:|---:|:---|
| -1 | 30 | 352 | 2 | (18,3190,3354) |
| 1 | 67 | 652 | 2 | (64,3266,3789) |
| -3 | 74 | 400 | 2 | (2,3266,3354) |
| -1 | 198 | 48 | 2 | (66,3190,3266) |
| -1 | 198 | 296 | 2 | (130,3266,3502) |
| -1 | 255 | 512 | 6 | (66,3190,3266), (68,3190,3789), (192,3266,3789) |
| -1 | 311 | 576 | -2 | (20,3190,3861) |
| 3 | 323 | 660 | -2 | (0,3266,3861) |
| -2 | 511 | 512 | -6 | (0,3266,3861)×2, (32,3190,4001), (128,3266,4001)×2 |
| -1 | 795 | 4 | -2 | (272,3354,3861) |
| 1 | 807 | 136 | -2 | (288,3502,4001) |
| -1 | 831 | 128 | -6 | (256,3354,4001)×2, (260,3502,3861), (272,3354,3861), (288,3502,4001) |
| -1 | 859 | 132 | 0 | (0,3266,3861), (2,3266,3354), (8,3354,3789), (64,3266,3789) |
| 1 | 1023 | 0 | -2 | (0,3266,3861)×2, (2,3266,3354)×4, (8,3354,3789), (18,3190,3354), (20,3190,3861), (32,3190,4001)×2, (66,3190,3266)×2, (68,3190,3789), (128,3266,4001)×4, (130,3266,3502), (192,3266,3789), (256,3354,4001)×2, (260,3502,3861), (272,3354,3861)×2 |

The summation of the fourteen rows with their indicated multipliers
annihilates every formal variable g(S,C,C'). This is an exact finite
linear relation: the positive-multiplier list of ordered triples
is a permutation of the negative-multiplier list, counted with
absolute multiplicity. This permutation identity is verified with
kernel reduction in LinearCertData.lean. The left-hand coefficients,
however, have positive-multiplier sum −8 and negative-multiplier
sum −4. Thus equality would force −8=−4 in the coefficient ring.
In characteristic zero this is impossible.

This proves Δ≠G_g for every g, and in particular excludes any
finite number of cycle-dependent squares with arbitrary real coefficients.
No use was made of symmetry, positive semidefiniteness, a diagonal norm
constraint, signs, or a rank restriction.

## 3. Reproducibility and exact source faithfulness

The coefficient enumeration is reproducible by the following integer
routine (|, &, ^ denote bitwise union, intersection, and symmetric
difference).

    forest(a) := not any(c & a = c for c in cycles)
    valid := []
    for a in 0,...,1023:
        R := [c in cycles : c & (a | 3072) = c]
        if forest(a) and R = [c] and c & 3072 = 3072:
            append (a,c) to valid
    for each row (m,O,D,L):
        verify L by the displayed sum over submasks a⊆O
        for (a,c),(b,d) in valid × valid:
            if a | b = O | D and D & a & b = D:
                S := (a & b) ^ D
                if S & c = S and S & d = S:
                    add multiplier m to count[S,c,d]
    verify every count is zero
    verify sum(m L) = -4

The original 17-row certificate, all graph data, and both independent
integer enumerators are included unchanged. The stronger 14-row
certificate uses eleven of those verified rows and three newly checked
rows. All selected theorems check the actual definitions, with no
unverified graph oracle, no SAT solver assumption, no native_decide,
and no approximation. The final Lean modules are:

- GeneralPairPoly and GeneralPairFast: arbitrary pair coefficients and
  exact correspondence with the sparse finite ordered-pair enumeration.
- LinearCertRow2, LinearCertRow7, LinearCertRow8, LinearCertData:
  new coefficient identities and the exact cancellation permutation.
- GeneralLinear: the contradiction for every cycle-pair function over
  any characteristic-zero ring.
- GeneralPairSOS and GeneralSolution: expansion of any finite sum of
  squares, literal original S/A families and actual derivative polynomial
  over the coefficient ring.

The selected theorems are
Wagner.wagner_2012_conjecture13_false (original exact disproof),
Wagner.mobius_no_arbitrary_cycle_pair_weights (stronger),
and Wagner.mobius_no_repeated_cycle_sos (arbitrary literal repeated
squares). All use only the standard Lean axioms.

Original source: Alejandro Erickson, *Sums of squares and negative
correlation for spanning forests of series parallel graphs*,
Australas. J. Combin. 52 (2012), 75–87,
https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p075.pdf.
Credits and source distinction are preserved in PRIOR-AUDIT.md
and the companion parity proof. In particular the recent broad
SOS formulation in Çiçeksiz–Ravichandran arXiv:2610.00549v1
remains outside the claim.

Jaime Nistal directed the research; AI-assisted agents developed the
proof and verified it in Lean. No author endorsement or human peer review
is claimed.
