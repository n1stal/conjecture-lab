# An ordered broken-circuit algebra for chain characteristic polynomials

**Scope:** An affirmative answer to the intended, ordinary Hilbert-series
version of Lazzaro–Wakefield–Weiss Problem 4.2 (arXiv:2508.04789v1, §4.2).
The printed formula omits the factor \(\prod_i t_i^r\). We prove the
normalized formula, not an equality of an ordinary Hilbert series with the
printed Laurent expression. Our construction is an ordered commutative
broken-circuit monomial analogue, not an assertion that its degree-one
case is the classical Orlik–Solomon algebra itself.

Let \(M\) be any finite matroid on an ordered ground set, and \(U\) a flat.
Define the normalized polynomial by
\[
P_k(M|U;t_1,\ldots,t_k)=
\sum_{A_1\subseteq\cdots\subseteq A_k\subseteq U}
\prod_i(-1)^{|A_i|+r(A_i)}t_i^{r(A_i)}.
\]
For nonzero variables this is \((-1)^{kr(U)}\prod_i t_i^{r(U)}
\chi^k_{M|U}(-1/t_1,\ldots,-1/t_k)\). The identity follows stagewise by
writing \(r(U)=r(A_i)+(r(U)-r(A_i))\). The sign of the inverse argument
and the prefactor leave precisely \((-1)^{|A_i|+r(A_i)}\).
This relation is independently verified in SourceNormalization.lean.

## Relative broken circuits and last-pair recurrence

For \(L\subseteq U\) write \(\mathcal N(L,U)\) for sets
\(S\subseteq U\setminus L\) such that no \(e\in U\setminus L\) lies
in the closure of \(L\cup S_{>e}\). When \(L\) is a flat these are
the no-broken-circuit sets in the ordered restriction of the contraction.
Deleting the least element of a good set and using the closure criterion
shows \(r(L\cup S)=r(L)+|S|\). If \(L\) is not a flat but \(U\) is,
there are no good sets: some \(e\in\operatorname{cl}(L)\setminus L\)
lies in \(U\). In the alternating weighted sum over all S, cancel each
bad set by toggling the largest e in its active set. The ranks do not
change, since e is already in the closure of L with the larger elements
of S; the parity changes; all active tests at or above e remain the same.
Thus only good sets remain. For k=1 this yields the weighted NBC
expansion. For k+2 re-index the final pair L⊆B⊆U using B=L∪S.
Factor the first k chain entries, cancel the final S-sum, and simplify
the ranks and signs. The exact recurrence is
\[
P_{k+2}(M|U;\boldsymbol t,p,q)=
\sum_{L\subseteq U\;\mathrm{flat}}
(pq)^{r(L)}P_k(M|L;\boldsymbol t)
\sum_{S\in\mathcal N(L,U)}q^{|S|}.
\]
The empty polynomial P_0=1. The files RelativeNBC, NBCCancel and NormPair
verify these statements for actual mathlib matroids.

## State multiplication and associativity

For k=2m or 2m+1 use a finite set of states consisting of an increasing
flag of flats \(F_0\subseteq\cdots\subseteq F_m=U\), decorations
\(D_i\in\mathcal N(F_i,F_{i+1})\), and a base decoration B which is
empty in the even case and is in \(\mathcal N(\varnothing,F_0)\) in
the odd case. The multidegree of pair i is
\((r(F_i),r(F_i)+|D_i|)\); the base degree is \(|B|\).

The nonzero product of two states, if allowed, is pointwise flat join
(closure of union) and pointwise union of decorations and base. It is
allowed exactly when the merged state is valid, all nontop ranks add,
and corresponding decorations and bases are disjoint. Otherwise the
product is zero. It is symmetric.

To prove associativity, suppose a three-factor left-associated product is
nonzero. Flat joins are associative; rank additivity for the two left
steps and subadditivity show rank additivity for the other grouping and
its two steps. Pairwise disjointness also follows. The only issue is the
NBC condition for the other intermediate product. Use the following
backward lemma. For nested flats L⊆L', U⊆U', if S is good relative to
(L',U'), and S⊆U\setminus L, then S is good relative to (L,U). An active e
outside L' would contradict closure monotonicity. If an active e is in
L'\setminus L, then for the tail T=S_{>e}, it is in cl(L∪T), while
e∉cl(L)=L. Submodularity applied to L' and L∪T∪{e}, together with the
relative independence of T over L', yields the contradictory inequality
r(L)+1+r(L')+|T|≤r(L)+|T|+r(L'). For the actual intermediate decoration,
use the corresponding subset of the final decoration; the good condition
is inherited by subsets. Disjointness from the intermediate lower flat
follows since that flat is contained in the final lower flat. This
proves validity of the other grouping, and conversely by symmetry.
A product with any invalid intermediate state is therefore consistently
zero. The unit is the flag with all nontop entries cl(∅), top U, and
empty decorations; in the odd loopful case no states exist and the
resulting algebra is the zero algebra. StateModel, StateProduct and
StateUnit verify the full monoid-with-zero structure.

## Actual commutative algebra and Hilbert polynomial

Form the genuine reduced commutative monoid algebra over ℚ: take the
usual monoid algebra on states and an absorbing zero, and quotient by
the span ideal of the absorbing-zero basis vector. ReducedMonoid proves
the ideal equals the span of that vector and proves that the remaining
monomials are a module basis, including exact multiplication, so the
quotient is not merely a vector-space dimension prescription.

For each multidegree the corresponding submodule is spanned by the
states of that degree. Grade additivity of every allowed product and
degree zero of the unit show the homogeneous multiplication conditions.
The basis partitions by degree, so the grading is an internal direct
sum, each summand has dimension its finite state count, and all but
finitely many summands vanish. The even case's unused base coordinate
always vanishes, so deleting it gives the ordinary grading by k variables.

Separate the last nontop flat L and its last decoration. States are
bijective to a smaller state at L together with a good decoration from
L to U. The weighted state count therefore satisfies exactly the
last-pair recurrence above, with the NBC base case in odd length and
the constant base case in even length. Induction proves that the
literal Hilbert series equals P_k. The proof is verified as equality of
actual multivariate polynomials over ℤ (not merely equality at 1).
The selected statement is existential over genuine CommRing and Algebra
instances and the internal graded submodules, independently of the
particular presentation. The construction uses a fixed linear order;
the polynomial does not depend on it.

At k=1, the states are the ordered NBC sets; multiplication is union
when disjoint and still NBC, and zero otherwise. This is the familiar
squarefree broken-circuit monomial analogue, not the exterior
Orlik–Solomon product. The problem allows an associated multigraded
algebra, possibly generalizing OS, and does not demand that additional
stronger property.
