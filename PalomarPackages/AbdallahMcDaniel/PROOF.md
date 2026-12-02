# A primitive-space obstruction to Abdallah–McDaniel Conjecture 1.2(4)

**Scope.** This corrects only the complex Hodge–Riemann assertion in the
published Conjecture 1.2(4) of Nancy Abdallah and Chris McDaniel,
*Lattice Paths, Lefschetz Properties, and Almkvist’s Conjecture in Two
Variables*, Algebraic Combinatorics 8 (2025), 295–317,
[DOI 10.5802/alco.414](https://doi.org/10.5802/alco.414),
[arXiv:2404.05098v2](https://arxiv.org/html/2404.05098v2).
This is a straightforward obstruction to the authors' stated extension
beyond two variables, not a resolution of Almkvist unimodality or any
SLP/HLP conjecture.

## Exact source statement and its obstruction

For positive integers m,n the graded rational algebra in the source is
A(m,n) = Q[x₁,…,xₙ]^Sₙ / (e₁(x^m),…,eₙ(x^m)). Its socle degree is
d=(m−1)n(n+1)/2. Its primitive subspace for a linear form ℓ is

Pᵢ,ℓ = ker(ℓ^(d−2i+1): Aᵢ → A_(d−i+1)),  0≤i≤⌊d/2⌋.

The source's special *complex* HRR convention (§2.2) requires each odd
primitive space to vanish and the even primitive forms to have signs
(−1)^(i/2). The claimed condition for all even m fails for every even
m≥2 and n≥3.

Indeed the Hilbert-series formula (1.2), already established in the
source, is

H(t)=∏_(j=1)^n (1+t^j+⋯+t^((m−1)j)).

Writing hₖ for its coefficient, the possible monomials of weight 2
correspond to the partitions 2 and, when m≥4, 1+1. Those of weight 3
correspond to 3, 2+1 and, when m≥4, 1+1+1. Therefore h₃=h₂+1.
The involution on bounded exponent tuples α↦(m−1)−α yields
h_(d−2)=h₂. Since d≥6, for every ℓ the map defining P₃,ℓ has domain
dimension h₃ and codomain dimension h_(d−2), one less. Its kernel
is nonzero, contradicting complex HRR.

The source's Theorem B already gives complex HRR for n=2 and even m.
For n=1 the algebra Q[x]/(x^m) with its standard orientation satisfies
this convention directly: all primitive spaces beyond degree zero
vanish. Thus, among the positive even values of m, the conjectured
property holds exactly in the one- and two-variable cases. The
infinite-family negative argument uses the source's established
Hilbert formula; its coefficient computation, symmetry and rank
obstruction are independently verified in HilbertObstruction.lean,
rather than an independent formalization of the entire Hilbert
formula for arbitrary m,n.

## Unconditional actual-algebra counterexample

The main Lean theorem does not require that formula or any assumption
about dimensions of general A(m,n). Take m=2, n=3, and let a=e₁,
b=e₂, c=e₃. The fundamental theorem of symmetric polynomials identifies
the invariant ring with Q[a,b,c], where degrees are 1,2,3. The three
source ideal generators are precisely
a²−2b, b²−2ac, c². This follows by expanding the elementary symmetric
functions in x₁²,x₂²,x₃².

In the actual quotient let w=ab−4c. Then w belongs to degree 3, and
a w=a²b−4ac=2b²−4ac=0. It is not zero: the homomorphism to the
dual-number algebra Q[ε]/(ε²) sending a,b to 0 and c to ε respects
the three defining relations, and sends w to −4ε≠0.

Every ℓ in the linear grade is a rational multiple of a, since
a homogeneous symmetric polynomial of ordinary degree one is a scalar
multiple of x₁+x₂+x₃. Thus ℓw=0 for every ℓ.

For completeness, the relations reduce all monomials to the span of
the eight squarefree elementary monomials: replace a² by 2b, b² by
2ac, and c² by zero. Both nonzero replacements decrease the positive
integer cost 3α+4β+3γ on a^α b^β c^γ and preserve its weighted degree.
Hence all grades above 6 vanish, and grade 6 is spanned by abc.

To see that abc does not vanish, define a rational linear functional
on weighted polynomials in a,b,c by the coefficient expression
L(f)=16 f_(6,0,0)+8 f_(4,1,0)+4 f_(2,2,0)+2 f_(0,3,0)
+2 f_(3,0,1)+f_(1,1,1).
For each defining relation, L applied to its product with a monomial
is zero: by weight considerations only weight 4 multipliers for
a²−2b, weight 2 multipliers for b²−2ac, and weight 0 multipliers
for c² need consideration. Their coefficients cancel. Consequently
L annihilates the whole ideal, and L(abc)=1, proving abc≠0. The top
degree is exactly 6 and its orientation to Q can send abc to 1.
The ordinary graded decomposition exists because the ideal generators
are homogeneous; its degree pieces are those inherited from the
ambient symmetric polynomials.

The complementary-degree pairings are nondegenerate as well:
degrees 0,1,2,4,5,6 are spanned by 1,a,b,ac,bc,abc respectively
and paired complements multiply to abc. Degree 3 is spanned by
ab,c. Their cross-product is abc, whereas c²=0. A nonzero element
r ab+s c pairs nontrivially with c if r≠0, and with ab otherwise.
This also establishes the required Artinian Gorenstein pairing
without depending on a presumed orientation.

Now the actual P₃,ℓ is the kernel of multiplication by ℓ from degree
3 to degree 4, and contains w≠0 for every ℓ. This is the contradiction
to the literal complex HRR condition. It rules out all possible
linear forms and orientations on the actual A(2,3), hence disproves
the unrestricted universal clause.

## Verification and scope

The standalone comparator theorem is
`AbdallahMcDaniel.complex_HRR_counterexample`. It is not a surrogate
rank assertion or a bounded search. The public comparator uses the
literal predicate LiteralGrade, defining membership in the grade
as an existential homogeneous symmetric lift, and LiteralPrimitive,
its conjunction with the actual multiplication kernel. The full
predicate LiteralComplexHRR states both odd vanishing and even
signed positivity. It quantifies over arbitrary rational-valued
functions on the actual quotient; this includes extensions of every
valid top-grade orientation, so its disproof is stronger. Every
primitive pairing product lies in the top grade by homogeneous
multiplication, and any top-grade orientation can be extended to a
function on the whole quotient (e.g. zero elsewhere). The original
submodule formalization and actual source orientation are also
proved internally. The source grading is the image
of homogeneous symmetric polynomials under the quotient map. All
three ideal generators have been verified equal to the actual
elementary symmetric functions of the squares in the ambient
polynomial ring. The proof uses only standard Lean axioms.
See verification.md for exact dependencies.

The algebra A(2,3) is known to satisfy ordinary HRR and SLP
(the source discusses these facts for m=2). Ordinary HRR does not
require odd primitive spaces to vanish. The present argument does
not contradict those facts. It also does not refute the paper's
two-variable results. A natural reading is that the authors'
unrestricted extension of the special complex convention omitted a
necessary restriction on n; this brief correction establishes no
new SLP result.

A search for a corrigendum or published prior correction of this
exact clause, including the current arXiv author version, DOI record,
and exact title and authors with terms for correction/Conjecture
1.2(4), located none at the time of preparation. The published
statement was checked, not just an early preprint. This does not
exclude unpublished observations, and no author endorsement or
human peer review is claimed. The existing Hilbert product and
two-variable theorem are credited to their source.

Research directed by Jaime Nistal, with AI-assisted research and
formalization. The result is an elementary, source-specific
correction, not a major breakthrough.
