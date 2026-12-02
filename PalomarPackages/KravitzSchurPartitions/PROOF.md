# Schur-positive partitions are precisely hooks

## Statement and scope

In Noah Kravitz, *e-Positive Partitions for Chromatic Symmetric Functions*
(Annals of Combinatorics, September 21, 2026;
[arXiv:2606.10176](https://arxiv.org/abs/2606.10176),
[DOI:10.1007/s00026-026-00855-5](https://doi.org/10.1007/s00026-026-00855-5)),
Section 1.2 explicitly leaves open which non-hook partitions can have a
negative Schur coefficient of a graph's chromatic symmetric function.
Its elementary-basis classification is already proved there. The hook
Schur coefficients are known to be nonnegative for every graph by
Ryan Kaliszewski, *Hook coefficients of chromatic functions*
([arXiv:1404.7531](https://arxiv.org/abs/1404.7531)), Theorem 1.1.

**Theorem.** For every non-hook partition λ of a positive integer N, there
is a complete multipartite simple graph G on N vertices such that
the coefficient of s_λ in X_G is strictly negative. The number of
nonempty vertex parts can be chosen to be exactly the length of λ.

This establishes the entire missing direction and hence, together with
Kaliszewski's theorem, the classification: the partitions whose Schur
coefficients are universally nonnegative are exactly the hooks.

## Proof

Write λ=(λ_0,...,λ_{r−1}) in weakly decreasing order with all entries
positive. For a permutation π of {0,...,r−1}, define

    aπ(i) = λ_i − i + π(i),    E(π) = Σ_i aπ(i)^2.

Call π admissible if every aπ(i) is positive. Non-hook means that some
λ_j≥2 for j>0. The transposition of j−1 and j is admissible and
nontrivial: its only altered entries are λ_{j−1}+1 and λ_j−1.

**Lemma.** The identity permutation has strictly smaller energy than any
nonidentity permutation. Moreover, any minimum-energy admissible
nonidentity permutation is a transposition.

Indeed, any nonidentity permutation has an inversion i<j with π(i)>π(j).
Swap its two images, obtaining π'. Then

    E(π) − E(π') =
      2(π(i)−π(j))(λ_i−λ_j+j−i) > 0.

If π is admissible, so is π': its new entry at i is
aπ(j)+λ_i−λ_j+j−i>0, and its new entry at j is larger than aπ(j).
All other entries are unchanged. Repeated inversion elimination strictly
decreases the nonnegative integer energy and finishes at the identity.
This proves the first assertion. If π minimizes energy amongst admissible
nonidentity permutations, an inversion swap must give the identity,
since otherwise it would produce a smaller admissible nonidentity
permutation. Thus π is exactly that transposition and has sign −1.

Choose an admissible nonidentity minimizer π₀. Let
μ_i=aπ₀(i)>0 and take G to be the complete r-partite graph with parts μ_i.
Since Σ_i π₀(i)=Σ_i i, its order is Σ_i μ_i=Σ_i λ_i=N. We do not need
μ to be sorted, since the vertex parts are labeled.

Use r colors. Every proper coloring of G is monochromatic on each
vertex part, with distinct colors on different parts. To see this, choose
one vertex in each part; the chosen vertices form a clique of size r
and must exhaust the r colors. Any other vertex must avoid the colors
used on the other parts and hence must use the color of its own part.
Consequently the color-weight vector of a proper coloring is a
permutation of μ. Conversely any assignment of distinct colors to the
r parts gives a proper coloring.

Let

    Δ(x) = det(x_i^(r−1−j))_{0≤i,j<r}.

By the ordinary Schur determinant formula, [s_λ]X_G is the coefficient
of x^(λ+δ), where δ_i=r−1−i, in Δ X_G specialized to r variables.
Indeed s_ν Δ is the corresponding determinant numerator, and the
strictly decreasing exponent vector ν+δ can be a permutation of
λ+δ only when ν=λ and the permutation is the identity. Schur
polynomials of length greater than r vanish under the specialization.

Expanding Δ and the proper-coloring sum, a term with permutation σ
contributes only if its coloring has weights aσ(i). Every such weight
vector is a permutation of μ. In particular every contributing σ
is admissible and has E(σ)=E(π₀). It is therefore not the identity,
since the first assertion of the lemma gives E(id)<E(π₀), and it
is a minimum-energy admissible nonidentity permutation. By the lemma
its sign is −1. Every nonzero summand in the selected alternating
coefficient is consequently −1. There is at least one such summand:
use σ=π₀ and color each vertex part i by color i. Thus the alternating
coefficient is strictly negative, as desired. ∎

## Lean correspondence

- SchurModel: actual finite simple graph, proper coloring, exact weighted
  monomial, finite chromatic symmetric polynomial, alternant, and selected
  coefficient, rather than an abstract inverse-Kostka assumption.
- Energy: inversion existence, positivity under inversion swap, exact
  quadratic energy decrease, finite descent, and oddness of minimizers.
- Color: proper n-colorings of n positive multipartite parts are exactly
  color permutations; exact color multiplicity via a finite equivalence.
- Alternant: full polynomial coefficient extraction into the signed sum.
- Fidelity and ColoringFidelity: ordinary determinant numerator coefficient
  orthogonality, selected coefficient fidelity to the Schur expansion,
  actual coloring monomial product, and graph order.
- Solution: the complete theorem, with no finite-order restriction.

The selected theorem is new missing direction only. Kaliszewski's
already-established converse is cited but not formalized here.
