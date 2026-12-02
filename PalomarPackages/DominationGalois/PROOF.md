# No nontrivial odd-order Galois group of a domination polynomial

We answer Question 4 of José Luis Cosme-Álvarez and Adrián Zenteno,
*On the inverse Galois problem for domination polynomials*,
[arXiv:2611.37797v1](https://arxiv.org/html/2611.37797v1#S5),
negatively. This is a consequence of the complete proof of Oboudi's 2016
real-rooted domination-polynomial conjecture included in the supporting
Lean modules, but we additionally prove the global polynomial
factorization and Galois arguments directly.

**Theorem.** Let G be any finite simple graph. If the Galois group of its
domination polynomial over Q has odd order, that group is trivial.

**Proof.** Complex conjugation restricts to an automorphism of the
splitting field of any rational polynomial. Its order divides 2. In an
odd-order finite group it must be the identity, by Lagrange's theorem.
Every complex root is therefore fixed by conjugation and hence real.
This proves the observation in the source's Lemma 5.1, also separately
formalized as `Oboudi.odd_gal_splits_real`.

For G with all domination roots real, our earlier sharp trace-norm
bound and combinatorial minimum dominating-set bound imply, if G has no
isolated vertices,

    D(G,x) = x^gamma (x+2)^u (x^2+3x+1)^v

for suitable nonnegative integers gamma,u,v. This argument needs no
connectedness hypothesis; it uses d_(n-1)=n for graphs without isolates.
Each isolated vertex supplies exactly a factor x, because every
dominating set must contain it. Splitting off all isolated vertices
preserves real-rootedness in the remaining factor and yields in general

    D(G,x) = x^a (x+2)^u (x^2+3x+1)^v.

The proof of this precise factorization is `Oboudi.global_factor`.
All factors split over Q(sqrt(5)), since the discriminant of the
quadratic is 5. Thus the splitting field is contained in that quadratic
extension. Equivalently, its Galois group has order at most 2. In the
Lean proof, the faithful action of the quadratic's Galois group on its
at most two roots bounds its order by 2, and restriction from the
quadratic's splitting field is surjective on the whole product's
Galois group. An odd positive integer at most 2 is 1. Therefore the
Galois group is trivial, proving the theorem. In particular Z/3Z and
Z/5Z cannot occur. QED.

The original paper establishes this conclusion conditionally on Oboudi's
conjecture, Corollary 5.4. Here the condition is removed by our full
kernel-checked proof, included as supporting modules. This is neither a
finite numerical check nor a restricted family result.

Selected Lean theorem: `Oboudi.gal_question_four`.
