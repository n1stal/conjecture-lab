# Zero-sum spanning trees and represented matroids at every group order

Source: A. Schrijver and P. D. Seymour, **Spanning Trees of Different Weights**, DIMACS Series in Discrete Mathematics and Theoretical Computer Science 1 (1990), 281–288; [author-hosted original](https://ir.cwi.nl/pub/1609/1609D.pdf). The graph conjectures are 1.2, 1.3, and 1.4; the cocircuit statement is 2.4. The proofs of the prime-order versions are in Sections 2 and 3. We use their Theorem 3.3 and Lemma 3.5 argument with a new general-group-order bound for represented matroids. Conjecture 4.2 remains outside our claim for arbitrary nonrepresentable matroids.

All groups in what follows are finite abelian groups written additively. Let `p = |G|` (not necessarily prime), let `M` be a finite matroid representable over a field of characteristic zero, with full ground set `E`, and let `w:E→G`. Write `S` for the sums of weights over bases, `H` for its translation stabilizer and `q:G→G/H` for the quotient homomorphism. Our previously proved determinant-span bound gives

`|S| ≥ |H|(1−rk M+Σ_{j∈G/H}rk_M((qw)^{-1}(j)))`.

## 1. A zero-sum base from the one-subset condition (graph Conjecture 1.3)

Suppose that every subset `A⊆E` has some base `B` with `|A∩B|≡0 mod p`. We prove existence of a base of weight zero, for every representation and group, including composite orders.

Assume otherwise. Then `S⊊G`. Set `A_j=(qw)^{-1}(j)`. Since `|H|≥1`, the displayed bound implies

`Σ_j rk_M(A_j) < rk M+p`.  (1)

The dual matroid is also representable: take the kernel of the coefficient map of the original representation and use the coordinate functionals on that kernel. Its basis sums are exactly the reflection `w(E)−S`, so their cardinality and translation stabilizer are unchanged. Applying the bound to the dual gives

`Σ_j rk_{M*}(A_j) < rk M*+p`.  (2)

For each `j`, choose a base with `a_j=|B∩A_j|≡0 mod p`. The choice need not be a common base. For every base `B`, its counts `c_j=|B∩A_j|` satisfy `c_j≤rk_M(A_j)`, `a_j≤rk_M(A_j)`, and `Σ c_j=rk M`. For any subset `I⊆G/H`, choose `B` with `Σ_{j∈I}c_j≡0 mod p`, applying the assumed one-subset property to the union of these classes. By (1),

`Σ_{j∈I} a_j−Σ_{j∈I} c_j ≤ Σ_j rk_M(A_j)−rk M < p`.

Both sums are divisible by `p`, so `Σ_{j∈I}a_j≤Σ_{j∈I}c_j≤rk_M(∪_{j∈I}A_j)`. In particular, `Σ_j a_j≤rk M`. On the other hand the complement of each base is a dual base, so `|A_j|−a_j≤rk_{M*}(A_j)`. Summing and using (2) and `rk M+rk M*=|E|`, we get `rk M−Σ_j a_j<p`. The rank is divisible by `p` by the hypothesis for `A=E`; hence `Σ_j a_j=rk M`.

Rado's independence theorem (the original paper's Theorem 3.2) now gives a base with all counts `a_j` simultaneously. In the Lean verification, this theorem is proved directly for linearly represented finite sets: replicate each class `a_j` times, and choose independent vectors, one from each copy, using the condition that the dimension of the span of the options for every subset of slots is at least the number of slots. The proof is induction splitting off a nonempty proper tight subset and taking a quotient by its span; when no such tight subset exists, choose one nonzero option and quotient by its line. The actual finite vector representatives suffice, so the result is an actual matroid basis.

For this common base, its projected weight sum is `Σ_j a_j j=0` in `G/H`: each summand is a multiple of `p`, which annihilates every element of the quotient. Consequently its weight lies in `H∩S`. Translating by the negative of this weight shows `0∈S`, contradiction.

This is the Schrijver–Seymour one-subset argument, with the two previously unavailable rank-deficit bounds supplied at every finite group order. The result applies to all graphs via their rational incidence representation.

## 2. The binary-weight obstruction (graph Conjecture 1.4)

For cyclic group `Z/pZ`, if some weighting has no weight-zero base, the contrapositive of Section 1 yields `A⊆E` such that `p` does not divide `|B∩A|` for every base `B`. Its indicator weighting, taking value 1 on `A` and 0 elsewhere, has no weight-zero base. This holds for every positive integer `p`.

## 3. The connectivity condition (graph Conjecture 1.2)

The attainable counts in any subset `A` fill the integers in `[rk M−rk_M(E\A), rk_M(A)]`. To see this, extend a maximal independent set of the complement `A^c` to a base `B_1`. The count of `B_1∩A` is the lower endpoint. Extend that independent subset within `A` to a maximal independent set in `A`, take any intermediate-sized independent subset `X` containing `B_1∩A`, then extend `X` to a base contained in `X∪B_1`; its intersection with `A` is exactly `X`.

If `p` divides `rk M`, and for every bipartition whose parts are both nonspanning we have `rk_M(A)+rk_M(A^c)≥rk M+p−1`, then every count interval contains a multiple of `p`. If either part spans, choose the upper rank or zero. Otherwise the interval has at least `p` consecutive integers. Thus Section 1 proves the all-order zero-sum result under the source's rank-connectivity hypothesis. The graph connectivity implication is proved by the actual labelled graph incidence model in the accompanying Lean modules.

## 4. The cocircuit condition (Conjecture 2.4, representable case only)

Suppose `p` divides `rk M` and every cocircuit contains a base. If `0∉S`, no quotient class `A_j` can contain a cocircuit: otherwise it contains a base of constant quotient weight, whose size is a multiple of `p` and whose sum thus lies in `H`, a contradiction. Therefore each `A_j` is independent in the dual. Equation (2) then gives `|E|<rk M*+p`, or `rk M<p`. Divisibility forces rank zero, whose empty base has weight zero, contradiction.

## Prior work and scope

The 1990 paper proves these statements when the group order is prime, and reports the authors believed some composite cases were within reach. DeVos–Goddyn–Mohar and later additive matroid work establish further special cases of the rank-sum conjecture. The 1991 Schrijver–Seymour paper *A simpler proof and a generalization of the zero-trees theorem* proves the complete graph and complete uniform hypergraph results, not the general p-connected graph, one-subset condition, or binary obstruction. The present argument builds on the original Section 3 proofs and the new general-group-order represented-matroid theorem. A search of source and authors' publication records and subsequent references found no full resolution of the all-order graph conjectures 1.2–1.4. We do not assert priority absolutely or claim the unrestricted matroid statements 2.4 or 4.2.
