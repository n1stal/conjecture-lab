# Oboudi's real-root domination conjecture: a proof

**Proof and fully kernel-checked Lean formalization, 2 December 2026.**

## Source and scope

M. R. Oboudi, *On the roots of domination polynomial of graphs*,
Discrete Applied Mathematics 205 (2016), 126–131,
[DOI 10.1016/j.dam.2015.12.010](https://doi.org/10.1016/j.dam.2015.12.010),
Conjecture 1, asks whether every graph with all-real domination roots is
a graph formed by taking an arbitrary base graph, attaching either one
or two pendant leaves to each base vertex, and possibly adding isolated
vertices. The assertion was repeated as Conjecture 5.2 in
Cosme–Álvarez and Zenteno, *On the inverse Galois problem for domination
polynomials*, [arXiv:2611.37797v1](https://arxiv.org/html/2611.37797v1),
27 November 2026. We prove the full original statement, and the
classification of its polynomial follows.

## 1. A universal bound for minimum dominating sets

Let G be a finite graph with no isolated vertices, n its vertex count,
γ its minimum dominating-set size, and d_γ the number of dominating
sets of minimum size. We prove

    d_γ · 2^n ≥ 2^(3γ).                                      (1)

Among all γ-sets choose D maximizing the number of edges induced by D.
Every vertex d∈D has at least one external private neighbor: an
outside vertex whose only D-neighbor is d. Indeed, otherwise d must
have no neighbor in D, since deleting d in the case of an internal
neighbor would preserve domination. Choose an outside neighbor w of d
(no isolates). Since d has no external private neighbor, w has another
neighbor in D. Replacing d by w preserves domination: d is dominated
by w, and no other outside vertex was uniquely dependent on d. The
new γ-set induces strictly more internal edges, a contradiction.

Let p be the total number of outside private neighbors, q=n−γ−p
the number of outside vertices with two or more D-neighbors, and g
the number of d∈D having exactly one private neighbor. The private
neighbor sets are pairwise disjoint. Hence

    p ≥ g+2(γ−g)=2γ−g,
    g−q ≥ 3γ−n.

For each of the q shared outside vertices, fix one of its D-neighbors
to stay in D. At most q good (exactly-one-private) vertices are thereby
fixed. Let E be the set of all other good vertices. Then
|E| ≥ g−q ≥ 3γ−n. For each subset X⊆E replace exactly the vertices
d∈X by their unique external private neighbors p(d). This yields a
γ-set:
- unswapped D-vertices remain selected;
- every swapped vertex is dominated by its selected private neighbor;
- all private outside neighbors are either dominated by the retained
  private owner, or are the unique chosen replacement;
- every shared outside vertex retains its preselected D-neighbor.

Different X give different minimum sets, since the resulting
intersection with the old D is D\X. Thus d_γ ≥ 2^|E|, which gives (1)
also when 3γ−n<0.

## 2. Parity of the domination polynomial at −1

For any finite simple graph, the total number of dominating sets is
odd. Consider ordered pairs (S,T) of disjoint vertex subsets with no
edge between them. For fixed S, T is any subset of the vertices not
dominated by S; there are an odd number of choices precisely when S
dominates. On the other hand swapping S and T pairs every element
except the unique fixed point (∅,∅). Thus the number of dominating
sets is odd. Modulo two, D(G,−1) equals D(G,1); therefore

    D(G,−1) is odd, in particular nonzero.                    (2)

## 3. Exact trace–norm inequality with equality classification

Let f∈Z[x] be monic, all its roots positive real, and suppose 1 is not
a root. Write the roots with multiplicity as x_1,...,x_r. Then

    ∑ x_j ≥ (3/2)r + (log ∏ x_j)/(2 log 2),                  (3)

with equality if and only if f=(x−2)^u(x²−3x+1)^v.

To prove the scalar inequality needed, put
c=1/(2 log 2), b=11/10−c/2, q(x)=x²−3x+1 and

    F(x)=x−3/2−c log x−b log|x−1|−(1/10)log|q(x)|.

For x>0, x≠1, q(x)≠0, this function is nonnegative, vanishing
only at x=2. A fully explicit proof follows.

Let α=(3−√5)/2 and β=(3+√5)/2. On any of the four intervals
separated by α,1,β, logarithm concavity gives the tangent bound

    F(x) ≥ F(y)+s(y)(x−y),
    s(y)=1−c/y−b/(y−1)−(2y−3)/(10 q(y)).

For instance log|x−α|−log|y−α|≤(x−y)/(y−α), since
(x−α)/(y−α)>0 and log t≤t−1. Sum the four log tangent bounds for
x, x−1, x−α, x−β, with positive coefficients c,b,1/10,1/10.
The bound is strict for x≠y because c>0 and the first logarithm tangent
is strict. On (1,β), use y=2: F(2)=s(2)=0.

For the other intervals use brackets:
- [1/4,13/50] contained in (0,α);
- [12/25,49/100] contained in (α,1);
- [29/10,59/20] contained in (β,∞).

Since 0.69<ln2<0.70, c∈[5/7,50/69] and
b∈[11/10−25/69,11/10−5/14].
At the left endpoint of each bracket the slope is negative, and at
the right endpoint positive, by substitution and these rational
bounds. The tangent inequalities reduce positivity everywhere in
the interval to positivity in the bracket. Throughout these brackets,
respectively, the following rational lower bounds hold:

    −5/4 + (5/7)(67/50) + (11/10−25/69)(7/25) + (23/200) > 0
    −51/50 + (5/7)(7/10) + (11/10−25/69)(16/25) + (29/200) > 0
    7/5 − (50/69)(109/100) − (11/10−5/14)(67/100) > 0.

The logarithm estimates are log(50/13)>67/50, log(4/3)>7/25,
log(16/5)>23/20, log(100/49)>7/10, log(25/13)>16/25,
log(10000/2299)>29/20, log(59/20)<109/100, log(39/20)<67/100.
On the last bracket q is between 0 and 1, so its log term is
nonnegative. All lower log bounds follow by checking a rational
r≥1 and k with r^k≤the argument, and using
log r≥2(r−1)/(r+1); for these seven lower bounds including
log2 use (r,k) respectively
(12599/10000,3), (2503/2000,6), (133/100,1), (167/125,4),
(57/40,2), (1381/1000,2), (1443/1000,4).
The upper log bounds follow from finite lower Taylor sums for exp
at the indicated positive rational arguments (6,7,6 terms for
ln2, ln(59/20), ln(39/20)).
The scalar theorem, including strictness, has been proved in Lean
in OboudiAux.lean with only the standard axioms.

Now remove from f all factors x−2 and x²−3x+1. These factors give
equality in (3); the latter has two positive roots with sum 3 and
product 1. The remaining monic integer polynomial, if nonconstant,
has roots in the domain of F, distinct from 2. Quadratic divisibility
when q has a root follows from irreducibility over Q (discriminant 5);
division by a monic integer polynomial preserves integer coefficients.
The products ∏x_j, ∏|x_j−1|, and ∏|q(x_j)| over the remaining roots
are positive integers: respectively absolute constant coefficient,
absolute value at 1, and absolute resultant with monic q.
They are nonzero. Consequently their logarithms are nonnegative.
Summing F(x_j)>0 gives strict (3) for the remaining factors.
This proves (3) with its equality characterization.

## 4. Application to domination roots

It suffices to consider a connected component G on n≥3 vertices:
domination polynomials multiply over components, so real-rootedness
passes to every component. Isolated vertices and components K₂
already have the claimed shape.

Suppose D(G,x) has only real roots. Its coefficients are
nonnegative, so every root is nonpositive. Factor x^γ, where γ is
the domination number. Let f(x)=(-1)^(n−γ) D(G,−x)/(-x)^γ;
f is monic integer with r=n−γ positive roots a_j. No root equals
1 by (2). The product ∏a_j=d_γ. Every (n−1)-subset dominates,
since G has no isolates; thus d_{n−1}=n, and ∑a_j=n.
Inequalities (1) and (3) now give

    n = ∑a_j ≥ (3/2)(n−γ)+(log d_γ)/(2 log 2)
        ≥ (3/2)(n−γ)+(3γ−n)/2 = n.

Hence equality throughout, and

    D(G,x)=x^γ(x+2)^u(x²+3x+1)^v,
    n=2u+3v,   n−γ=u+2v,   γ=u+v.                           (4)

## 5. Recovering the graph structure

Let ℓ be the number of degree-one vertices. An (n−2)-set fails
to dominate if and only if its two omitted vertices are a
degree-one vertex and its unique neighbor. In a connected graph
on at least three vertices these omitted pairs are distinct for
distinct leaves; hence d_{n−2}=binom(n,2)−ℓ.

By the first two Newton identities, ∑a_j²=n+2ℓ.
But (4) gives ∑a_j²=4u+7v. Substituting n=2u+3v yields
ℓ=u+2v=n−γ. Thus there are exactly γ nonleaf vertices.
They form a dominating set (each leaf has its nonleaf support).
If some nonleaf had no leaf neighbor, deleting it from the set
of all nonleaves would still dominate: its neighbors are nonleaf
and at least one remains; every leaf's support remains. This
contradicts minimality of γ. Therefore every nonleaf has at
least one pendant leaf.

Let g denote the number of nonleaves with exactly one pendant leaf.
Every minimum dominating set must take at least one vertex from
each of the γ disjoint support/leaf blocks, and hence exactly one
from each. If a block has at least two leaves, the only possible
choice is its support; otherwise the single leaf or support can
be chosen. Conversely all those choices dominate the entire graph.
Therefore d_γ=2^g. Equation (4) gives d_γ=2^u, so g=u.
The remaining v nonleaves have at least two leaves each and their
total number of leaves is 2v. Each therefore has exactly two leaves.

This proves the conjectured structure for every connected component
of order ≥3, hence for arbitrary finite graphs after including
isolates and edges K₂.

## Formalization status and novelty

The full theorem for arbitrary finite simple graphs, with the explicit
structural conclusion, is proved in Lean as `Oboudi.oboudi_conjecture`.
The proof uses only standard Lean axioms, with no admitted lemma or
problem-specific axiom. No prior resolution was located in the bounded
literature search; the November 2026 source explicitly restates the 2016
conjecture as open. We do not claim human peer review.

As an immediate mathematical corollary, the conditional obstruction in
Cosme–Álvarez and Zenteno, Corollary 5.4, is now unconditional: no
nontrivial odd-order group occurs as the Galois group of a domination
polynomial, by their Lemma 5.1 and Proposition 5.3 and our proof of
Oboudi's conjecture. This corollary is not part of the selected Lean statement.

