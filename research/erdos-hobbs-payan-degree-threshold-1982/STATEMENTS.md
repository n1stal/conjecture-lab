# Source and scope

[Erdős, Hobbs and Payan (1982), pp.60–61](https://www.renyi.hu/~p_erdos/1982-03.pdf#page=4) explicitly suggest increasing the exponent 1/2 in their sufficient minimum-degree condition; their example has deficit of order N^(2/3). This work confirms the qualitative nonsharpness and brackets the unknown exact exponent between 4/7 and 8/13. It makes no new claim about the already-refuted old all-regular-graphs conjecture.

[Literal graph predicates](source/EHPBase.lean): ClosedAdj uses equality or adjacency of an actual Mathlib SimpleGraph, MaxClique and MaxIndependent use inclusion maximality, IntersectingMaxCliques quantifies every pair of maximal cliques.

[Upper theorem](source/EHPUpper.lean): `order_pow_four_le_degree_pow_seven` shows N^4≤D^7 if all maximal cliques intersect and all closed-neighborhood sizes ≤D; `has_disjoint_max_independent_of_degree` gives two disjoint inclusion-maximal independent sets for any actual graph whose complementary closed-degree bound D satisfies D^7<N^4.

[Explicit lower construction](source/EHPLower.lean): `degree_obstruction_family` constructs, for every integer t≥3, a finite actual simple graph of order ≥t^13, all maximal cliques pairwise intersecting, and all closed degrees ≤30t^8; `no_disjoint_max_independent_family` gives the complement version with literal maximal independent sets. The all-order interpolation, fractional-marginal extension and existence of the limiting exponent in the paper are mathematical supplements. The precise optimal power and leading constant are unresolved. [Axiom lists](FINAL-AXIOMS.txt).
