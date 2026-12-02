# Problem provenance and prior work

The principal result is Question 1 in W. J. Desormeaux, T. W. Haynes,
and M. A. Henning, *Relating the annihilation number and the total
domination number of a tree*, Discrete Applied Mathematics 161(3)
(2013), 349–354, [DOI 10.1016/j.dam.2012.09.006](https://doi.org/10.1016/j.dam.2012.09.006).
The original theorem there handles trees. The conjecture asks for all
connected nontrivial graphs. Its provenance traces back to the
Graffiti.pc catalogue.

Prior known cases include:
- Minimum degree at least three (the total domination bound n/2
  and the immediate lower bound floor(n/2) for annihilation).
- Trees, and other classes with leaves.
- Quasi-trees and graph constructions in H. Hua, X. Hua, S. Klavžar,
  and K. Xu, *Relating the total domination number and the annihilation
  number for quasi-trees and some composite graphs*, Discrete Mathematics
  345 (2022), [arXiv:2111.03298](https://arxiv.org/abs/2111.03298).
- All connected graphs of minimum degree exactly two, in M. Jakovac,
  *Settling the total domination-annihilation conjecture for graphs with
  minimum degree two*, [arXiv:2609.10795v2](https://arxiv.org/abs/2609.10795v2),
  September 2026. This leaves the general case of graphs with a leaf.

We also prove the separate
[Graffiti.pc Conjecture 299](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175),
announced March 1, 2007 and still marked open in the catalogue extract
dated November 6, 2026. Its exact statement replaces the additive one
by the number of degree-two vertices and assumes order greater than two.
This requires a further argument when there are no degree-two vertices.
The companion [Graffiti.pc Conjecture 298](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175)
from the same date is likewise marked open. It replaces the additive
one by the C4-free characteristic (zero in the presence of any
four-cycle, not necessarily induced; one otherwise). We prove this
as a separate full statement, via preserving a four-cycle in a
spanning subgraph, then extending a parity coloring. The strict
proof is explained in GRAFFITI298-PROOF.md.

The bounded-degree size/total-domination inequality is known from
M. A. Henning, *A linear Vizing-like relation relating the size and total
domination number of a graph*, J. Graph Theory 49 (2005), 285–290,
[DOI 10.1002/jgt.20082](https://doi.org/10.1002/jgt.20082),
with correction by E. Shan, L. Kang and M. A. Henning, JGT 54 (2007),
350–353, [DOI 10.1002/jgt.20223](https://doi.org/10.1002/jgt.20223).
It is proved from scratch here and is not claimed as a new theorem.

The uniform-triple transversal bound is due to Chvátal–McDiarmid and
Tuza; see also D. Archdeacon et al., *Some remarks on domination*,
JGT 46 (2004), 207–210,
[DOI 10.1002/jgt.20000](https://doi.org/10.1002/jgt.20000).
The elementary weighted extension to singleton, pair and larger
hyperedges is given as a self-contained prerequisite; we make no
independence or priority claim for that auxiliary inequality.

Focused source and literature checks on December 2, 2026 found no prior
full resolution of the three exact selected conjectures. This is an
evidence-based search, not a guarantee of priority. Neither result is
claimed as human-reviewed.
