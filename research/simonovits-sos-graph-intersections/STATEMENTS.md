# What is proved

| Historical question | Exact statement verified | Limit or caveat |
|---|---|---|
| 1980 Problem 7.1 | [Path forests](source/SSGraphPathFinal.lean): if every pair intersects in k disjoint k-vertex paths, k≥3 varying with the pair, size ≤26(n+1)^6. | Exponent not claimed optimal. |
| 1980 Problem 7.2, square-grid instance | [Square grids](source/SSGraphGridFinal.lean): pair intersections exactly k-by-k grids, k≥2 varying, imply size ≤27(n+1)^17. | The paper treats all fixed dimensions; Lean proves the concrete square-grid question. Not the general product-class problem. |
| 1980 Problem 7.3 | [Tree logarithm](source/SSGraphTreeLog.lean): log f(n,trees)/(n log n) tends to 1. | Not an exact maximum or a sharp second-order term. The short proof may be folklore. |
| 1980 Problem 7.4 | [Oscillating class](source/SSOscFinal.lean): one fixed class invariant under any injective relabelling and the insertion/deletion of isolates has f≤3(n+1)^6, positive sixth-order peaks and arbitrarily small troughs; no normalization by a real power has a positive finite limit. | Allowed graphs form a deliberately sparse fixed class, not one familiar connected-template class. |
| 1980 §6, union closure | [Union counterexample](source/SSUnionFinal.lean): two fixed classes of unlabelled finite graphs each yield polynomially bounded maxima, but their union does not. | The formal witness gives superpolynomial growth; no optimal growth rate claimed. |
| 1980 §6, quantitative enhancement | [Two fixed even-cycle classes](source/SSCycleFinal.lean) each have extremal size at most 8(n+1)^6. For their union [the maximum is at least 2^⌊√n/16384⌋](source/SSCycleQuantitative.lean) for **every** sufficiently large n. | Allowed intersections are disjoint unions of even cycles. The graphs in a family are not restricted to cycles or to degree two. Neither exponent is asserted optimal. |
| 1980 Problem 7.2, product operator | [Cartesian-product counterexample](source/SSCartesianFinal.lean): two fixed polynomially bounded classes, each consisting only of bipartite maximum-degree-at-most-two factors, have a product class admitting superpolynomial maxima, with an explicit lower bound on every sufficiently large host. | Together with the affirmative square-grid result this distinguishes the example from the general operator; it does not classify all graph products. |

Every assumption concerns the entire intersection of distinct members, not merely containment of the prescribed shape. Rows themselves are arbitrary labelled simple graphs; isolated ambient vertices are discarded when classifying intersections.

[Exact endpoint names](ENDPOINTS.txt) · [Primary 1980 source](https://real.mtak.hu/110466/1/simonovits1980.pdf)
