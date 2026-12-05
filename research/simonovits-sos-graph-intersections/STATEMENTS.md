# What is proved

| Historical question | Exact statement verified | Limit or caveat |
|---|---|---|
| 1980 Problem 7.1 | [Path forests](source/SSGraphPathFinal.lean): if every pair intersects in k disjoint k-vertex paths, k≥3 varying with the pair, size ≤26(n+1)^6. | Exponent not claimed optimal. |
| 1980 Problem 7.2, square-grid instance | [Square grids](source/SSGraphGridFinal.lean): pair intersections exactly k-by-k grids, k≥2 varying, imply size ≤27(n+1)^17. | The paper treats all fixed dimensions; Lean proves the concrete square-grid question. Not the general product-class problem. |
| 1980 Problem 7.3 | [Tree logarithm](source/SSGraphTreeLog.lean): log f(n,trees)/(n log n) tends to 1. | Not an exact maximum or a sharp second-order term. The short proof may be folklore. |
| 1980 Problem 7.4 | [Oscillating class](source/SSOscFinal.lean): one fixed class invariant under any injective relabelling and the insertion/deletion of isolates has f≤3(n+1)^6, positive sixth-order peaks and arbitrarily small troughs; no normalization by a real power has a positive finite limit. | Allowed graphs form a deliberately sparse fixed class, not one familiar connected-template class. |

Every assumption concerns the entire intersection of distinct members, not merely containment of the prescribed shape. Rows themselves are arbitrary labelled simple graphs; isolated ambient vertices are discarded when classifying intersections.

[Exact endpoint names](ENDPOINTS.txt) · [Primary 1980 source](https://real.mtak.hu/110466/1/simonovits1980.pdf)
