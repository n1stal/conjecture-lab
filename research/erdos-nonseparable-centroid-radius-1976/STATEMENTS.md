# Exact source and theorem scope

Original [Erdős, *Extremal problems on polynomials*, Approximation Theory II (1976), 347–355, p.351, Section 5](https://www.renyi.hu/~p_erdos/1976-12.pdf): nonseparability of filled unit polynomial lemniscates and a radius-two disk about the arithmetic mean of roots. A connected planar bound is prior to this work. [Ferudun's October 2026 Question 1.4](https://doi.org/10.5281/zenodo.23422190) asks whether the optimal centroid radius at each fixed Euclidean degree n is 2^(1−1/n); he gives the projection reduction and lower examples. We supply the sharp scalar all-degree bound, equality, and the stronger nonseparability/normed-space result.

[Actual scalar model](source/CentroidBase.lean): `rootPoly x` is the product of real monic linear factors, `distProd x t` its product of actual absolute distances, and `Feasible n x a b` requires sum of roots zero, roots inside the closed interval [a,b], and actual product at most one throughout that interval.

Seven literal endpoints printed in [CentroidReleaseFinal.lean](source/CentroidReleaseFinal.lean):
- [centered_interval_radius](source/CentroidScalarFinal.lean): for n>0, centered feasible interval, nonnegative right endpoint, its n-th power is at most 2^(n−1).
- [centered_interval_equality](source/CentroidScalarEquality.lean): equality for n≥2 forces the actual scaled polynomial to be exactly the Chebyshev T_n (with left endpoint extended to −b as needed). The degree-one case is immediate mathematically.
- [centered_interval_sharp_witness](source/CentroidSharpWitness.lean): actual real root configuration with a feasible interval, exact endpoint power and Chebyshev polynomial identity in every positive degree.
- [nonseparable_centroid_power_bound](source/CentroidComplex.lean): actual root map r:Fin n→ℂ, filled unit sublevel defined by product of complex norms, no separating line, every actual z in that set satisfies ‖z−centroid r‖^n≤2^(n−1).
- [erdos_1976_nonseparable_centroid](source/CentroidComplex.lean): original radius-two consequence of the sharp bound.
- [nonseparable_centroid_sharp_witness](source/CentroidComplexSharp.lean): for every n>0 an actual connected nonseparable complex distance-product lemniscate and actual z attaining the endpoint power.
- [normed_nonseparable_centroid_power_bound](source/CentroidNormed.lean): for an arbitrary real normed space, actual product of norms and root centroid, with every continuous linear image of the filled set order-connected, the same sharp upper power bound holds.

All projection directions/functionals, actual root multiplicities, finite products, and connectedness predicates are literal. The full strict-convex physical equality classification, attainment for every nontrivial real normed space, and the arbitrary normed-space path construction are mathematical, not additional Lean endpoints. No claim to the unrelated arbitrary disconnected covering problem or the separate recent volume problem.
