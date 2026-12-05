# Exact source and theorem scope

Original [Paul Erdős, *Extremal problems on polynomials*, Approximation Theory II (1976), pp.347–355, Section 5 p.350](https://www.renyi.hu/~p_erdos/1976-12.pdf#page=5). After conjecturing a sharp bound under connectedness, he explicitly asks whether a positive absolute lower bound survives if connectedness is replaced by all roots belonging to the closed unit disk. Our result answers the latter, sharpened to exact finite degree and equality; the former remains open.

Literal model: [RootSumLiteral.lean](source/RootSumLiteral.lean) defines the actual complex monic polynomial from a finite root map a:Fin n→ℂ, with multiplicities, and `rootLevelDistance a t i = Metric.infDist (a i) (modulusLevel (rootPolynomial a) t)`. The level set is the actual set |P(z)|=t, not a surrogate radius estimate. Distances are attained by actual points in the level set for positive t; the final module proves literal equality of the modulus level and the topological frontier of both the open and closed lemniscate. Every monic complex polynomial of positive degree admits the root-map representation (RootSumSharp.lean).

Ten actual terminal endpoints printed in [RootSumTopologicalBoundary.lean](source/RootSumTopologicalBoundary.lean):
- `root_boundary_sum_lower`: for every n>0, actual a:Fin n→ℂ with all ‖a_i‖≤1 and every real 0<t≤1, sum of actual rootLevelDistance is at least n((1+t)^(1/n)−1).
- `root_boundary_sum_attained`: every n>0 and t>0 have actual unit-circle root maps attaining the displayed radius sum, coming from the regular polygon.
- `root_boundary_sum_eq_iff`: for n≥2 and 0<t≤1 under the disk-root hypothesis, equality iff the actual polynomial is X^n−C c with ‖c‖=1.
- `root_boundary_sum_degree_one`: at degree one the sole actual distance is t for every root and t>0.
- `root_boundary_sum_gt_log_two`: at t=1 the full sum is strictly >log 2 for all positive degree disk-root maps, resolving the literal original disk-root positive-bound question.
- `root_boundary_sum_log_two_sharp`: every ε>0 has some positive degree and actual disk-root map with sum <log 2+ε.

- `modulusLevel_eq_frontier` and `modulusLevel_eq_closed_frontier`: for arbitrary actual complex polynomial of positive degree and t>0, the modulus level equals the topological frontier of the strict and closed sublevel sets, respectively.
- `rootLevelDistance_eq_boundary`: actual rootLevelDistance equals the metric infimum distance to the literal topological frontier for all roots.
- `root_topological_boundary_sum_lower`: the exact sharp lower bound stated directly in terms of Metric.infDist to the actual topological frontier.

The proofs use literal paired-product inequalities, variable-radius Cauchy/Vandermonde kernel determinant, and equality thereof, not a postulated bound. The distinct unrestricted connected-root conjecture is not claimed. No new assertion about the largest single root radius or general inradius is made.
