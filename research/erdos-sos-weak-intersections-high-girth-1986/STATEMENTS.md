# Source and scope

[Problem 2, p. 68, Erdős and V. T. Sós (1986)](https://www.renyi.hu/~p_erdos/1986-14.pdf#page=8) asks, in its second expressly stronger clause, whether arbitrarily high-girth graphs can have a weak-intersection family of density arbitrarily close to one half.

[Final Lean module](source/ESWeakP2Final.lean) includes the three literal endpoints: fourCycleFree_weak_gap, weak_fourCycleFree_actual_sets, high_girth_second_clause_gap. For every n≥2, every finite simple graph on Fin n containing no four-cycle as a subgraph (not merely induced), and every actual finite set family whose intersections of distinct pairs contain a graph edge, the family cardinality is at most (1/2−10⁻²¹)·2ⁿ. The companion existential endpoint explicitly provides δ>0 before all graph and family quantifiers. The bit encoding is bijective with actual finite vertex subsets, and the vacuous families of size≤1 are handled separately. This does not settle the first triangle-free quarter-density question.

The manuscript proves the same theorem using product-noise concentration, weighted even cycles, 3-colorability, additive expansion, and the explicit cubic gate. Only this verified theorem is included. Independent internal checks are not human peer review.
