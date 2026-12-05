module
public import SSGraphFinal
public import SSGraphTreeLog
public import SSOscFinal
public import SSUnionFinal
public import SSCycleQuantitative

/-! Complete crosswalk for the graph questions of Simonovits and T. Sós (1980).
Each declaration below is an actual terminal theorem and concerns whole edge
intersections, not containment in prescribed templates. -/
#print axioms SSGraphIntersections.named_polynomial_graph_questions
#print axioms SSGraphIntersections.tree_intersections_log_asymptotic
#print axioms SSGraphIntersections.polynomial_intersections_without_power_asymptotic
#print axioms SSGraphIntersections.UnionCounterexample.polynomial_graph_classes_not_closed_under_union
#print axioms SSGraphIntersections.UnionCounterexample.polynomial_even_cycle_graph_classes_not_closed_under_union
#print axioms SSGraphIntersections.UnionCounterexample.even_cycle_union_exponential_root
