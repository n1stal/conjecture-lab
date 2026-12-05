module
public import SSUnionFinalCore
public import SSUnionCode

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample

/-- The actual 1980 §6 disproof, with the finite-field code premise
proved unconditionally by the deterministic witness construction. -/
theorem polynomial_graph_classes_not_closed_under_union :
    ∃ L0 L1 : Set GraphRepresentative,
      (∀ P∈L0∪L1,Valid P.2 ∧ ∀v,∃w,adj P.2 v w) ∧
      PolynomialClass L0 ∧ PolynomialClass L1 ∧ ¬PolynomialClass (L0∪L1) :=
  polynomial_graph_classes_not_closed_under_union_of_code (fun _ hp hl=>code_template hp hl)

end SSGraphIntersections.UnionCounterexample

#print axioms SSGraphIntersections.UnionCounterexample.polynomial_graph_classes_not_closed_under_union
