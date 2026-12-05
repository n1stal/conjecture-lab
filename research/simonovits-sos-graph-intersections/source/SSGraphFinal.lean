module
public import SSGraphPathFinal
public import SSGraphGridFinal
@[expose] public section
namespace SSGraphIntersections
/-- Simonovits and T. Sós, original 1980 Problem 7.1 and the square-grid question in 7.2.
Host graph families in both conjuncts are unrestricted. The shape parameter may vary by pair. -/
theorem named_polynomial_graph_questions :
    (∃ C : ℕ, ∀ n (F : Finset (Graph n)), FamilyOK PathTarget F → F.card ≤ C*(n+1)^6) ∧
    (∃ C : ℕ, ∀ n (F : Finset (Graph n)), FamilyOK GridTarget F → F.card ≤ C*(n+1)^17) :=
  ⟨polynomial_path_union_intersections, polynomial_square_grid_intersections⟩
end SSGraphIntersections
#print axioms SSGraphIntersections.named_polynomial_graph_questions
