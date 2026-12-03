import EcclesElementaryJoin
import EcclesPolygonContainer

/-! Source-only final unconditional endpoint joining the independent
colex/entropy proof to the actual rooted-compression proof. -/
namespace EcclesDimensionFree.PolygonFinal
open EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem edge_bound_direct : EdgeBound α := by
  intro B
  exact Elem.colex_edges_le B

theorem container_bound_direct : ContainerBound α := by
  intro D hn hl Δ hd
  exact PolyContainer.eccles_container D hn hl Δ hd

/-- The explicit dimension-free stability assertion for actual rooted
subfamilies on every finite ground, without any scalar or compression premises. -/
theorem eccles_dimension_free (B : Family α) (hB : SimplyRooted B)
    (hR : ∀ i : α,((rootFamily B i).card:ℝ)≤(1/16:ℝ)*B.card) :
    (weight B:ℝ)≤(colexWeight B.card:ℝ)+(1-1/10000:ℝ)*B.card := by
  by_cases hn : B.Nonempty
  · exact eccles_dimension_free_given_bounds edge_bound_direct container_bound_direct B hn hB hR
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [weight,colexWeight]

theorem original_dimension_free_conjecture : ∃ ε δ : ℝ, 0<ε ∧ 0<δ ∧
    ∀ (n : ℕ) (B : Family (Fin n)), SimplyRooted B →
      (∀ i : Fin n,((rootFamily B i).card:ℝ)≤ε*B.card) →
      (weight B:ℝ)≤(colexWeight B.card:ℝ)+(1-δ)*B.card := by
  refine ⟨1/16,1/10000,JoinArithmetic.rootcap_pos,JoinArithmetic.gap_pos,?_⟩
  intro n B hr hi
  exact eccles_dimension_free B hr hi

#print axioms eccles_dimension_free
#print axioms original_dimension_free_conjecture
end
end EcclesDimensionFree.PolygonFinal
