import EcclesPolygonFinal
import EcclesLiteralColex

/-! Exact literal original dimension-free stability, with the full rooted
interval predicate and the ordinary binary colex initial family. -/
namespace EcclesDimensionFree.PolygonFinal
open EcclesDimensionFree
open Finset
open scoped BigOperators

theorem eccles_dimension_free_literal (n : ℕ) (B : Family (Fin n))
    (hr : SimplyRooted B)
    (hR : ∀ i : Fin n,((rootFamily B i).card:ℝ)≤(1/16:ℝ)*B.card) :
    (weight B:ℝ)≤(weight (literalColexInitial n B.card):ℝ)+(1-1/10000:ℝ)*B.card := by
  have hcard : B.card≤2^n := by
    simpa using Finset.card_le_univ B
  have hh := eccles_dimension_free B hr hR
  rw [←colex_weight_literal n B.card hcard] at hh
  exact hh

theorem original_dimension_free_literal : ∃ ε δ : ℝ,0<ε ∧ 0<δ ∧
    ∀ (n : ℕ) (B : Family (Fin n)),SimplyRooted B→
      (∀ i : Fin n,((rootFamily B i).card:ℝ)≤ε*B.card)→
      (weight B:ℝ)≤(weight (literalColexInitial n B.card):ℝ)+(1-δ)*B.card := by
  refine ⟨1/16,1/10000,JoinArithmetic.rootcap_pos,JoinArithmetic.gap_pos,?_⟩
  intro n B hr hR
  exact eccles_dimension_free_literal n B hr hR

#print axioms original_dimension_free_literal
end EcclesDimensionFree.PolygonFinal
