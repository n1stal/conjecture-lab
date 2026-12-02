module
public import BaseWeight
public import BasePlanarCert
public import MeasureArborization
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace FractionalForest
open Finset BigOperators

theorem base_arboricity_lower : (37/23:ℝ) ≤ sourceFractionalVertexArboricity baseGraph := by
  have h := source_fractional_lower_bound baseGraph baseW 23 (by norm_num) (by
    intro S hS
    unfold ForestWeight
    exact_mod_cast induced_base_weight_le S hS)
  have ht : (∑ v,(baseW v:ℝ)) = 37 := by exact_mod_cast base_total
  rwa [ht] at h

theorem fractional_akiyama_watanabe_false :
    ∃ G : SimpleGraph (Fin 12), StraightLinePlanar G ∧
      (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧
      (8/5:ℝ) < sourceFractionalVertexArboricity G := by
  exact ⟨baseGraph,baseGraph_planar,base_graph_triangle_free,
    lt_of_lt_of_le (by norm_num) base_arboricity_lower⟩

theorem fractional_akiyama_watanabe_quantitative :
    ∃ G : SimpleGraph (Fin 12), StraightLinePlanar G ∧
      (∃ c : Fin 12 → Bool, ∀ a b, G.Adj a b → c a ≠ c b) ∧
      (37/23:ℝ) ≤ sourceFractionalVertexArboricity G := by
  exact ⟨baseGraph,baseGraph_planar,⟨baseColor,base_adj_color⟩,base_arboricity_lower⟩

end FractionalForest
#print axioms FractionalForest.fractional_akiyama_watanabe_false
#print axioms FractionalForest.fractional_akiyama_watanabe_quantitative
