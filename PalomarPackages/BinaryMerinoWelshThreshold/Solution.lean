module
public import MonotoneAxis
public import ScalarGrowth
@[expose] public section
namespace BinaryMW
open Finset Module Submodule Classical
noncomputable section

/-- For each parameter y in the entire interval below the sharp general-matroid threshold,
there is one loopless, coloopless binary matroid which fails the multiplicative inequality
for every nonnegative parameter at most y. -/
theorem binary_merino_welsh_sharp_lower (y:ℝ) (hy:2≤y) (hc:y^3<9*(y-1)) :
    ∃ n:ℕ, ∃ M:Matroid (Fin n × Bool), binaryRep M ∧ admissible M ∧
      ∀ x:ℝ,0≤x→x≤y→tutte M x 0*tutte M 0 x < (tutte M 1 1)^2 := by
  have h3:y≤3:=by
    by_contra! h
    have hsq:9≤y*y:=by nlinarith
    have hp:=mul_le_mul_of_nonneg_left hsq (show 0≤y by linarith)
    nlinarith
  have hp:0<growth y:=lt_of_lt_of_le (by norm_num) (growth_ge_eight hy)
  have hp9:growth y<9:=(div_lt_iff₀ (by linarith : 0<y-1)).mpr hc
  obtain ⟨m,hm,hg⟩:=exists_m_growth (growth y) hp hp9
  obtain ⟨A,hA,hV,hB,hL,hR⟩:=exists_good_nonzero_columns m hm hy h3
  refine ⟨3*m,doubled A,doubled_rep A,doubled_admissible A hA,?_⟩
  intro x hx hxy
  exact (axis_product_bound_interval A hV hy hx hxy hL hR).trans_lt (hg.trans_le (bases_lower_square A hV hB))

#print axioms binary_merino_welsh_sharp_lower
end
end BinaryMW
