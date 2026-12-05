module
public import TailRampGrid
public import TailWeight

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory
open scoped Classical BigOperators Topology Polynomial

/-- The sharp weighted finite-grid rarity bound: an actual bad cell is
covered by the strict tails of two fixed admissible interpolation
polynomials, rather than by an x-dependent polynomial. -/
theorem row_weighted_bad_bound :
    ∃ C:ℝ, 0<C ∧ ∀ {n:ℕ} (R:Row n)(hn:0<n) {A Δ:ℝ}
      (hA:0<A)(hΔ:0<Δ)(hΔ1:Δ≤1) (j:ℕ)(hj:0<j),
      (∫ x in scaleBad R (Real.pi*A/2) Δ j, scaleWeight R Δ j x) ≤
        C * rowTail R A * Real.exp (scaleL Δ j) / scaleL Δ j := by
  refine ⟨55296,by norm_num,?_⟩
  intro n R hn A Δ hA hΔ hΔ1 j hj
  have hgrid:=row_weighted_bad_grid R hn hA hΔ j hj
  have hweight:=scale_weight_integral_bound R hn hΔ hΔ1 hj
  apply hgrid.trans
  calc
    _ ≤ (288*rowTail R A*Real.exp (scaleL Δ j))*(192/scaleL Δ j) :=
      mul_le_mul_of_nonneg_left hweight
        (mul_nonneg (mul_nonneg (by norm_num) (rowTail_nonneg hn R A)) (Real.exp_pos _).le)
    _ = _ := by ring

#print axioms row_weighted_bad_bound
#print axioms row_unweighted_bad_bound
end Erdos1968Tail
