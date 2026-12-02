module
public import QHitMainStep
@[expose] public section
namespace QHit
open Polynomial Finset Classical
open scoped BigOperators
noncomputable section
universe u v
variable {K:Type u} [Field K] [Fintype K]

theorem quotientPoly_nonneg_of_rowPoly {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]
    {m:ℕ} (U:Fin m→Submodule K V) (v:V) (hv:v≠0)
    (h : letI := quotientFintype (K:=K) v; CoeffNonneg (rowPoly (imageRows U v))) :
    CoeffNonneg (quotientPoly U v) := by
  let := quotientFintype (K:=K) v
  intro i
  unfold quotientPoly
  rw [finsetSum_coeff]
  rw [sum_rows_quot U v (fun b =>
    ((weight (Fintype.card K) (Module.finrank K V-1) (rowRank b)).comp
      (C ((Fintype.card K:ℚ)⁻¹)*X)).coeff i)]
  simp_rw [coeff_comp_scale]
  rw [←sum_mul]
  have hnonneg : 0 ≤ ∑ b:Rows (imageRows U v),
      (weight (Fintype.card K) (Module.finrank K V-1) (rowRank b)).coeff i := by
    rw [←finrank_quot v hv,←finsetSum_coeff]
    exact h i
  exact nsmul_nonneg (mul_nonneg hnonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) _)) _

/-- The normalized rank transform has nonnegative coefficients for every list of
linear row subspaces, provided the list length does not exceed the ambient dimension. -/
theorem rowPoly_nonnegative (m:ℕ) :
    ∀ {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]
      (U:Fin m→Submodule K V), m≤Module.finrank K V → CoeffNonneg (rowPoly U) := by
  induction m with
  | zero =>
      intro V _ _ _ U _
      rw [rowPoly_empty]
      exact coeffNonneg_one
  | succ m ih =>
      intro V _ _ _ U hm
      have hlt : m<Module.finrank K V := by omega
      have hq := weight_den_pos (q:=Fintype.card K) (n:=Module.finrank K V) (r:=0)
        Fintype.one_lt_card (by omega)
      apply coeffNonneg_of_C_mul (show 0<(Fintype.card K:ℚ)^Module.finrank K V-1 by simpa using hq)
      rw [rowPoly_step U hlt]
      apply coeffNonneg_sum
      intro w _
      by_cases hw:w=0
      · simp only [hw,ite_true]
        exact coeffNonneg_zero
      · have hrest : CoeffNonneg (quotientPoly (tail U) w) := by
          apply quotientPoly_nonneg_of_rowPoly (tail U) w hw
          let := quotientFintype (K:=K) w
          apply ih (imageRows (tail U) w)
          rw [finrank_quot w hw]
          omega
        rw [ite_eq_right hw]
        by_cases hmem:w∈U 0
        · simp only [hmem,ite_true]
          exact coeffNonneg_X_mul hrest
        · simp only [hmem,ite_false]
          exact hrest

#print axioms rowPoly_nonnegative
end
end QHit
