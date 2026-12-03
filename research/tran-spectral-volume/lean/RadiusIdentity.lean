module
public import ConeBridge

@[expose] public section
open Matrix Finset
open scoped Kronecker ComplexConjugate ComplexOrder BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section

theorem hsNormSq_sum {K : Type*} [Fintype K] (X : Matrix K K ℂ) :
    (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X i j‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  change (conj (X i j) * X i j).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem hsDistance_scalar_center {K : Type*} [Fintype K] [DecidableEq K]
    {X : Matrix K K ℂ} (hh : X.IsHermitian) (ht : X.trace=1) (c : ℝ) :
    (∑ i, ∑ j, ‖(X - (c:ℂ) • 1) i j‖^2) =
      purity X - 2*c + (Fintype.card K:ℝ)*c^2 := by
  have hy : ((c:ℂ) • (1 : Matrix K K ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian; simp
  rw [← hsNormSq_sum,(hh.sub hy).eq,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re]
  simp only [smul_mul_assoc,mul_smul_comm,mul_one,one_mul,trace_smul,Matrix.trace_one,ht,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,sub_zero,mul_one]
  change purity X-c-(c-c*(c*(Fintype.card K:ℝ))) = _
  ring

theorem within_scaled_ball_of_purity {K : Type*} [Fintype K] [DecidableEq K] {X : Matrix K K ℂ}
    (hh : X.IsHermitian) (ht : X.trace=1) (hd : 1 < (Fintype.card K:ℝ))
    (hp : purity X ≤ ((Fintype.card K:ℝ) - 1)⁻¹) :
    (∑ i, ∑ j, ‖(X - (((Fintype.card K:ℝ)-1)⁻¹:ℂ) • 1) i j‖^2) ≤
      (((Fintype.card K:ℝ)-1)⁻¹)^2 := by
  let d : ℝ := Fintype.card K
  have hd' : d-1 ≠ 0 := by dsimp [d]; linarith
  have he : (((d-1)⁻¹:ℝ):ℂ) = (((Fintype.card K:ℝ)-1)⁻¹:ℂ) := by simp [d]
  rw [← he,hsDistance_scalar_center hh ht]
  have hit : (d-1)*(d-1)⁻¹ = 1 := mul_inv_cancel₀ hd'
  have hc : (d-1)*((d-1)⁻¹)^2 = (d-1)⁻¹ := by
    rw [pow_two,←mul_assoc,hit,one_mul]
  change purity X - 2*(d-1)⁻¹ + d*((d-1)⁻¹)^2 ≤ ((d-1)⁻¹)^2
  change purity X ≤ (d-1)⁻¹ at hp
  nlinarith only [hp,hc]

#print axioms within_scaled_ball_of_purity
end
end PPTBoundary
