module
public import PowerSumLowerMajorant
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

def newtonRemainder {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  (recipPolynomial z).derivative + sumDerivative z * recipPolynomial z

theorem sumDerivative_degree {n : ℕ} (z : Fin n → ℂ) :
    (sumDerivative z).natDegree ≤ n := by
  unfold sumDerivative
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hk).le

theorem newtonRemainder_degree {n : ℕ} (z : Fin n → ℂ) :
    (newtonRemainder z).natDegree ≤ n+n := by
  unfold newtonRemainder
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact ((Polynomial.natDegree_derivative_le (recipPolynomial z)).trans
      (Nat.sub_le _ _)).trans ((recipPolynomial_degree z).trans (by omega))
  · exact Polynomial.natDegree_mul_le_of_le (sumDerivative_degree z) (recipPolynomial_degree z)

theorem newtonRemainder_coeff_norm_le {n : ℕ} (z : Fin n → ℂ) (j : ℕ) :
    ‖(newtonRemainder z).coeff j‖ ≤
      ∑ p ∈ antidiagonal j, ‖(sumDerivative z).coeff p.1‖ *
        ‖(recipPolynomial z).coeff p.2‖ := by
  by_cases hj : j < n
  · rw [newtonRemainder, newton_remainder_low z j hj, norm_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have h : (recipPolynomial z).coeff (j+1) = 0 :=
      recipCoeff_zero_high z (by omega)
    unfold newtonRemainder
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative,h,zero_mul,zero_add]
    exact convolution_coeff_norm_le _ _ _

theorem newtonRemainder_eval_le {n : ℕ} (z : Fin n → ℂ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(newtonRemainder z).eval (t:ℂ)‖ ≤
      t^n * (powerTotal z * Real.exp (powerTotal z)) := by
  let f : ℕ → ℝ := fun k => ‖(sumDerivative z).coeff k‖
  let g : ℕ → ℝ := fun k => ‖(recipPolynomial z).coeff k‖
  have hf : ∀ k, 0 ≤ f k := fun k => norm_nonneg _
  have hg : ∀ k, 0 ≤ g k := fun k => norm_nonneg _
  have hf0 : ∀ k, n ≤ k → f k = 0 := by
    intro k hk
    simp [f, derivativeCoeff_zero_high z hk]
  have hg0 : ∀ k, n+1 ≤ k → g k = 0 := by
    intro k hk
    simp [g, recipCoeff_zero_high z (show n < k by omega)]
  have hconv := finite_convolution_sum_le (n+n+1) n (n+1) f g hf hg hf0 hg0
  have hfs : (∑ k ∈ range n, f k) = powerTotal z := sumDerivative_abs_sum z
  have hgs : (∑ k ∈ range (n+1), g k) = coeffMajorant z 1 := by
    rw [coeffMajorant_sum]
    simp [g]
  rw [hfs,hgs] at hconv
  have hR : (newtonRemainder z).natDegree < n+n+1 :=
    Nat.lt_succ_iff.mpr (newtonRemainder_degree z)
  rw [Polynomial.eval_eq_sum_range' hR]
  calc
    _ ≤ ∑ j ∈ range (n+n+1), ‖(newtonRemainder z).coeff j * (t:ℂ)^j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n+n+1), t^n *
          (∑ p ∈ antidiagonal j, f p.1*g p.2) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hlow : j < n
      · have hz : (newtonRemainder z).coeff j = 0 := newton_remainder_low z j hlow
        rw [hz,zero_mul,norm_zero]
        exact mul_nonneg (pow_nonneg ht _) (Finset.sum_nonneg (fun p _ =>
          mul_nonneg (hf _) (hg _)))
      · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
        calc
          _ ≤ ‖(newtonRemainder z).coeff j‖*t^n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht1 (Nat.le_of_not_gt hlow))
              (norm_nonneg _)
          _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (newtonRemainder_coeff_norm_le z j) (pow_nonneg ht _)
    _ = t^n * (∑ j ∈ range (n+n+1), ∑ p ∈ antidiagonal j, f p.1*g p.2) := by
      rw [Finset.mul_sum]
    _ ≤ t^n * (powerTotal z * coeffMajorant z 1) :=
      mul_le_mul_of_nonneg_left hconv (pow_nonneg ht _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (coeffMajorant_one_le z) (powerTotal_nonneg z)) (pow_nonneg ht _)

#print axioms newtonRemainder_eval_le
end Erdos1983PowerSum
