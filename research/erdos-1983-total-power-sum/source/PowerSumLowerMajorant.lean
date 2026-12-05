module
public import PowerSumLowerConvolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1983PowerSum
open Polynomial Finset Set
open scoped BigOperators Classical

def coeffMajorant {n : ℕ} (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  ‖(recipPolynomial z).coeff 0‖ +
    ∑ j ∈ range n, ‖(recipPolynomial z).coeff (j+1)‖*t^(j+1)

def coeffMajorantDeriv {n : ℕ} (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, ((j+1:ℕ):ℝ)*‖(recipPolynomial z).coeff (j+1)‖*t^j

theorem coeffMajorant_sum {n : ℕ} (z : Fin n → ℂ) (t : ℝ) :
    coeffMajorant z t = ∑ j ∈ range (n+1), ‖(recipPolynomial z).coeff j‖*t^j := by
  unfold coeffMajorant
  rw [Finset.sum_range_succ']
  simp [add_comm]

theorem coeffMajorant_nonneg {n : ℕ} (z : Fin n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ coeffMajorant z t := by
  rw [coeffMajorant_sum]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem coeffMajorant_at_zero {n : ℕ} (z : Fin n → ℂ) : coeffMajorant z 0 = 1 := by
  unfold coeffMajorant
  simp [recipPolynomial_coeff_zero]

theorem coeffMajorant_hasDerivAt {n : ℕ} (z : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (coeffMajorant z) (coeffMajorantDeriv z t) t := by
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ range n, ‖(recipPolynomial z).coeff (j+1)‖*x^(j+1))
      (coeffMajorantDeriv z t) t := by
    unfold coeffMajorantDeriv
    apply HasDerivAt.fun_sum
    intro j hj
    convert (hasDerivAt_pow (j+1) t).const_mul ‖(recipPolynomial z).coeff (j+1)‖ using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  exact hsum.const_add _

theorem coeffMajorant_deriv_le {n : ℕ} (z : Fin n → ℂ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    coeffMajorantDeriv z t ≤ powerTotal z * coeffMajorant z t := by
  let f : ℕ → ℝ := fun k => ‖(sumDerivative z).coeff k‖ * t^k
  let g : ℕ → ℝ := fun l => ‖(recipPolynomial z).coeff l‖ * t^l
  have hf : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
  have hg : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; positivity
  have hf0 : ∀ k, n ≤ k → f k = 0 := by
    intro k hk
    simp [f, derivativeCoeff_zero_high z hk]
  have hg0 : ∀ k, n+1 ≤ k → g k = 0 := by
    intro k hk
    simp [g, recipCoeff_zero_high z (show n < k by omega)]
  have hconv : (∑ j ∈ range n, ∑ p ∈ antidiagonal j, f p.1 * g p.2) ≤
      (∑ k ∈ range n, f k) * (∑ l ∈ range (n+1), g l) :=
    finite_convolution_sum_le n n (n+1) f g hf hg hf0 hg0
  have hstep : coeffMajorantDeriv z t ≤
      ∑ j ∈ range n, ∑ p ∈ antidiagonal j, f p.1*g p.2 := by
    unfold coeffMajorantDeriv
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_right (newton_coeff_norm_le z (Finset.mem_range.mp hj))
      (pow_nonneg ht j)
    rw [Finset.sum_mul] at h
    refine h.trans_eq (Finset.sum_congr rfl ?_)
    intro p hp
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    dsimp [f,g]
    ring
  have hfs : (∑ k ∈ range n, f k) ≤ powerTotal z := by
    rw [← sumDerivative_abs_sum]
    apply Finset.sum_le_sum
    intro k hk
    dsimp [f]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht ht1 (n:=k)) (norm_nonneg ((sumDerivative z).coeff k))
  have hgs : (∑ l ∈ range (n+1), g l) = coeffMajorant z t :=
    (coeffMajorant_sum z t).symm
  rw [hgs] at hconv
  exact hstep.trans (hconv.trans (mul_le_mul_of_nonneg_right hfs (coeffMajorant_nonneg z ht)))

/-- The coefficient norm of the actual reciprocal polynomial is bounded by
the exponential of the actual total modulus of its first n power sums. -/
theorem coeffMajorant_one_le {n : ℕ} (z : Fin n → ℂ) :
    coeffMajorant z 1 ≤ Real.exp (powerTotal z) := by
  let S := powerTotal z
  let F : ℝ → ℝ := fun t => Real.exp (-S*t) * coeffMajorant z t
  have hF : ∀ t : ℝ, HasDerivAt F
      (Real.exp (-S*t)*(coeffMajorantDeriv z t-S*coeffMajorant z t)) t := by
    intro t
    have he := (((hasDerivAt_id t).const_mul (-S)).exp).mul (coeffMajorant_hasDerivAt z t)
    convert he using 1
    · funext y
      rfl
    · simp only [id_eq,mul_one]
      ring
  have hm : AntitoneOn F (Set.Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)).continuousOn
    · exact (show Differentiable ℝ F from fun t => (hF t).differentiableAt).differentiableOn
    · intro t ht
      have ht' : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
      rw [(hF t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (coeffMajorant_deriv_le z ht'.1 ht'.2))
  have he := hm (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by norm_num) zero_le_one
  change Real.exp (-S*1)*coeffMajorant z 1 ≤
    Real.exp (-S*0)*coeffMajorant z 0 at he
  rw [mul_one, mul_zero, Real.exp_zero, coeffMajorant_at_zero, one_mul, Real.exp_neg] at he
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos S).le
  have hne : Real.exp S ≠ 0 := (Real.exp_pos S).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at hh
  exact hh

#print axioms coeffMajorant_one_le
end Erdos1983PowerSum
