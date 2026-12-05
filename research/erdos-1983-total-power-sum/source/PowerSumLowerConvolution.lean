module
public import PowerSumNewton
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option maxHeartbeats 300000
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

/-- A finite convolution majorant, with no power-series convergence premise. -/
theorem finite_convolution_sum_le (M A B : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hf0 : ∀ k, A ≤ k → f k = 0)
    (hg0 : ∀ k, B ≤ k → g k = 0) :
    (∑ j ∈ range M, ∑ p ∈ antidiagonal j, f p.1 * g p.2) ≤
      (∑ k ∈ range A, f k) * (∑ l ∈ range B, g l) := by
  let d : ℕ → Finset (ℕ × ℕ) := fun j =>
    (antidiagonal j).filter (fun p => p.1 < A ∧ p.2 < B)
  have hd : ∀ j, (∑ p ∈ antidiagonal j, f p.1 * g p.2) =
      ∑ p ∈ d j, f p.1 * g p.2 := by
    intro j
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hp'
    have hnot : ¬ (p.1 < A ∧ p.2 < B) := by
      intro h
      exact hp' (Finset.mem_filter.mpr ⟨hp,h⟩)
    by_cases ha : p.1 < A
    · have hb : B ≤ p.2 := Nat.le_of_not_gt (fun h => hnot ⟨ha,h⟩)
      rw [hg0 _ hb, mul_zero]
    · rw [hf0 _ (Nat.le_of_not_gt ha), zero_mul]
  have hp : Set.PairwiseDisjoint (↑(range M) : Set ℕ) d := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro p hpj hpk
    have h1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hpj).1
    have h2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hpk).1
    exact hjk (h1.symm.trans h2)
  have hs : (range M).biUnion d ⊆ (range A).product (range B) := by
    intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    have h := (Finset.mem_filter.mp hpj).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1,Finset.mem_range.mpr h.2⟩
  calc
    _ = ∑ j ∈ range M, ∑ p ∈ d j, f p.1 * g p.2 :=
      Finset.sum_congr rfl (fun j _ => hd j)
    _ = ∑ p ∈ (range M).biUnion d, f p.1 * g p.2 := (Finset.sum_biUnion hp).symm
    _ ≤ ∑ p ∈ (range A).product (range B), f p.1 * g p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (hf _) (hg _))
    _ = ∑ k ∈ range A, ∑ l ∈ range B, f k * g l :=
      Finset.sum_finset_product' ((range A).product (range B)) (range A)
        (fun _ => range B) (fun p => Finset.mem_product) (f:=fun k l => f k * g l)
    _ = _ := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

theorem recipCoeff_zero_high {n : ℕ} (z : Fin n → ℂ) {k : ℕ} (hk : n < k) :
    (recipPolynomial z).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((recipPolynomial_degree z).trans_lt hk)

theorem derivativeCoeff_zero_high {n : ℕ} (z : Fin n → ℂ) {k : ℕ} (hk : n ≤ k) :
    (sumDerivative z).coeff k = 0 := by rw [sumDerivative_coeff, ite_eq_right (Nat.not_lt.mpr hk)]

theorem sumDerivative_abs_sum {n : ℕ} (z : Fin n → ℂ) :
    (∑ k ∈ range n, ‖(sumDerivative z).coeff k‖) = powerTotal z := by
  unfold powerTotal
  apply Finset.sum_congr rfl
  intro k hk
  rw [sumDerivative_coeff, ite_eq_left (Finset.mem_range.mp hk)]

theorem convolution_coeff_norm_le (P Q : ℂ[X]) (j : ℕ) :
    ‖(P*Q).coeff j‖ ≤ ∑ p ∈ antidiagonal j, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
  rw [Polynomial.coeff_mul]
  exact (norm_sum_le _ _).trans (by simp only [norm_mul, le_rfl])

theorem newton_coeff_norm_le {n : ℕ} (z : Fin n → ℂ) {j : ℕ} (hj : j < n) :
    ((j+1:ℕ):ℝ)*‖(recipPolynomial z).coeff (j+1)‖ ≤
      ∑ p ∈ antidiagonal j, ‖(sumDerivative z).coeff p.1‖ *
        ‖(recipPolynomial z).coeff p.2‖ := by
  have h := newton_remainder_low z j hj
  rw [Polynomial.coeff_add] at h
  have he := eq_neg_of_add_eq_zero_left h
  calc
    _ = ‖(recipPolynomial z).derivative.coeff j‖ := by
      have hcast : ((j+1:ℕ):ℂ) = (j:ℂ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      rw [Polynomial.coeff_derivative, ← hcast, norm_mul, Complex.norm_natCast]
      ring
    _ = ‖(sumDerivative z * recipPolynomial z).coeff j‖ := by rw [he,norm_neg]
    _ ≤ _ := convolution_coeff_norm_le _ _ _

#print axioms finite_convolution_sum_le
#print axioms newton_coeff_norm_le
end Erdos1983PowerSum
