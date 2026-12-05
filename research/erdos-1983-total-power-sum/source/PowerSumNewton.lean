module
public import PowerSumBase
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
set_option maxHeartbeats 300000
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

theorem sumDerivative_coeff {n : ℕ} (z : Fin n → ℂ) (j : ℕ) :
    (sumDerivative z).coeff j = if j < n then powerSum z (j + 1) else 0 := by
  unfold sumDerivative
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < n
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      simp [Ne.symm hkj]
    · intro h
      exact (h (Finset.mem_range.mpr hj)).elim
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := by
      intro h
      subst k
      exact hj (Finset.mem_range.mp hk)
    simp [Ne.symm hkj]

theorem sumDerivative_expansion {n : ℕ} (z : Fin n → ℂ) :
    sumDerivative z = ∑ i : Fin n, C (z i) * ∑ k ∈ range n, (C (z i) * X)^k := by
  unfold sumDerivative
  calc
    _ = ∑ k ∈ range n, ∑ i : Fin n, C (z i^(k+1)) * X^k := by
      simp only [powerSum, map_sum, Finset.sum_mul]
    _ = ∑ i : Fin n, ∑ k ∈ range n, C (z i^(k+1)) * X^k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_succ, map_mul, mul_pow, map_pow]
      ring

def omitPolynomial {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (1 - C (z j) * X)

theorem omitPolynomial_mul {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    (1 - C (z i) * X) * omitPolynomial z i = recipPolynomial z := by
  unfold omitPolynomial recipPolynomial
  exact Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun j : Fin n => (1 : ℂ[X]) - C (z j) * X) (Finset.mem_univ i)

theorem recipPolynomial_derivative_expansion {n : ℕ} (z : Fin n → ℂ) :
    (recipPolynomial z).derivative = ∑ i : Fin n, -C (z i) * omitPolynomial z i := by
  rw [recipPolynomial, Polynomial.derivative_prod_finset]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_C_mul_X, zero_sub]
  change omitPolynomial z i * (-C (z i)) = -C (z i) * omitPolynomial z i
  exact mul_comm _ _

theorem newton_remainder_factor {n : ℕ} (z : Fin n → ℂ) :
    (recipPolynomial z).derivative + sumDerivative z * recipPolynomial z =
    X^n * (∑ i : Fin n, -C (z i^(n+1)) * omitPolynomial z i) := by
  rw [recipPolynomial_derivative_expansion, sumDerivative_expansion, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← omitPolynomial_mul z i]
  have hg : (∑ k ∈ range n, (C (z i)*X)^k) * (1-C (z i)*X) =
      1-(C (z i)*X)^n := geom_sum_mul_neg _ _
  calc
    _ = -C (z i) * omitPolynomial z i +
        C (z i) * ((∑ k ∈ range n, (C (z i)*X)^k) * (1-C (z i)*X)) *
          omitPolynomial z i := by ring
    _ = X^n * (-C (z i^(n+1)) * omitPolynomial z i) := by
      rw [hg, mul_pow, pow_succ, map_mul, map_pow]
      ring

theorem newton_remainder_low {n : ℕ} (z : Fin n → ℂ) (j : ℕ) (hj : j < n) :
    ((recipPolynomial z).derivative + sumDerivative z * recipPolynomial z).coeff j = 0 := by
  rw [newton_remainder_factor, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hj]

theorem newton_rec {n : ℕ} (z : Fin n → ℂ) (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    (j : ℂ) * (recipPolynomial z).coeff j =
      -∑ k ∈ range j, powerSum z (k+1) * (recipPolynomial z).coeff (j-1-k) := by
  have h := newton_remainder_low z (j-1) (by omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_mul] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (sumDerivative z).coeff a * (recipPolynomial z).coeff b) (j-1)] at h
  have hidx : j - 1 + 1 = j := by omega
  have hcast : ((j-1:ℕ):ℂ) + 1 = (j:ℂ) := by exact_mod_cast hidx
  rw [hidx,hcast] at h
  have hsucc : (j-1).succ = j := by omega
  rw [hsucc] at h
  have he : (∑ k ∈ range j, (sumDerivative z).coeff k *
      (recipPolynomial z).coeff (j-1-k)) =
      ∑ k ∈ range j, powerSum z (k+1) * (recipPolynomial z).coeff (j-1-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [sumDerivative_coeff, ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hk) hjn)]
  rw [he] at h
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left h

#print axioms newton_remainder_low
#print axioms newton_rec
end Erdos1983PowerSum
