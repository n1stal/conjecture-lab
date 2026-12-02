module
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

open Polynomial
namespace FerroniIndependence

noncomputable def laguerre (p : ℝ[X]) (x : ℝ) : ℝ := (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x

theorem laguerre_mul (p q : ℝ[X]) (x : ℝ) : laguerre (p*q) x = (q.eval x)^2 * laguerre p x + (p.eval x)^2 * laguerre q x := by
  simp [laguerre, derivative_mul]
  ring

theorem laguerre_split {p : ℝ[X]} (hp : p.Splits) (x : ℝ) : 0 ≤ laguerre p x := by
  induction hp using Submonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp [laguerre]
  | one => simp [laguerre]
  | mul p q _ _ hp hq =>
    rw [laguerre_mul]
    positivity

theorem split_reverse {p : ℝ[X]} (hp : p.Splits) : p.reverse.Splits := by
  induction hp using Submonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp
    · rw [reverse_add_C, natDegree_X, pow_one]
      have hx : reverse (X : ℝ[X]) = 1 := by
        calc
          reverse (X : ℝ[X]) = reverse (1 : ℝ[X]) := by simpa only [mul_one] using (reverse_X_mul (1 : ℝ[X]))
          _ = 1 := by rw [← map_one C, reverse_C, map_one]
      rw [hx]
      apply Splits.of_natDegree_le_one
      exact natDegree_add_le_of_degree_le (by simp) (by simpa [← C_mul_X_pow_eq_monomial] using (natDegree_monomial_le (m := 1) (a := a)))
  | one => rw [← map_one C, reverse_C]; exact Polynomial.Splits.C (1 : ℝ)
  | mul p q _ _ hp hq => rw [reverse_mul_of_domain]; exact hp.mul hq

end FerroniIndependence
