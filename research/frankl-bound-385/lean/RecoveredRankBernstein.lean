import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Polynomial Finset Set
open scoped Polynomial
namespace FranklRecovery.Rank

/-- Probability of selecting k out of n independent Bernoulli(t) bits. -/
def mass (n k : ℕ) (t : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval t
/-- Density of the (k+1)-st rank among n+1 uniform tags. -/
def dens (n k : ℕ) (t : ℝ) : ℝ := (n+1:ℕ)*mass n k t
/-- Left CDF of the cardinality of a Bernoulli(t) submask, i.e. survival of the rank. -/
def survPoly (n k : ℕ) : ℝ[X] := ∑ i ∈ range (k+1), bernsteinPolynomial ℝ (n+1) i
def surv (n k : ℕ) (t : ℝ) : ℝ := (survPoly n k).eval t

theorem mass_eq (n k : ℕ) (t : ℝ) :
    mass n k t = (n.choose k:ℝ)*t^k*(1-t)^(n-k) := by
  simp [mass, bernsteinPolynomial]

theorem mass_nonneg (n k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ mass n k t := by
  rw [mass_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _)) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem dens_nonneg (n k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ dens n k t :=
  mul_nonneg (Nat.cast_nonneg _) (mass_nonneg n k ht)

theorem mass_sum (n : ℕ) (t : ℝ) : ∑ i ∈ range (n+1), mass n i t = 1 := by
  simpa only [mass, Polynomial.eval_finsetSum, Polynomial.eval_one] using
    congrArg (Polynomial.eval t) (bernsteinPolynomial.sum ℝ n)

theorem dens_sum (n : ℕ) (t : ℝ) : ∑ i ∈ range (n+1), dens n i t = (n+1:ℕ) := by
  simp only [dens, ← Finset.mul_sum, mass_sum, mul_one]

theorem surv_eq (n k : ℕ) (t : ℝ) : surv n k t = ∑ i ∈ range (k+1), mass (n+1) i t := by
  simp [surv, survPoly, mass, Polynomial.eval_finsetSum]

theorem surv_derivative (n k : ℕ) :
   (survPoly n k).derivative = -(n+1:ℕ) * bernsteinPolynomial ℝ n k := by
  induction k with
  | zero =>
    simp [survPoly, bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have e : survPoly n (k+1) = survPoly n k + bernsteinPolynomial ℝ (n+1) (k+1) := by
      simp [survPoly, Finset.sum_range_succ]
    rw [e, Polynomial.derivative_add, ih, bernsteinPolynomial.derivative_succ_aux]
    push_cast
    ring

theorem hasDerivAt_surv (n k : ℕ) (t : ℝ) : HasDerivAt (surv n k) (-dens n k t) t := by
  have H := (survPoly n k).hasDerivAt t
  change HasDerivAt (fun x => (survPoly n k).eval x) (-dens n k t) t
  convert H using 1
  simp [surv_derivative, dens, mass]
  ring

theorem surv_zero (n k : ℕ) : surv n k 0 = 1 := by
  simp [surv_eq,mass,bernsteinPolynomial.eval_at_0]
theorem surv_one (n k : ℕ) (hk:k≤n) : surv n k 1 = 0 := by
  rw [surv_eq]
  apply Finset.sum_eq_zero
  intro i hi
  have h : i ≠ n+1 := by have := Finset.mem_range.mp hi; omega
  simp [mass,bernsteinPolynomial.eval_at_1,h]

theorem early_identity (n k : ℕ) (hk:k≤n) (t:ℝ) :
   ((n+1-k:ℕ):ℝ)*mass (n+1) k t = (1-t)*dens n k t := by
  have e : n+1-k = n-k+1 := by omega
  have h : (n.choose k:ℝ)*(n+1:ℕ) = ((n+1).choose k:ℝ)*(n+1-k:ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  rw [dens, mass_eq, mass_eq, e, pow_succ]
  rw [e] at h
  linear_combination -(t^k*(1-t)^(n-k)*(1-t))*h

#print axioms hasDerivAt_surv
#print axioms early_identity
end FranklRecovery.Rank
