module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory Set Finset
open scoped BigOperators
namespace WangMomentSharp

variable {I : Type*} [Fintype I]

noncomputable def tailSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Integrable representative of the signed tail, with the finitely many
jump endpoints chosen as right endpoints of half-open intervals. -/
noncomputable def signedTail (v : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Ioc 0 |v i|).indicator (fun _ => tailSign (v i)) t

theorem signed_abs_odd (x : ℝ) (j : ℕ) :
    tailSign x * |x|^(2*j+1) = x^(2*j+1) := by
  by_cases h : 0 ≤ x
  · simp [tailSign, h, abs_of_nonneg h]
  · have h' : x ≤ 0 := le_of_not_ge h
    rw [tailSign, ite_eq_right h, abs_of_nonpos h', pow_add, pow_mul]
    rw [show (-x)^2=x^2 by ring, pow_one]
    rw [pow_add, pow_mul, pow_one]
    ring

theorem tail_integrable (v : I → ℝ) (j : ℕ) :
    Integrable (fun t => t^(2*j)*signedTail v t) volume := by
  classical
  have hfun : (fun t => t^(2*j)*signedTail v t) =
      fun t => ∑ i, (Ioc 0 |v i|).indicator (fun t => tailSign (v i)*t^(2*j)) t := by
    funext t
    unfold signedTail
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : t∈Ioc 0 |v i|
    · simp [Set.indicator_of_mem h, mul_comm]
    · simp [Set.indicator_of_notMem h]
  rw [hfun]
  apply integrable_finsetSum
  intro i hi
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hcont : Continuous (fun t:ℝ=>tailSign (v i)*t^(2*j)) := continuous_const.mul (continuous_id.pow _)
  exact (hcont.intervalIntegrable 0 |v i|).1

theorem tail_integral_exact (v : I → ℝ) (j : ℕ) :
    (∫ t, t^(2*j) * signedTail v t) =
      (∑ i, (v i)^(2*j+1))/((2*j+1:ℕ):ℝ) := by
  classical
  have hfun : (fun t => t^(2*j)*signedTail v t) =
      fun t => ∑ i, (Ioc 0 |v i|).indicator (fun t => tailSign (v i)*t^(2*j)) t := by
    funext t
    unfold signedTail
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : t∈Ioc 0 |v i|
    · simp [Set.indicator_of_mem h, mul_comm]
    · simp [Set.indicator_of_notMem h]
  have hint (i:I) : Integrable ((Ioc (0:ℝ) |v i|).indicator
      (fun t=>tailSign (v i)*t^(2*j))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hcont : Continuous (fun t:ℝ=>tailSign (v i)*t^(2*j)) := continuous_const.mul (continuous_id.pow _)
    exact (hcont.intervalIntegrable 0 |v i|).1
  rw [hfun, integral_finsetSum _ (fun i _=>hint i), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le (abs_nonneg (v i)), integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc, signed_abs_odd]

#print axioms tail_integral_exact
end WangMomentSharp
