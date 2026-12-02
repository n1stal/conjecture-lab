module
public import FMPPair
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Polynomial Finset
open MeasureTheory
namespace FMPAlgebra

noncomputable def realEval (P:ℚ[X])(x:ℝ):ℝ := (P.map (Rat.castHom ℝ)).eval x

theorem realEval_continuous (P:ℚ[X]): Continuous (realEval P) :=
  Polynomial.continuous _
theorem realEval_add (P Q:ℚ[X])(x:ℝ):realEval (P+Q) x=realEval P x+realEval Q x := by
  simp [realEval]
theorem realEval_sub (P Q:ℚ[X])(x:ℝ):realEval (P-Q) x=realEval P x-realEval Q x := by
  simp [realEval]
theorem realEval_mul (P Q:ℚ[X])(x:ℝ):realEval (P*Q) x=realEval P x*realEval Q x := by
  simp [realEval]
theorem realEval_pow (P:ℚ[X])(n:ℕ)(x:ℝ):realEval (P^n) x=(realEval P x)^n := by
  simp [realEval]
theorem realEval_C (c:ℚ)(x:ℝ):realEval (C c) x=(c:ℝ) := by simp [realEval]
theorem realEval_X (x:ℝ):realEval X x=x := by simp [realEval]
theorem realEval_one (x:ℝ):realEval 1 x=1 := by simp [realEval]
theorem realEval_sum {ι:Type*}(s:Finset ι)(P:ι→ℚ[X])(x:ℝ):
    realEval (∑i∈s,P i) x=∑i∈s,realEval (P i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realEval]
  | insert a s ha ih => simp [ha,realEval_add,ih]

theorem uniMoment_integral (a:ℕ)(ha:0<a)(P:ℚ[X]):
    (uniMoment a P:ℝ) = (a:ℝ)*∫ x in (0:ℝ)..1,x^(a-1)*realEval P x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Rat.cast_add,hP,hQ,← mul_add]
    congr 1
    simp_rw [realEval_add,mul_add]
    rw [intervalIntegral.integral_add]
    · exact ((continuous_id.pow _).mul (realEval_continuous P)).intervalIntegrable _ _
    · exact ((continuous_id.pow _).mul (realEval_continuous Q)).intervalIntegrable _ _
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,uniMoment_C_X]
    simp_rw [realEval_mul,realEval_C,realEval_pow,realEval_X]
    push_cast
    have h : ∀ x:ℝ, x^(a-1)*((c:ℝ)*x^k)=(c:ℝ)*x^(a-1+k) := by
      intro x
      rw [pow_add]
      ring
    simp_rw [h,intervalIntegral.integral_const_mul,integral_pow]
    simp only [one_pow,zero_pow (by omega: a-1+k+1≠0),sub_zero]
    push_cast [Nat.cast_sub (show 1≤a by omega)]
    ring

theorem beta_raw_integral (b r:ℕ):
    ∫ x in (0:ℝ)..1,x^r*(1-x)^b =
      (r.factorial:ℝ)*(b.factorial:ℝ)/(r+b+1).factorial := by
  have h := uniMoment_integral (r+1) (by omega) (((1:ℚ[X])-X)^b)
  rw [uniMoment_difference _ _ (by omega),Nat.add_sub_cancel_right] at h
  simp_rw [realEval_pow,realEval_sub,realEval_one,realEval_X] at h
  rw [Nat.factorial_succ r,show r+1+b=r+b+1 by omega] at h
  push_cast at h
  have h1:(r:ℝ)+1≠0 := by positivity
  have h2:((r+b+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (r+b+1)
  apply (mul_left_cancel₀ h1)
  linear_combination -h

noncomputable def betaMean (b r:ℕ): ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun k => betaMom b r k • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

theorem betaMean_C_X (b r k:ℕ)(c:ℚ):
    betaMean b r (C c*X^k)=c*betaMom b r k := by
  rw [C_mul_X_pow_eq_monomial]
  simp [betaMean,Polynomial.lsum_apply,Polynomial.sum_monomial_index,mul_comm]

noncomputable def betaNorm (b r:ℕ):ℝ :=
    (r.factorial:ℝ)*(b.factorial:ℝ)/(r+b+1).factorial

theorem betaNorm_pos (b r:ℕ):0<betaNorm b r := by
  unfold betaNorm
  positivity

theorem betaMean_integral (b r:ℕ)(P:ℚ[X]):
    (betaMean b r P:ℝ)*betaNorm b r =
      ∫ x in (0:ℝ)..1,x^r*(1-x)^b*realEval P x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Rat.cast_add,add_mul,hP,hQ]
    simp_rw [realEval_add,mul_add]
    rw [intervalIntegral.integral_add]
    · exact (((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
        (realEval_continuous P)).intervalIntegrable _ _
    · exact (((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul
        (realEval_continuous Q)).intervalIntegrable _ _
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,betaMean_C_X,betaMom_simp]
    simp_rw [realEval_mul,realEval_C,realEval_pow,realEval_X]
    push_cast
    have h:∀x:ℝ, x^r*(1-x)^b*((c:ℝ)*x^k)=(c:ℝ)*(x^(r+k)*(1-x)^b) := by
      intro x
      rw [pow_add]
      ring
    simp_rw [h,intervalIntegral.integral_const_mul,beta_raw_integral]
    unfold betaNorm
    have h1:(r.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
    have h2:((r+b+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (r+b+1)
    have h3:((r+k+b+1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (r+k+b+1)
    rw [show b+r+1=r+b+1 by omega,show r+b+1+k=r+k+b+1 by omega]
    field_simp

theorem betaMean_nonneg (b r:ℕ)(P:ℚ[X])
    (h:∀ x:ℝ,0≤x→x≤1→0≤realEval P x):0≤betaMean b r P := by
  have hi := betaMean_integral b r P
  have hnon : 0≤∫x in (0:ℝ)..1,x^r*(1-x)^b*realEval P x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)) (h x hx.1 hx.2)
  rw [← hi] at hnon
  exact_mod_cast nonneg_of_mul_nonneg_left hnon (betaNorm_pos b r)

#print axioms betaMean_nonneg
end FMPAlgebra
