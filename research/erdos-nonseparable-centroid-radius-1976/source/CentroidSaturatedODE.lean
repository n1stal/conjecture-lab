module
public import CentroidSaturatedFactor
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial

/-- The squared saturation identity implies the Chebyshev differential equation. -/
theorem saturated_ode (q : ℝ[X]) (n : ℕ) (b : ℝ)
    (hq : q.derivative ≠ 0)
    (he : (X^2-C (b^2))*q.derivative^2 = C ((n:ℝ)^2)*(q^2-1)) :
    (X^2-C (b^2))*q.derivative.derivative+X*q.derivative = C ((n:ℝ)^2)*q := by
  have hh := congrArg Polynomial.derivative he
  simp only [derivative_mul, derivative_sq, derivative_sub, derivative_C, derivative_one,
    derivative_X, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one] at hh
  have hcancel :
      (C (2:ℝ)*q.derivative)*((X^2-C (b^2))*q.derivative.derivative+X*q.derivative) =
      (C (2:ℝ)*q.derivative)*(C ((n:ℝ)^2)*q) := by
    linear_combination hh
  exact mul_left_cancel₀ (mul_ne_zero (by simp) hq) hcancel

/-- Scaling the argument to the unit interval normalizes the differential equation. -/
theorem scale_saturated_ode (q : ℝ[X]) (n : ℕ) (b : ℝ)
    (he : (X^2-C (b^2))*q.derivative.derivative+X*q.derivative = C ((n:ℝ)^2)*q) :
    let P := q.comp (C b*X)
    (X^2-1)*P.derivative.derivative+X*P.derivative = C ((n:ℝ)^2)*P := by
  let P := q.comp (C b*X)
  have h1 : P.derivative=C b*q.derivative.comp (C b*X) := by
    change (q.comp (C b*X)).derivative=_
    rw [derivative_comp,derivative_C_mul_X]
  have h2 : P.derivative.derivative=C b*(C b*q.derivative.derivative.comp (C b*X)) := by
    rw [h1,derivative_C_mul,derivative_comp,derivative_C_mul_X]
  have hh := congrArg (fun p:ℝ[X]=>p.comp (C b*X)) he
  simp only [add_comp,sub_comp,mul_comp,pow_comp,C_comp,X_comp] at hh
  rw [map_pow] at hh
  change (X^2-1)*P.derivative.derivative+X*P.derivative=C ((n:ℝ)^2)*P
  rw [h2,h1]
  dsimp only [P]
  linear_combination hh

/-- Coefficients of the two Euler differential terms. -/
theorem coeff_x_derivative (p : ℝ[X]) (m : ℕ) :
    (X*p.derivative).coeff m=(m:ℝ)*p.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
      rw [coeff_X_mul,coeff_derivative]
      push_cast
      ring

theorem coeff_xsq_derivative_sq (p : ℝ[X]) (m : ℕ) :
    (X^2*p.derivative.derivative).coeff m=(m:ℝ)*((m:ℝ)-1)*p.coeff m := by
  obtain (_|_|m) := m
  · rw [coeff_X_pow_mul']
    simp
  · rw [coeff_X_pow_mul']
    norm_num
  · have h : m+2≥2 := by omega
    rw [coeff_X_pow_mul',if_pos h,show m+2-2=m by omega,
      coeff_derivative,coeff_derivative]
    push_cast
    ring

/-- A nonzero solution of the Chebyshev differential equation cannot have
degree strictly less than its integer spectral parameter. -/
theorem ode_no_lower_degree {n : ℕ} (D : ℝ[X])
    (hd : D.natDegree<n)
    (he : (X^2-1)*D.derivative.derivative+X*D.derivative=C ((n:ℝ)^2)*D) :
    D=0 := by
  by_contra hnz
  let m:=D.natDegree
  have hcoeff : D.coeff m≠0 := by
    change D.coeff D.natDegree≠0
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hnz
  have hz : D.derivative.derivative.coeff m=0 := by
    rw [coeff_derivative,coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (show D.natDegree<m+1+1 by omega),zero_mul,zero_mul]
  have hh := congrArg (fun p:ℝ[X]=>p.coeff m) he
  simp only [sub_mul,coeff_add,coeff_sub,one_mul,coeff_x_derivative,
    coeff_xsq_derivative_sq,coeff_C_mul,hz,sub_zero] at hh
  have hm : (m:ℝ)<n := by exact_mod_cast hd
  have hm0 : 0≤(m:ℝ) := by positivity
  have hnum : (m:ℝ)^2-(n:ℝ)^2≠0 := by nlinarith
  have hzero : ((m:ℝ)^2-(n:ℝ)^2)*D.coeff m=0 := by
    linear_combination hh
  exact hcoeff ((mul_eq_zero.mp hzero).resolve_left hnum)

/-- Exact algebraic differential equation for Mathlib's first-kind polynomial. -/
theorem canonical_cheb_ode (n : ℕ) :
    let T := Polynomial.Chebyshev.T ℝ (n:ℤ)
    (X^2-1)*T.derivative.derivative+X*T.derivative=C ((n:ℝ)^2)*T := by
  let T := Polynomial.Chebyshev.T ℝ (n:ℤ)
  have h := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R:=ℝ) (n:ℤ)
  simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id,
    Int.cast_natCast] at h
  have hcast : C ((n:ℝ)^2) = (n:ℝ[X])^2 := by
    rw [map_pow,C_eq_natCast]
  change (X^2-1)*T.derivative.derivative+X*T.derivative=C ((n:ℝ)^2)*T
  rw [hcast]
  linear_combination -h

/-- Two normalized polynomial solutions with the same top coefficient coincide. -/
theorem ode_eq_cheb {n : ℕ} (hn : 0<n) (P : ℝ[X])
    (hd : P.natDegree=n)
    (he : (X^2-1)*P.derivative.derivative+X*P.derivative=C ((n:ℝ)^2)*P)
    (hP1 : P.eval 1=1) :
    P=Polynomial.Chebyshev.T ℝ (n:ℤ) := by
  let T := Polynomial.Chebyshev.T ℝ (n:ℤ)
  let a := P.coeff n / (2:ℝ)^(n-1)
  have hTn : T.natDegree=n := by simp [T]
  have hTcoeff : T.coeff n=(2:ℝ)^(n-1) := by
    rw [←hTn,coeff_natDegree]
    simp [T]
  have hAn : (C a*T).natDegree≤n := by
    exact (natDegree_C_mul_le _ _).trans_eq hTn
  let D := P-C a*T
  have hDle : D.natDegree≤n := by
    simpa only [max_self] using (natDegree_sub_le_of_le hd.le hAn)
  have hDn : D.coeff n=0 := by
    change (P-C a*T).coeff n=0
    rw [coeff_sub,coeff_C_mul,hTcoeff]
    change P.coeff n-(P.coeff n/(2:ℝ)^(n-1))*(2:ℝ)^(n-1)=0
    rw [div_mul_cancel₀ _ (by positivity),sub_self]
  have hDe : (X^2-1)*D.derivative.derivative+X*D.derivative=C ((n:ℝ)^2)*D := by
    have hT := canonical_cheb_ode n
    change (X^2-1)*T.derivative.derivative+X*T.derivative=C ((n:ℝ)^2)*T at hT
    simp only [D,derivative_sub,derivative_C_mul]
    linear_combination he - C a * hT
  have hD0 : D=0 := by
    by_contra hne
    have hsize : D.natDegree<n := by
      refine lt_of_le_of_ne hDle ?_
      intro heq
      have htop : D.coeff D.natDegree≠0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hne
      exact htop (heq.symm ▸ hDn)
    exact hne (ode_no_lower_degree D hsize hDe)
  have hPT : P=C a*T := sub_eq_zero.mp hD0
  have ha : a=1 := by
    have hx := congrArg (fun p:ℝ[X]=>p.eval 1) hPT
    change P.eval 1=(C a*T).eval 1 at hx
    rw [hP1,eval_mul,eval_C,show T.eval 1=1 from Polynomial.Chebyshev.T_eval_one ℝ _,mul_one] at hx
    exact hx.symm
  simpa [ha,T] using hPT

end Erdos1976Centroid
