module
public import MomentLowerChebU
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Polynomial Polynomial.Chebyshev Real Set MeasureTheory intervalIntegral
namespace WangMomentSharp

theorem polyU_nonneg (n:ℕ) {x:ℝ} (hx:1≤x) : 0≤(polyU n).eval x := by
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h]
    simp [polyU]
    positivity
  · let t:=arcosh x
    have ht:0<t:=arcosh_pos h
    have hcosh:cosh t=x:=cosh_arcosh hx
    have hh:=U_real_cosh t (n:ℤ)
    rw [hcosh] at hh
    change (polyU n).eval x * sinh t = _ at hh
    have hh0:0≤sinh (((n:ℝ)+1)*t):=sinh_nonneg_iff.mpr (by positivity)
    push_cast at hh
    exact nonneg_of_mul_nonneg_left (by rw [hh]; exact hh0) (sinh_pos_iff.mpr ht)

theorem polyU_integral (n:ℕ) (t:ℝ) :
    (∫ x in (1:ℝ)..cosh t, (polyU n).eval x)=
      (cosh (((n:ℝ)+1)*t)-1)/((n:ℝ)+1) := by
  let p:=T ℝ (n+1:ℕ)
  have hp : p.derivative = C ((n:ℝ)+1) * polyU n := by
    dsimp[p,polyU]
    rw [T_derivative_eq_U]
    have ha : ((n:ℤ)+1)-1=n := by omega
    rw [ha]
    norm_cast
  have hi := integral_deriv_eq_sub (f:=fun x:ℝ=>p.eval x) (a:=1) (b:=cosh t)
    (fun x _=>p.differentiableAt) (by change IntervalIntegrable (fun x : ℝ => deriv (fun y : ℝ => p.eval y) x) volume 1 (cosh t); simpa only [p.deriv] using (p.derivative.continuous.intervalIntegrable (μ:=volume) 1 (cosh t)))
  simp only [p.deriv,hp,eval_mul,eval_C,intervalIntegral.integral_const_mul] at hi
  simp only [p,T_real_cosh,T_eval_one] at hi
  push_cast at hi
  apply (eq_div_iff (by positivity : (n:ℝ)+1≠0)).2
  linarith

theorem harmonic_upper (n:ℕ) (hn:0<n) :
    ∑ j∈Finset.range n, (1:ℝ)/(j+1:ℕ) ≤ 1+Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0:n=0
    · subst n
      norm_num
    · have hnR:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn0
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnR (by positivity : 0<(n:ℝ)+1))
      rw [Real.log_div hnR.ne' (by positivity : (n:ℝ)+1≠0)] at h1
      have hrat:(n:ℝ)/((n:ℝ)+1)-1= -1/((n:ℝ)+1) := by field_simp;ring
      rw [hrat,neg_div] at h1
      rw [Finset.sum_range_succ]
      push_cast
      have hh:=ih (Nat.pos_of_ne_zero hn0)
      push_cast at hh
      linarith

theorem exterior_L1 (p:ℝ[X]) (n:ℕ) (hd:p.natDegree≤n) (t:ℝ) (ht:0≤t) :
    (∫ x in 1..cosh t, |p.eval x|)≤
      (2/π)*(1+Real.log (n+1:ℕ))*Real.exp (((n:ℝ)+1)*t)*
        (∫ x in (-1:ℝ)..1, |p.eval x|) := by
  obtain ⟨c,hc⟩:=polyU_expand n p hd
  let M:ℝ := (2/π)*(∫ x in (-1:ℝ)..1, |p.eval x|)
  have hI:0≤(∫ x in (-1:ℝ)..1, |p.eval x|):=integral_nonneg (by norm_num) (fun _ _=>abs_nonneg _)
  have hM:0≤M:= mul_nonneg (by positivity) hI
  have hcosh:1≤cosh t:=one_le_cosh _
  have hpoint x (hx:x∈Icc 1 (cosh t)) : |p.eval x| ≤
      M*∑ j∈Finset.range (n+1),(polyU j).eval x := by
    rw [hc,eval_finsetSum,Finset.mul_sum]
    calc
      _ ≤ ∑ j∈Finset.range (n+1),|eval x (C (c j)*polyU j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (polyU_nonneg j hx.1)]
        exact mul_le_mul_of_nonneg_right (abs_integral_polyU_coeff n p c hc j (by have hh:=Finset.mem_range.mp hj; omega : j≤n)) (polyU_nonneg j hx.1)
  have h1:=integral_mono_on hcosh (p.continuous.abs.intervalIntegrable (μ:=volume) 1 (cosh t))
    ((by fun_prop : Continuous (fun x:ℝ=>M*∑j∈Finset.range (n+1),(polyU j).eval x)).intervalIntegrable (μ:=volume) 1 (cosh t)) hpoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum] at h1
  · simp_rw [polyU_integral] at h1
    have hsum : (∑ j∈Finset.range (n+1), (cosh (((j:ℝ)+1)*t)-1)/((j:ℝ)+1)) ≤
      Real.exp (((n:ℝ)+1)*t) * (1+Real.log (n+1:ℕ)) := by
      calc
        _ ≤ ∑ j∈Finset.range (n+1), Real.exp (((n:ℝ)+1)*t)*(1/((j:ℝ)+1)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn : (j:ℝ)≤n:=by exact_mod_cast (show j≤n by simpa using hj)
          have harg:((j:ℝ)+1)*t≤((n:ℝ)+1)*t:=mul_le_mul_of_nonneg_right (by linarith) ht
          have harg0:0≤((j:ℝ)+1)*t:=by positivity
          have hcos:cosh (((j:ℝ)+1)*t)≤exp (((j:ℝ)+1)*t):=by
            rw [Real.cosh_eq]
            have hh:=Real.exp_le_exp.mpr (show -(((j:ℝ)+1)*t)≤((j:ℝ)+1)*t by linarith)
            linarith
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith [hcos,Real.exp_le_exp.mpr harg]) (by positivity)
        _ ≤ _ := by
          rw [←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Nat.cast_add,Nat.cast_one] using harmonic_upper (n+1) (by omega)) (Real.exp_nonneg _)
    have h2:=mul_le_mul_of_nonneg_left hsum hM
    dsimp[M] at h1 h2
    calc
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by ring
  · intro j hj
    exact (polyU j).continuous.intervalIntegrable ..

#print axioms exterior_L1
end WangMomentSharp
