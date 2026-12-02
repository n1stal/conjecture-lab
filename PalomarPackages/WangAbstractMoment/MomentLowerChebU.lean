module
public import MomentNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

@[expose] public section
open Polynomial Polynomial.Chebyshev Real Set MeasureTheory intervalIntegral
namespace WangMomentSharp

noncomputable def polyU (n:ℕ) : ℝ[X] := U ℝ n

theorem polyU_degree (n:ℕ) : (polyU n).natDegree=n := natDegree_U_natCast ℝ n

theorem polyU_coeff_top (n:ℕ) : (polyU n).coeff n=2^n := by
  calc
    (polyU n).coeff n = (polyU n).coeff (polyU n).natDegree := by rw [polyU_degree]
    _ = 2^n := by rw [coeff_natDegree]; exact leadingCoeff_U_natCast ℝ n

theorem polyU_expand (n:ℕ) (p:ℝ[X]) (hd:p.natDegree≤n) :
    ∃ c:ℕ→ℝ, p=∑j∈Finset.range (n+1), C (c j)*polyU j := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _=>p.coeff 0,?_⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, polyU, Nat.cast_zero, U_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hd
  | succ n ih =>
    let a:=p.coeff (n+1)/(2:ℝ)^(n+1)
    let q:=p-C a*polyU (n+1)
    have hqd:q.natDegree≤n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp only [q, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (show n+1≤j by omega) with he|hlt
      · subst j
        rw [polyU_coeff_top]
        dsimp[a]
        field_simp
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hlt),
          coeff_eq_zero_of_natDegree_lt (by rw [polyU_degree]; exact hlt)]
        ring
    obtain ⟨c,hc⟩:=ih q hqd
    refine ⟨fun j=>if j=n+1 then a else c j,?_⟩
    rw [Finset.sum_range_succ]
    have hh:(∑ j∈Finset.range (n+1), C (if j=n+1 then a else c j)*polyU j)=q := by
      rw [hc]
      apply Finset.sum_congr rfl
      intro j hj
      have hne:j≠n+1:=ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hh]
    simp [q]

theorem integral_cos_int (z:ℤ) (hz:z≠0) :
    (∫ t in (0:ℝ)..π, cos ((z:ℝ)*t))=0 := by
  rw [integral_comp_mul_left _ (by exact_mod_cast hz), mul_zero, integral_cos]
  simp [Real.sin_int_mul_pi]

theorem sin_orthogonal (j k:ℕ) :
    (∫ t in (0:ℝ)..π, sin ((j+1:ℕ)*t)*sin ((k+1:ℕ)*t))=
      if j=k then π/2 else 0 := by
  have hpoint (t:ℝ) :
      sin ((j+1:ℕ)*t)*sin ((k+1:ℕ)*t)=
      (cos ((((j:ℤ)-k):ℝ)*t)-cos ((((j:ℤ)+k+2):ℝ)*t))/2 := by
    push_cast
    rw [show ((j:ℝ)-k)*t=((j:ℝ)+1)*t-((k:ℝ)+1)*t by ring,
      show ((j:ℝ)+k+2)*t=((j:ℝ)+1)*t+((k:ℝ)+1)*t by ring]
    rw [cos_sub, cos_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((by fun_prop : Continuous (fun t:ℝ=>cos ((((j:ℤ)-k):ℝ)*t))).intervalIntegrable ..) ((by fun_prop : Continuous (fun t:ℝ=>cos ((((j:ℤ)+k+2):ℝ)*t))).intervalIntegrable ..)]
  push_cast
  have hb := integral_cos_int ((j:ℤ)+k+2) (by omega)
  push_cast at hb
  rw [hb]
  by_cases h:j=k
  · subst k
    simp
  · have ha:=integral_cos_int ((j:ℤ)-k) (sub_ne_zero.mpr (by exact_mod_cast h))
    push_cast at ha
    rw [ha, ite_eq_right h]
    ring

theorem polyU_sin (n:ℕ) (t:ℝ) :
    (polyU n).eval (cos t)*sin t=sin ((n+1:ℕ)*t) := by
  simp only [polyU, U_real_cos, Int.cast_natCast, Nat.cast_add, Nat.cast_one]

theorem abs_integral_polyU_coeff (n:ℕ) (p:ℝ[X]) (c:ℕ→ℝ)
    (hc:p=∑j∈Finset.range (n+1), C (c j)*polyU j) (j:ℕ) (hj:j≤n) :
    |c j| ≤ (2/π)*(∫ x in (-1:ℝ)..1, |p.eval x|) := by
  let f := fun t:ℝ=>p.eval (cos t)*sin t*sin ((j+1:ℕ)*t)
  have hpoint (t:ℝ) : f t=∑ k∈Finset.range (n+1), c k*(sin ((k+1:ℕ)*t)*sin ((j+1:ℕ)*t)) := by
    dsimp[f]
    rw [hc]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [←mul_assoc (c k), mul_assoc (c k), polyU_sin]
  have hf : Continuous f := by dsimp[f]; fun_prop
  have hJ : (∫ t in 0..π,f t)=c j*(π/2) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, sin_orthogonal]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hh
        simp [hh]
      · intro h
        exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · intro k hk
      exact (by fun_prop : Continuous (fun t:ℝ=>c k*(sin ((k+1:ℕ)*t)*sin ((j+1:ℕ)*t)))).intervalIntegrable ..
  have hI : (∫ t in 0..π, |f t|) ≤ ∫ t in 0..π, |p.eval (cos t)| * sin t := by
    apply integral_mono_on pi_nonneg (hf.abs.intervalIntegrable ..) ((p.continuous.comp continuous_cos).abs.mul continuous_sin |>.intervalIntegrable ..)
    intro t ht
    have hs:0≤sin t:=sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    simp only [f, abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hsub := integral_comp_mul_deriv (f:=cos) (f':=fun t=>-sin t)
    (g:=fun x=>|p.eval x|) (a:=0) (b:=π)
    (fun t _=>hasDerivAt_cos t) continuous_sin.neg.continuousOn p.continuous.abs
  simp only [cos_zero, cos_pi, Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at hsub
  have hsym : (∫ x in (1:ℝ)..(-1), |p.eval x|)=-(∫ x in (-1:ℝ)..1, |p.eval x|) := by rw [integral_symm]
  rw [hsym] at hsub
  have h := (abs_integral_le_integral_abs (f:=f) pi_nonneg).trans hI
  rw [hJ, abs_mul, abs_of_pos (by positivity : 0<π/2), neg_inj.mp hsub] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ Real.pi_pos).2
  nlinarith [h]

#print axioms abs_integral_polyU_coeff
end WangMomentSharp
