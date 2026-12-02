module
public import MomentLowerExterior

@[expose] public section
open Polynomial Polynomial.Chebyshev Real Set MeasureTheory intervalIntegral
namespace WangMomentSharp

noncomputable def lowerNorm (b H:ℝ) (p:ℝ[X]) : ℝ :=
  (∫ t in (0:ℝ)..b, |p.eval (t^2)|)+H*(∫ t in b..1, |p.eval (t^2)|)

noncomputable def lowerLinear (a:ℝ) (p:ℝ[X]) : ℝ :=
  ∫ t in (1:ℝ)..a, p.eval (t^2)

noncomputable def lowerJ (a b H:ℝ) (p:ℝ[X]) : ℝ :=
  lowerNorm b H p+lowerLinear a p

noncomputable def cutoff (d:ℕ) (b:ℝ) : ℝ[X] :=
  C (((T ℝ d).eval (1/b))^2)⁻¹ * ((T ℝ d).comp (C b⁻¹*X))^2

theorem cutoff_eval (d:ℕ) (b t:ℝ) :
    (cutoff d b).eval t=((T ℝ d).eval (t/b))^2/((T ℝ d).eval (1/b))^2 := by
  simp only [cutoff,eval_mul,eval_C,eval_pow,eval_comp,eval_X]
  rw [show b⁻¹*t=t/b by ring]
  ring

theorem T_abs_mono (d:ℕ) (x y:ℝ) (hx:1≤x) (hxy:x≤y) :
    |(T ℝ d).eval x| ≤ |(T ℝ d).eval y| := by
  have hy:=hx.trans hxy
  rw [←cosh_arcosh hx,←cosh_arcosh hy, T_real_cosh,T_real_cosh,
    abs_of_pos (cosh_pos _),abs_of_pos (cosh_pos _)]
  have harg : arcosh x ≤ arcosh y := strictMonoOn_arcosh.monotoneOn (show 0<x by linarith) (show 0<y by linarith) hxy
  apply cosh_le_cosh.mpr
  push_cast
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (arcosh_nonneg hx)),abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (arcosh_nonneg hy))]
  exact mul_le_mul_of_nonneg_left harg (by positivity)

theorem T_abs_inside (d:ℕ) (x:ℝ) (h:|x|≤1) :
    |(T ℝ d).eval x|≤1 := by
  rw [←cos_arccos (abs_le.mp h).1 (abs_le.mp h).2,T_real_cos]
  exact abs_cos_le_one _

theorem cutoff_bounds (d:ℕ) {b:ℝ} (hb:0<b) (hb1:b≤1) :
    (∀t, 0≤(cutoff d b).eval t) ∧
    (∀t, 0≤t→t≤b→(cutoff d b).eval t≤1/((T ℝ d).eval (1/b))^2) ∧
    (∀t, 0≤t→t≤1→(cutoff d b).eval t≤1) ∧
    (∀t, 1≤t→1≤(cutoff d b).eval t) ∧
    (∀t, (cutoff d b).eval (-t)=(cutoff d b).eval t) := by
  have hbase : 1≤1/b:=(le_div_iff₀ hb).2 (by simpa using hb1)
  have hval : 1≤|(T ℝ d).eval (1/b)| := by
    rw [←cosh_arcosh hbase,T_real_cosh,abs_of_pos (cosh_pos _)]
    exact one_le_cosh _
  have hden : 0<((T ℝ d).eval (1/b))^2 := by
    rw [←sq_abs]
    positivity
  refine ⟨fun t=>by rw[cutoff_eval]; positivity,?_,?_,?_,?_⟩
  · intro t ht htb
    rw [cutoff_eval]
    apply div_le_div_of_nonneg_right _ hden.le
    have ha : |t/b|≤1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_iff₀ hb).2 (by simpa using htb)
    have hh:=T_abs_inside d (t/b) ha
    rw [←sq_abs]
    nlinarith [abs_nonneg ((T ℝ d).eval (t/b))]
  · intro t ht ht1
    rw [cutoff_eval,div_le_one hden]
    rw [←sq_abs ((T ℝ d).eval (t/b)),←sq_abs ((T ℝ d).eval (1/b))]
    apply pow_le_pow_left₀ (abs_nonneg _)
    by_cases h:t/b≤1
    · exact (T_abs_inside d (t/b) (by rw [abs_of_nonneg (by positivity)];exact h)).trans hval
    · exact T_abs_mono d _ _ (le_of_not_ge h) (div_le_div_of_nonneg_right ht1 hb.le)
  · intro t ht
    rw [cutoff_eval,le_div_iff₀ hden,one_mul]
    rw [←sq_abs ((T ℝ d).eval (t/b)),←sq_abs ((T ℝ d).eval (1/b))]
    exact pow_le_pow_left₀ (abs_nonneg _) (T_abs_mono d _ _ hbase (div_le_div_of_nonneg_right ht hb.le)) 2
  · intro t
    rw [cutoff_eval,cutoff_eval,neg_div,T_eval_neg]
    congr 1
    rw [mul_pow]
    have hh: (((d:ℤ).negOnePow:ℝ)^2)=1:=by norm_cast; simp
    rw [hh,one_mul]

theorem cutoff_degree (d:ℕ) (b:ℝ) : (cutoff d b).natDegree≤2*d := by
  unfold cutoff
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  calc
    _ ≤ ((T ℝ d).comp (C b⁻¹*X)).natDegree*2 := by simpa only [Nat.mul_comm] using (natDegree_pow_le (p:=(T ℝ d).comp (C b⁻¹*X)) (n:=2))
    _ ≤ _ := by
      have hh : (C b⁻¹*X : ℝ[X]).natDegree≤1 := by
        exact (natDegree_mul_le).trans (by simp)
      have h := natDegree_comp_le (p:=T ℝ d) (q:=C b⁻¹*X)
      rw [natDegree_T,Int.natAbs_natCast] at h
      have hl: d*(C b⁻¹*X : ℝ[X]).natDegree≤d*1:=Nat.mul_le_mul_left d hh
      omega

noncomputable def dualBound (n d:ℕ) (b H u:ℝ) : ℝ :=
  (4/π)*(1+Real.log (2*(n+d)+1:ℕ))*Real.exp ((((2*(n+d):ℕ):ℝ)+1)*u)*
    max (1/H) (1/((T ℝ d).eval (1/b))^2)

theorem lower_dual (n d:ℕ) (b H u:ℝ) (hb:0<b) (hb1:b≤1) (hH:0<H) (hu:0≤u)
    (p:ℝ[X]) (hp:p.natDegree≤n) : |lowerLinear (cosh u) p| ≤ dualBound n d b H u * lowerNorm b H p := by
  let h:=cutoff d b
  let q:=p.comp (X^2)*h
  have hdq:q.natDegree≤2*(n+d) := by
    have hh: (p.comp ((X:ℝ[X])^2)).natDegree≤2*n := by
      apply natDegree_comp_le.trans
      rw [natDegree_pow,natDegree_X]
      omega
    calc
      _ ≤ (p.comp (X^2)).natDegree+h.natDegree := natDegree_mul_le
      _ ≤ _ := by dsimp[h]; linarith [cutoff_degree d b]
  obtain ⟨hpos,hlo,hmid,hhi,heven⟩:=cutoff_bounds d hb hb1
  have hqeval (t:ℝ):q.eval t=p.eval (t^2)*h.eval t:=by simp[q]
  have hqeven (t:ℝ):q.eval (-t)=q.eval t := by rw [hqeval,hqeval,heven,neg_sq]
  have hqnorm:(∫ t in (-1:ℝ)..1, |q.eval t|)=2*(∫ t in (0:ℝ)..1, |q.eval t|) := by
    have hh := integral_comp_neg (f:=fun t:ℝ=>|q.eval t|) (a:=0) (b:=1)
    simp only [hqeven,neg_zero] at hh
    rw [←integral_add_adjacent_intervals (b:=0) (q.continuous.abs.intervalIntegrable ..) (q.continuous.abs.intervalIntegrable ..),←hh]
    ring
  let m:=max (1/H) (1/((T ℝ d).eval (1/b))^2)
  have hm : 0≤m:=le_trans (by positivity : 0≤1/H) (le_max_left _ _)
  have hpcont : Continuous (fun t:ℝ=>|p.eval (t^2)|):=(p.continuous.comp (continuous_id.pow 2)).abs
  have hleft:(∫ t in 0..b, |q.eval t|) ≤ m*(∫ t in 0..b, |p.eval (t^2)|) := by
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_on hb.le (q.continuous.abs.intervalIntegrable ..) ((continuous_const.mul hpcont).intervalIntegrable ..)
    intro t ht
    change |q.eval t|≤m*|p.eval (t^2)|
    rw [hqeval,abs_mul,abs_of_nonneg (hpos t),mul_comm m]
    exact mul_le_mul_of_nonneg_left ((hlo t ht.1 ht.2).trans (le_max_right _ _)) (abs_nonneg _)
  have hright:(∫ t in b..1, |q.eval t|) ≤ m*H*(∫ t in b..1, |p.eval (t^2)|) := by
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_on hb1 (q.continuous.abs.intervalIntegrable ..) ((continuous_const.mul hpcont).intervalIntegrable ..)
    intro t ht
    change |q.eval t|≤m*H*|p.eval (t^2)|
    rw [hqeval,abs_mul,abs_of_nonneg (hpos t),mul_comm (m*H)]
    have h1 : 1≤m*H := (div_le_iff₀ hH).1 (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left ((hmid t (hb.le.trans ht.1) ht.2).trans h1) (abs_nonneg _)
  have hi:(∫ t in 0..1, |q.eval t|) ≤ m*lowerNorm b H p := by
    rw [←integral_add_adjacent_intervals (b:=b) (q.continuous.abs.intervalIntegrable ..) (q.continuous.abs.intervalIntegrable ..),lowerNorm,mul_add,←mul_assoc]
    exact add_le_add hleft hright
  have hf:(∫ t in 1..cosh u, |p.eval (t^2)|) ≤ ∫ t in 1..cosh u, |q.eval t| := by
    apply integral_mono_on (one_le_cosh _) (hpcont.intervalIntegrable ..) (q.continuous.abs.intervalIntegrable ..)
    intro t ht
    rw [hqeval,abs_mul,abs_of_nonneg (hpos t)]
    exact le_mul_of_one_le_right (abs_nonneg _) (hhi t ht.1)
  have hext := exterior_L1 q (2*(n+d)) hdq u hu
  rw [hqnorm] at hext
  have hcoeff:0≤(2/π)*(1+log (2*(n+d)+1:ℕ))*exp ((((2*(n+d):ℕ):ℝ)+1)*u):=by
    positivity
  have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num : 0≤(2:ℝ))) hcoeff
  calc
    _ ≤ _ := abs_integral_le_integral_abs (one_le_cosh _)
    _ ≤ _ := hf
    _ ≤ _ := hext
    _ ≤ _ := hn
    _ = _ := by unfold dualBound; dsimp[m]; ring
#print axioms lower_dual
end WangMomentSharp
