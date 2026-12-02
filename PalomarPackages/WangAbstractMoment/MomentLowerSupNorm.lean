module
public import MomentLowerMin
public import MomentCompare

@[expose] public section
open Polynomial Real Set MeasureTheory intervalIntegral
namespace WangMomentSharp

theorem unweighted_integral_lower (p:ℝ[X])(n:ℕ)(hn:1≤n)(M:ℝ)
    (hM:0<M)(hd:p.natDegree≤n)
    (hb:∀x∈Set.Icc 0 1, |p.eval x|≤M)
    (t:ℝ)(ht:t∈Set.Icc 0 1)(hmax:|p.eval t|=M):
    M/(16*(n:ℝ)^2)≤∫x in (0:ℝ)..1, |p.eval x|:=by
  obtain ⟨u,hu,hu1,hm⟩:=interval_near_maximum p n hn 1 M (by norm_num) hM hd hb t ht hmax
  let d:ℝ:=1/(8*(n:ℝ)^2)
  have hd0:0<d:=by dsimp[d];positivity
  have hle:u≤u+d:=by linarith
  have hfc:Continuous (fun x:ℝ=>|p.eval x|):=p.continuous.abs
  calc
    _ = ∫ x in u..u+d,M/2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      dsimp[d];field_simp;ring
    _ ≤ (∫ x in u..u+d,|p.eval x|) := by
      apply intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable ..) (hfc.intervalIntegrable ..)
      exact hm
    _ ≤ _:=intervalIntegral.integral_mono_interval hu hle hu1
      (Filter.Eventually.of_forall fun _=>abs_nonneg _) (hfc.intervalIntegrable ..)

theorem lower_norm_bounds (p:ℝ[X])(b H:ℝ)(hb:0≤b)(hb1:b≤1)(hH:1≤H):
    (∫t in (0:ℝ)..1, |p.eval (t^2)|)≤lowerNorm b H p ∧
      lowerNorm b H p≤H*(∫t in (0:ℝ)..1, |p.eval (t^2)|):=by
  have hc:Continuous (fun t:ℝ=>|p.eval (t^2)|):=(p.continuous.comp (continuous_id.pow _)).abs
  have h0:0≤∫t in (0:ℝ)..b, |p.eval (t^2)|:=
    intervalIntegral.integral_nonneg hb (fun t _=>abs_nonneg _)
  have h1:0≤∫t in b..1, |p.eval (t^2)|:=
    intervalIntegral.integral_nonneg hb1 (fun t _=>abs_nonneg _)
  have he: (∫t in (0:ℝ)..1, |p.eval (t^2)|)=
      (∫t in (0:ℝ)..b, |p.eval (t^2)|)+(∫t in b..1, |p.eval (t^2)|):=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)).symm
  unfold lowerNorm
  rw [he]
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.mpr hH)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hH)]

/-- The minimizing polynomial has a polynomially bounded factor above the
Chebyshev monic uniform norm, using actual lowerJ minimization. -/
theorem lower_minimizer_sup_norm (n:ℕ)(hn:1≤n)(a b H lam:ℝ)
    (hb:0<b)(hb1:b≤1)(hH:1≤H)(hlam:lam≤1/2)
    (hdual:∀p:ℝ[X],p.natDegree≤n → |lowerLinear a p|≤lam*lowerNorm b H p)
    (p:ℝ[X])(hp:p.Monic)(hd:p.natDegree=n)
    (hmin:∀q:ℝ[X],q.Monic → q.natDegree=n →lowerJ a b H p≤lowerJ a b H q):
    ∀x∈Set.Icc 0 1, |p.eval x|≤(384*H*(n:ℝ)^2)*(1/4:ℝ)^n:=by
  let q:=monicCheb n 1
  obtain ⟨hq,hqd,hqb⟩:=monicCheb_spec n hn 1 (by norm_num)
  have hcq:Continuous (fun t:ℝ=>|q.eval (t^2)|):=(q.continuous.comp (continuous_id.pow _)).abs
  have hqnorm:(∫t in (0:ℝ)..1, |q.eval (t^2)|)≤2*(1/4:ℝ)^n:=by
    calc
      _≤∫t in (0:ℝ)..1,2*(1/4:ℝ)^n:=by
        apply intervalIntegral.integral_mono_on (by norm_num) (hcq.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
        intro t ht
        have ht2:t^2∈Set.Icc (0:ℝ) 1:=⟨sq_nonneg _,by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]⟩
        exact hqb _ ht2
      _=_:=by simp
  have hqnormW:lowerNorm b H q≤2*H*(1/4:ℝ)^n:=by
    have hh:=(lower_norm_bounds q b H hb.le hb1 hH).2.trans (mul_le_mul_of_nonneg_left hqnorm (by linarith))
    nlinarith only [hh]
  have hnonp:0≤lowerNorm b H p:=(lowerNorm_pos hb hb1 (by linarith) hp.ne_zero).le
  have hnonq:0≤lowerNorm b H q:=(lowerNorm_pos hb hb1 (by linarith) hq.ne_zero).le
  have hdp:=hdual p hd.le
  have hdq:=hdual q hqd.le
  have hminpq:=hmin q hq hqd
  unfold lowerJ at hminpq
  have hLp:= (abs_le.mp hdp).1
  have hLq:= (abs_le.mp hdq).2
  have hnp:lowerNorm b H p≤3*lowerNorm b H q:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hnonp,mul_nonneg (sub_nonneg.mpr hlam) hnonq]
  have hnorm:(∫t in (0:ℝ)..1, |p.eval (t^2)|)≤6*H*(1/4:ℝ)^n:=by
    have h:=((lower_norm_bounds p b H hb.le hb1 hH).1).trans hnp
    nlinarith [h,hqnormW]
  let P:=p.comp (X^2)
  have hdeg:P.natDegree≤2*n:=by simp[P,natDegree_comp,hd,mul_comm]
  have he(t:ℝ):P.eval t=p.eval (t^2):=by simp[P]
  have hc:Continuous (fun t:ℝ=>|P.eval t|):=P.continuous.abs
  obtain ⟨t,ht,hmax⟩:=isCompact_Icc.exists_isMaxOn (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  let M:=|P.eval t|
  have hM0:0≤M:=abs_nonneg _
  have hMbound:M≤384*H*(n:ℝ)^2*(1/4:ℝ)^n:=by
    by_cases hM:0<M
    · have hlow:=unweighted_integral_lower P (2*n) (by omega) M hM hdeg
          (fun x hx=>hmax hx) t ht rfl
      simp_rw [he] at hlow
      have hh:=hlow.trans hnorm
      have hdpos:0<16*((2*n:ℕ):ℝ)^2:=by positivity
      have hc:= (div_le_iff₀ hdpos).1 hh
      push_cast at hc
      nlinarith only [hc]
    · have hh:M=0:=le_antisymm (le_of_not_gt hM) hM0
      rw [hh]
      positivity
  intro x hx
  have hs:Real.sqrt x∈Set.Icc 0 1:=⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr hx.2⟩
  have h:=hmax hs
  change |P.eval (Real.sqrt x)|≤M at h
  rw [he,Real.sq_sqrt hx.1] at h
  exact h.trans hMbound

#print axioms lower_minimizer_sup_norm
end WangMomentSharp
