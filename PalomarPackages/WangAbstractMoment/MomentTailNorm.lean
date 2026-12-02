module
public import MomentCompare

@[expose] public section
open Polynomial Real Set MeasureTheory
namespace WangMomentSharp
variable {I:Type*} [Fintype I]

theorem weightedTail_integrable (v:I→ℝ)(p:ℝ[X]) :
    Integrable (fun t=>t^2 * |signedTail v t| * |p.eval (t^2)|) volume := by
  convert (polyTail_integrable v p).abs using 1
  funext t
  rw [polyTail,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
  ring

theorem weightedTail_interval (v:I→ℝ)(p:ℝ[X])(a:ℝ)(ha:0≤a)
    (hv:∀ i,|v i|≤a) :
    (∫ t,t^2 * |signedTail v t| * |p.eval (t^2)|) =
      ∫ t in (0:ℝ)..a,t^2 * |signedTail v t| * |p.eval (t^2)| := by
  rw [intervalIntegral.integral_of_le ha,←integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  by_cases ht:t∈Ioc 0 a
  · rw [indicator_of_mem ht]
  · rw [indicator_of_notMem ht]
    have hst:signedTail v t=0:=by
      unfold signedTail
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : t∉Ioc 0 |v i| := fun h=>ht ⟨h.1,h.2.trans (hv i)⟩
      rw [indicator_of_notMem hnot]
    simp [hst]

theorem weightedTail_intg_on (v:I→ℝ)(p:ℝ[X])(a:ℝ) :
    IntervalIntegrable (fun t=>t^2 * |signedTail v t| * |p.eval (t^2)|) volume 0 a :=
  (weightedTail_integrable v p).intervalIntegrable

/-- Quantitative sup-norm bound for the source optimizer's residual
polynomial, using the actual signed tail and a degree-2n polynomial in t.
No change of variables is necessary. -/
theorem residual_norm_bound (v:I→ℝ)(p:ℝ[X])(n:ℕ)(hn:1≤n)(a N:ℝ)
    (ha:0<a) (hN:0≤N) (hv:∀i,|v i|≤a)
    (hp:p.Monic) (hd:p.natDegree=n)
    (hm:∀ j,1≤j→j≤n→∑ i,(v i)^(2*j+1)=0)
    (hsign:∀ᵐ t ∂volume,0≤polyTail v p t)
    (htail:∀ᵐ t ∂(volume.restrict (Icc 0 a)),1≤|signedTail v t| ∧ |signedTail v t|≤N)
    (M:ℝ)(hM:0<M)(hb:∀t∈Icc 0 a,|p.eval (t^2)|≤M)
    (t:ℝ)(ht:t∈Icc 0 a)(hmax:|p.eval (t^2)|=M) :
    M/6*(a/(8*((2*n:ℕ):ℝ)^2))^3 ≤ N*2*(a^2/4)^n*(a^3/3) := by
  let P:ℝ[X]:=p.comp (X^2)
  have hEval (x:ℝ):P.eval x=p.eval (x^2):=by simp [P,eval_pow]
  have hdeg:P.natDegree≤2*n:=by simp [P,natDegree_comp,hd,mul_comm]
  have hlo:=weighted_square_integral_lower P (2*n) (by omega) a M ha hM hdeg
    (fun x hx=>by rw [hEval]; exact hb x hx) t ht (by rw [hEval];exact hmax)
  simp_rw [hEval] at hlo
  let Q:=monicCheb n (a^2)
  obtain ⟨hq,hqd,hqb⟩:=monicCheb_spec n hn (a^2) (by positivity)
  have hlo2 : (∫ t in (0:ℝ)..a,t^2 * |p.eval (t^2)|) ≤
      ∫ t in (0:ℝ)..a,t^2 * |signedTail v t| * |p.eval (t^2)| := by
    apply intervalIntegral.integral_mono_ae_restrict ha.le
    · apply Continuous.intervalIntegrable
      exact (continuous_id.pow _).mul (p.continuous.comp (continuous_id.pow _)).abs
    · exact weightedTail_intg_on v p a
    filter_upwards [htail] with x hx
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg x) hx.1) (abs_nonneg _)
  have hmin := signedTail_l1_min v n (by omega) p Q hp hq hd hqd hm hsign
  rw [weightedTail_interval v p a ha.le hv,weightedTail_interval v Q a ha.le hv] at hmin
  have hhi : (∫ t in (0:ℝ)..a,t^2 * |signedTail v t| * |Q.eval (t^2)|) ≤
      ∫ t in (0:ℝ)..a,(N*2*(a^2/4)^n)*t^2 := by
    apply intervalIntegral.integral_mono_ae_restrict ha.le
    · exact weightedTail_intg_on v Q a
    · exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..
    filter_upwards [htail,ae_restrict_mem measurableSet_Icc] with x hx hxa
    have hxa' : x^2∈Icc 0 (a^2):=⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr hxa.2) (show 0≤a+x by linarith [hxa.1])]⟩
    have hh:=mul_le_mul hx.2 (hqb _ hxa') (abs_nonneg _) hN
    have hhh:=mul_le_mul_of_nonneg_left hh (sq_nonneg x)
    nlinarith only [hhh]
  have hfinal:=hlo.trans (hlo2.trans (hmin.trans hhi))
  rw [intervalIntegral.integral_const_mul,integral_pow] at hfinal
  norm_num at hfinal ⊢
  exact hfinal

#print axioms residual_norm_bound
end WangMomentSharp
