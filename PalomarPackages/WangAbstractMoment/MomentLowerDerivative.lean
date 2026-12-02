module
public import MomentLowerMin
public import MomentTail
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
open Polynomial Real Set MeasureTheory intervalIntegral Filter
open scoped Topology
namespace WangMomentSharp

theorem square_eval_ae {p:ℝ[X]} (hp:p≠0) :
    ∀ᵐ t:ℝ ∂volume, p.eval (t^2)≠0 := by
  let q:=p.comp (X^2)
  have hq:q≠0 := by
    by_cases hd:p.natDegree=0
    · have hpp:p=C (p.coeff 0):=eq_C_of_natDegree_le_zero (by omega)
      dsimp[q]
      rw [hpp,C_comp,←hpp]
      exact hp
    · have hdeg:q.natDegree=p.natDegree*2:=by simp[q,natDegree_comp,natDegree_pow]
      intro he
      rw [he,natDegree_zero] at hdeg
      omega
  have hfinite:=finite_setOfPred_isRoot hq
  rw [ae_iff]
  have he:{t:ℝ|¬p.eval (t^2)≠0} = {t:ℝ|q.IsRoot t}:=by ext t;simp[IsRoot,q]
  rw [he]
  exact hfinite.measure_zero volume

theorem lower_abs_derivative (p q:ℝ[X])(hp:p≠0)(a b:ℝ) :
    IntervalIntegrable (fun t=>tailSign (p.eval (t^2))*q.eval (t^2)) volume a b ∧
    HasDerivAt (fun e:ℝ=>∫t in a..b, |p.eval (t^2)+e*q.eval (t^2)|)
      (∫t in a..b, tailSign (p.eval (t^2))*q.eval (t^2)) 0 := by
  let F:=fun e t:ℝ=>|p.eval (t^2)+e*q.eval (t^2)|
  let F':=fun t:ℝ=>tailSign (p.eval (t^2))*q.eval (t^2)
  have hpC:Continuous (fun t:ℝ=>p.eval (t^2)):=p.continuous.comp (continuous_id.pow 2)
  have hqC:Continuous (fun t:ℝ=>q.eval (t^2)):=q.continuous.comp (continuous_id.pow 2)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F:=F) (F':=F') (s:=Set.univ) (bound:=fun t=>|q.eval (t^2)|)
    univ_mem ?_ ?_ ?_ ?_ (hqC.abs.intervalIntegrable ..) ?_
  · exact Eventually.of_forall fun e=>((hpC.add (continuous_const.mul hqC)).abs.aestronglyMeasurable)
  · exact ((hpC.add (continuous_const.mul hqC)).abs.intervalIntegrable ..)
  · have hs:Measurable (fun t:ℝ=>tailSign (p.eval (t^2))):=by
      unfold tailSign
      exact Measurable.ite (measurableSet_le measurable_const hpC.measurable) measurable_const measurable_const
    exact (hs.mul hqC.measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [F,dist_eq_norm,Real.norm_eq_abs,Real.coe_nnabs,abs_abs]
    have hh:=abs_abs_sub_abs_le_abs_sub (p.eval (t^2)+x*q.eval (t^2)) (p.eval (t^2)+y*q.eval (t^2))
    rw [show p.eval (t^2)+x*q.eval (t^2)-(p.eval (t^2)+y*q.eval (t^2))=(x-y)*q.eval (t^2) by ring,abs_mul] at hh
    simpa only [mul_comm |x-y|] using hh
  · filter_upwards [square_eval_ae hp] with t ht htI
    have hh : HasDerivAt (fun e:ℝ=>p.eval (t^2)+e*q.eval (t^2)) (q.eval (t^2)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (q.eval (t^2))).const_add (p.eval (t^2)))
    rcases lt_or_gt_of_ne ht with hn|hn
    · have hneg : ∀ᶠ e:ℝ in 𝓝 0, p.eval (t^2)+e*q.eval (t^2)<0 := by
        exact hh.continuousAt.eventually_lt continuousAt_const (by simpa using hn)
      have hq : (fun e:ℝ=> -(p.eval (t^2)+e*q.eval (t^2))) =ᶠ[𝓝 0] (fun e=>F e t) := by
        filter_upwards [hneg] with e he
        simp[F,abs_of_neg he]
      simpa [F',tailSign,not_le.mpr hn] using hh.neg.congr_of_eventuallyEq hq.symm
    · have hpos : ∀ᶠ e:ℝ in 𝓝 0, 0<p.eval (t^2)+e*q.eval (t^2) := by
        exact continuousAt_const.eventually_lt hh.continuousAt (by simpa using hn)
      have hq : (fun e:ℝ=> p.eval (t^2)+e*q.eval (t^2)) =ᶠ[𝓝 0] (fun e=>F e t) := by
        filter_upwards [hpos] with e he
        simp[F,abs_of_pos he]
      simpa [F',tailSign,hn.le] using hh.congr_of_eventuallyEq hq.symm

theorem lower_linear_derivative (p q:ℝ[X])(a:ℝ) :
    HasDerivAt (fun e:ℝ=>lowerLinear a (p+C e*q)) (lowerLinear a q) 0 := by
  have hpC:Continuous (fun t:ℝ=>p.eval (t^2)):=p.continuous.comp (continuous_id.pow 2)
  have hqC:Continuous (fun t:ℝ=>q.eval (t^2)):=q.continuous.comp (continuous_id.pow 2)
  have hfun:(fun e:ℝ=>lowerLinear a (p+C e*q))=(fun e=>lowerLinear a p+e*lowerLinear a q) := by
    funext e
    simp only [lowerLinear,eval_add,eval_mul,eval_C]
    have hqI:IntervalIntegrable (fun t=>e*q.eval (t^2)) volume 1 a := (continuous_const.mul hqC).intervalIntegrable ..
    rw [intervalIntegral.integral_add (hpC.intervalIntegrable ..) hqI,intervalIntegral.integral_const_mul]
  rw [hfun]
  simpa using (((hasDerivAt_id (0:ℝ)).mul_const (lowerLinear a q)).const_add (lowerLinear a p))

theorem lowerJ_derivative (p q:ℝ[X])(hp:p≠0)(a b H:ℝ) :
    HasDerivAt (fun e:ℝ=>lowerJ a b H (p+C e*q))
      ((∫t in 0..b,tailSign (p.eval (t^2))*q.eval (t^2))+
       H*(∫t in b..1,tailSign (p.eval (t^2))*q.eval (t^2))+lowerLinear a q) 0 := by
  have h1:HasDerivAt (fun e:ℝ=>∫t in 0..b,|(p+C e*q).eval (t^2)|) (∫t in 0..b,tailSign (p.eval (t^2))*q.eval (t^2)) 0 := by
    simpa only [eval_add,eval_mul,eval_C] using (lower_abs_derivative p q hp 0 b).2
  have h2:HasDerivAt (fun e:ℝ=>∫t in b..1,|(p+C e*q).eval (t^2)|) (∫t in b..1,tailSign (p.eval (t^2))*q.eval (t^2)) 0 := by
    simpa only [eval_add,eval_mul,eval_C] using (lower_abs_derivative p q hp b 1).2
  exact (h1.add (h2.const_mul H)).add (lower_linear_derivative p q a)

theorem lower_first_variation (p:ℝ[X])(n:ℕ)(hp:p.Monic)(hd:p.natDegree=n)(a b H:ℝ)
    (hmin:∀q:ℝ[X],q.Monic→q.natDegree=n→lowerJ a b H p≤lowerJ a b H q)
    (q:ℝ[X]) (hq:q.degree<n) :
    (∫t in 0..b,tailSign (p.eval (t^2))*q.eval (t^2))+
       H*(∫t in b..1,tailSign (p.eval (t^2))*q.eval (t^2))+lowerLinear a q=0 := by
  have hdg : p.degree=n := by rw [degree_eq_natDegree hp.ne_zero,hd]
  have hbound (e:ℝ):(p+C e*q).Monic∧(p+C e*q).natDegree=n := by
    have hq':(C e*q).degree<p.degree :=by
      rw [hdg]
      by_cases he:e=0
      · simp[he]
      · rw [degree_C_mul he]
        exact hq
    constructor
    · unfold Monic
      rw [add_comm,leadingCoeff_add_of_degree_lt hq',hp]
    · rw [natDegree_add_eq_left_of_degree_lt hq',hd]
  have hgl: IsLocalMin (fun e:ℝ=>lowerJ a b H (p+C e*q)) 0 := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ univ_mem
    intro e he
    simpa using hmin _ (hbound e).1 (hbound e).2
  exact hgl.hasDerivAt_eq_zero (lowerJ_derivative p q hp.ne_zero a b H)

#print axioms lower_first_variation
end WangMomentSharp
