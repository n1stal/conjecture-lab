module
public import KLRLeadingKernelCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace KLR2025
open Metric MeasureTheory Set Complex
open scoped BigOperators Real
set_option maxHeartbeats 550000

lemma leading_radial_integral {A s:ℝ}(hs:0<s)(hA:s<A):
    (∫ r in Ioo 0 s, 2*Real.pi*r/(A^2-r^2))=
      -Real.pi*Real.log (1-s^2/A^2):=by
  let F:ℝ→ℝ:=fun r=> -Real.pi*Real.log (A^2-r^2)
  let f:ℝ→ℝ:=fun r=>2*Real.pi*r/(A^2-r^2)
  have hp(r:ℝ)(hr:r∈Icc 0 s):0<A^2-r^2:=by
    obtain ⟨h0,h1⟩:=hr
    nlinarith [mul_pos (show 0<A-r by linarith) (show 0<A+r by linarith)]
  have hderiv(r:ℝ)(hr:r∈uIcc 0 s):HasDerivAt F (f r) r:=by
    rw [uIcc_of_le hs.le] at hr
    have h1:HasDerivAt (fun r:ℝ=>A^2-r^2) (-(2*r)) r:=by
      convert (hasDerivAt_const r (A^2)).sub ((hasDerivAt_id r).pow 2) using 1
      · funext x
        rfl
      · simp [id]
        <;> ring
    have h2:HasDerivAt (fun r:ℝ=>Real.log (A^2-r^2)) (-(2*r)/(A^2-r^2)) r:=
      h1.log (hp r hr).ne'
    have h3:=h2.const_mul (-Real.pi)
    convert h3 using 1 <;> dsimp [F,f] <;> ring
  have hcont:ContinuousOn f (Icc 0 s):=by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro r hr
    exact (hp r hr).ne'
  have hint:IntervalIntegrable f volume 0 s:=
    hcont.intervalIntegrable_of_Icc hs.le
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hs.le]
  change (∫ r in 0..s,f r)=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hApos:0<A:=hs.trans hA
  have hA0:0<A^2:=by positivity
  have hAs:0<A^2-s^2:=hp s ⟨hs.le,le_rfl⟩
  have he:1-s^2/A^2=(A^2-s^2)/A^2:=by
    field_simp [hA0.ne'] <;> ring
  rw [he,Real.log_div hAs.ne' hA0.ne']
  dsimp [F]
  ring

/-- Literal polar-coordinate integral over a disk for a function with
a pole strictly outside the closed disk. -/
theorem leading_kernel_integral {a:ℂ}{s:ℝ}(hs:0<s)(ha:s<‖a‖):
    (∫ w in Metric.ball (0:ℂ) s, (‖a-w‖)⁻¹^2)=
      -Real.pi*Real.log (1-s^2/‖a‖^2):=by
  let f:ℂ→ℝ:=fun w=>(‖a-w‖)⁻¹^2
  let F:ℝ×ℝ→ℝ:=fun p=>p.1*f (Complex.polarCoord.symm p)
  let B:Set ℂ:=Metric.ball 0 s
  let U:Set (ℝ×ℝ):={p|p.1<s}
  have hB:MeasurableSet B:=Metric.isOpen_ball.measurableSet
  have hU:MeasurableSet U:=(isOpen_lt continuous_fst continuous_const).measurableSet
  have hpolar: (∫ w in B,f w)=
      ∫ p in (Ioo (0:ℝ) s) ×ˢ Ioo (-Real.pi) Real.pi,F p:=by
    rw [←integral_indicator hB,←Complex.integral_comp_polarCoord_symm]
    calc
      _=∫ p in Complex.polarCoord.target,U.indicator F p:=by
        apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
        intro p hp
        have hp0:0<p.1:=by
          rw [Complex.polarCoord_target] at hp
          exact hp.1
        have he:Complex.polarCoord.symm p∈B↔p∈U:=by
          change dist (Complex.polarCoord.symm p) 0<s↔p.1<s
          rw [dist_zero_right,norm_polarCoord_symm,abs_of_pos hp0]
        change p.1 • B.indicator f (Complex.polarCoord.symm p)=U.indicator F p
        by_cases hu:p∈U
        · rw [Set.indicator_of_mem (he.mpr hu),Set.indicator_of_mem hu] <;> rfl
        · rw [Set.indicator_of_notMem (mt he.mp hu),Set.indicator_of_notMem hu,smul_zero]
      _=∫ p in Complex.polarCoord.target∩U,F p:=setIntegral_indicator hU
      _=_:=by
        have het:Complex.polarCoord.target∩U=Ioo (0:ℝ) s ×ˢ Ioo (-Real.pi) Real.pi:=by
          rw [Complex.polarCoord_target]
          ext p
          simp only [Set.mem_inter_iff,Set.mem_prod,Set.mem_Ioi,Set.mem_Ioo,U,Set.mem_setOf_eq]
          tauto
        rw [het]
  let K:Set (ℝ×ℝ):=Icc 0 s ×ˢ Icc (-Real.pi) Real.pi
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hcont:ContinuousOn F K:=by
    have hpol:Continuous (Complex.polarCoord.symm):=by
      rw [show (Complex.polarCoord.symm:ℝ×ℝ→ℂ)=fun p=>
          (p.1:ℂ)*(Real.cos p.2+Real.sin p.2*Complex.I) by
            funext p
            exact Complex.polarCoord_symm_apply p]
      fun_prop
    have hnz:∀p∈K,‖a-Complex.polarCoord.symm p‖≠0:=by
      intro p hp
      have hr:0≤p.1 ∧ p.1≤s:=hp.1
      have hnorm:‖Complex.polarCoord.symm p‖≤s:=by
        rw [norm_polarCoord_symm,abs_of_nonneg hr.1]
        exact hr.2
      exact norm_ne_zero_iff.mpr (leading_kernel_ne ha hnorm)
    unfold F f
    apply ContinuousOn.mul continuous_fst.continuousOn
    apply ContinuousOn.pow
    exact ContinuousOn.inv₀ (by fun_prop) hnz
  have hI:IntegrableOn F (Ioo (0:ℝ) s ×ˢ Ioo (-Real.pi) Real.pi) volume:=
    (hcont.integrableOn_compact hK).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hFub:(∫ p in Ioo (0:ℝ) s ×ˢ Ioo (-Real.pi) Real.pi,F p)=
      ∫ r in Ioo (0:ℝ) s, ∫ θ in Ioo (-Real.pi) Real.pi, F (r,θ):=by
    rw [Measure.volume_eq_prod] at hI ⊢
    exact setIntegral_prod F hI
  calc
    _=∫ p in Ioo (0:ℝ) s ×ˢ Ioo (-Real.pi) Real.pi,F p:=hpolar
    _=∫ r in Ioo (0:ℝ) s, 2*Real.pi*r/(‖a‖^2-r^2):=by
      rw [hFub]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change 0<r ∧ r<s at hr
      have h:=leading_kernel_angular hr.1.le (hr.2.trans ha)
      dsimp [F,f]
      rw [integral_const_mul,h]
      ring
    _=_:=leading_radial_integral hs ha

#print axioms leading_kernel_integrable
#print axioms leading_kernel_integral
end KLR2025
