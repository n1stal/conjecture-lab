module
public import KLRBase
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section
namespace KLR2025
open Metric MeasureTheory Set Complex
open scoped BigOperators Real
set_option maxHeartbeats 500000

lemma leading_kernel_ne {a z:ℂ}{s:ℝ}(ha:s<‖a‖)(hz:‖z‖≤s) : a-z≠0:=by
  intro h
  have he:=sub_eq_zero.mp h
  rw [←he] at hz
  linarith

lemma leading_kernel_continuous {a:ℂ}{s:ℝ}(ha:s<‖a‖):
    ContinuousOn (fun w:ℂ=>(‖a-w‖)⁻¹^2) (closedBall 0 s):=by
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀ (by fun_prop)
  intro z hz
  have h:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact norm_ne_zero_iff.mpr (leading_kernel_ne ha h)

theorem leading_kernel_integrable {a:ℂ}{s:ℝ}(hs:0<s)(ha:s<‖a‖):
    IntegrableOn (fun w:ℂ=>(‖a-w‖)⁻¹^2) (Metric.ball (0:ℂ) s):=
  ((leading_kernel_continuous ha).integrableOn_compact (isCompact_closedBall 0 s)).mono_set
    ball_subset_closedBall

/-- The real part identity for the exterior Herglotz kernel. -/
lemma leading_exterior_kernel_re (a z:ℂ):
    ((a+z)/(a-z)).re=(‖a‖^2-‖z‖^2)/‖a-z‖^2:=by
  rw [Complex.div_re,Complex.normSq_eq_norm_sq (a-z),←add_div,
    Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im]
  calc
    _=((a.re*a.re+a.im*a.im)-(z.re*z.re+z.im*z.im))/‖a-z‖^2:=by
      congr 1
      ring
    _=_:=by simp [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]

/-- Average over a circle with radius strictly smaller than the pole's
modulus. This is an exterior analytic mean-value computation. -/
theorem leading_kernel_circle_average {a:ℂ}{r:ℝ}(hr:0≤r)(ha:r<‖a‖):
    Real.circleAverage (fun w:ℂ=>(‖a-w‖)⁻¹^2) 0 r = (‖a‖^2-r^2)⁻¹:=by
  let f:ℂ→ℝ:=fun z=>((a+z)/(a-z)).re
  have hf:InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 |r|):=by
    intro z hz
    have hn:‖z‖≤r:=by simpa [Metric.mem_closedBall,dist_zero_right,abs_of_nonneg hr] using hz
    have h1:AnalyticAt ℂ (fun w:ℂ=>a+w) z:=by fun_prop
    have h2:AnalyticAt ℂ (fun w:ℂ=>a-w) z:=by fun_prop
    have hq:AnalyticAt ℂ (fun w:ℂ=>(a+w)/(a-w)) z:=h1.div h2 (leading_kernel_ne ha hn)
    exact AnalyticAt.harmonicAt_re hq
  have hmean:=hf.circleAverage_eq
  have ha0:a≠0:=norm_ne_zero_iff.mp (ne_of_gt (hr.trans_lt ha))
  have hcenter:f 0=1:=by simp [f,ha0]
  rw [hcenter] at hmean
  have hcongr : Real.circleAverage f 0 r =
      Real.circleAverage (fun z:ℂ=>(‖a‖^2-r^2) • (‖a-z‖)⁻¹^2) 0 r:=by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hnorm:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    dsimp [f]
    rw [leading_exterior_kernel_re,hnorm,inv_pow,div_eq_mul_inv]
  rw [hcongr,Real.circleAverage_fun_smul,smul_eq_mul] at hmean
  have hp:0<‖a‖^2-r^2:=by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0<‖a‖+r by linarith)]
  rw [←one_div]
  apply (eq_div_iff hp.ne').mpr
  simpa only [mul_comm] using hmean

lemma leading_polar_circle (r θ:ℝ):
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ:=by
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
  simp

/-- Angular integral over the actual polar-coordinate angle interval. -/
theorem leading_kernel_angular {a:ℂ}{r:ℝ}(hr:0≤r)(ha:r<‖a‖):
    (∫ θ in Ioo (-Real.pi) Real.pi, (‖a-Complex.polarCoord.symm (r,θ)‖)⁻¹^2)
      = 2*Real.pi/(‖a‖^2-r^2):=by
  let f:ℝ→ℝ:=fun θ=>(‖a-circleMap 0 r θ‖)⁻¹^2
  have hp:Function.Periodic f (2*Real.pi):=by
    intro θ
    dsimp [f]
    rw [periodic_circleMap 0 r θ]
  have hperiod:=hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] at hperiod
  have hmean:=leading_kernel_circle_average hr ha
  rw [Real.circleAverage_def,smul_eq_mul] at hmean
  change (2*Real.pi)⁻¹*(∫ θ in 0..2*Real.pi,f θ)=(‖a‖^2-r^2)⁻¹ at hmean
  have hangle:(∫ θ in 0..2*Real.pi,f θ)=2*Real.pi/(‖a‖^2-r^2):=by
    have hp:0<2*Real.pi:=by positivity
    have hmul:=congrArg (fun x:ℝ=>2*Real.pi*x) hmean
    change 2*Real.pi*((2*Real.pi)⁻¹*_) =
      2*Real.pi*(‖a‖^2-r^2)⁻¹ at hmul
    rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,←div_eq_mul_inv] at hmul
    exact hmul
  calc
    _=∫ θ in Ioo (-Real.pi) Real.pi,f θ:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      change (‖a-Complex.polarCoord.symm (r,θ)‖)⁻¹^2 = (‖a-circleMap 0 r θ‖)⁻¹^2
      rw [leading_polar_circle]
    _=∫ θ in -Real.pi..Real.pi,f θ:=by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]
    _=∫ θ in 0..2*Real.pi,f θ:=hperiod
    _=_:=hangle

#print axioms leading_kernel_circle_average
#print axioms leading_kernel_angular
end KLR2025
