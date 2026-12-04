module
public import F19Proof.ChirpedGaussian
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! Two-dimensional real Gaussian bridge via scalar completion
of squares, avoiding metaplectic or matrix integral assumptions. -/
namespace F19
noncomputable section
open MeasureTheory Real
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 600000

def gauss2 (a b c:ℝ) (r:ℝ×ℝ):ℝ :=
  Real.exp (-(a*r.1^2+2*b*r.1*r.2+c*r.2^2))

def gaussDet (a b c:ℝ):ℝ:=a*c-b^2

theorem gauss_complete (a b c x p:ℝ) (hc:c≠0):
    a*x^2+2*b*x*p+c*p^2=c*(p+b*x/c)^2+(gaussDet a b c/c)*x^2 := by
  unfold gaussDet
  field_simp [hc]
  ring

theorem gauss2_split (a b c x p:ℝ) (hc:c≠0):
    gauss2 a b c (x,p)=Real.exp (-(gaussDet a b c/c)*x^2)*
      Real.exp (-c*(p+b*x/c)^2) := by
  unfold gauss2
  rw [gauss_complete a b c x p hc,←Real.exp_add]
  congr 1
  ring

theorem gauss2_slice (a b c x:ℝ) (hc:0<c):
    ∫ p:ℝ,gauss2 a b c (x,p)=
      Real.exp (-(gaussDet a b c/c)*x^2)*Real.sqrt (Real.pi/c) := by
  simp_rw [gauss2_split a b c x _ hc.ne',integral_const_mul]
  rw [integral_add_right_eq_self (fun y:ℝ=>Real.exp (-c*y^2)),integral_gaussian]

theorem gauss2_slice_integrable (a b c x:ℝ) (hc:0<c):
    Integrable (fun p:ℝ=>gauss2 a b c (x,p)) := by
  simp_rw [gauss2_split a b c x _ hc.ne']
  apply Integrable.const_mul
  exact (integrable_exp_neg_mul_sq hc).comp_add_right (b*x/c)

theorem gauss2_integrable (a b c:ℝ) (hc:0<c) (hd:0<gaussDet a b c):
    Integrable (gauss2 a b c) := by
  have hm : Continuous (gauss2 a b c) := by unfold gauss2; fun_prop
  change Integrable (gauss2 a b c) (volume.prod volume)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun x=>gauss2_slice_integrable a b c x hc
  · have he (x p:ℝ):‖gauss2 a b c (x,p)‖=gauss2 a b c (x,p) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [he,gauss2_slice a b c _ hc]
    exact (integrable_exp_neg_mul_sq (div_pos hd hc)).mul_const _

theorem gauss2_integral (a b c:ℝ) (hc:0<c) (hd:0<gaussDet a b c):
    ∫ r:ℝ×ℝ,gauss2 a b c r=Real.pi/Real.sqrt (gaussDet a b c) := by
  change ∫ r:ℝ×ℝ,gauss2 a b c r ∂(volume.prod volume)=_
  rw [integral_prod _ (gauss2_integrable a b c hc hd)]
  simp_rw [gauss2_slice a b c _ hc,integral_mul_const,integral_gaussian]
  rw [←Real.sqrt_mul (div_nonneg Real.pi_pos.le (div_pos hd hc).le)]
  have he:Real.pi/(gaussDet a b c/c)*(Real.pi/c)=Real.pi^2/gaussDet a b c := by
    field_simp [hc.ne',hd.ne']
  rw [he,Real.sqrt_div (sq_nonneg Real.pi),Real.sqrt_sq Real.pi_pos.le]

end
end F19
