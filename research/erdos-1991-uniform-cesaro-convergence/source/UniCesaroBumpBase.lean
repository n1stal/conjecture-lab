module
public import CesaroChebBase
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
namespace Erdos1991Cesaro.Uniform
open Set Filter MeasureTheory Function
open scoped BigOperators Classical Topology ContDiff FourierTransform SchwartzMap

/-- An actual normalized, even, smooth compactly supported real bump. -/
structure SmoothBump (a : ℝ) where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  even : ∀ t, w (-t) = w t
  nonneg : ∀ t, 0 ≤ w t
  positive : ∀ t, |t| < a/2 → 0 < w t
  outside : ∀ t, a ≤ |t| → w t = 0
  integral_one : ∫ t, w t = 1

theorem exists_smooth_bump {a : ℝ} (ha : 0 < a) : Nonempty (SmoothBump a) := by
  let b : ContDiffBump (0 : ℝ) := ⟨a/2, a, by linarith, by linarith⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    b.normed_neg, b.nonneg_normed, ?_, ?_, b.integral_normed⟩⟩
  · intro t ht
    rw [b.normed_def]
    apply div_pos _ b.integral_pos
    apply b.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |t| < a
    linarith
  · intro t ht
    rw [b.normed_def, b.zero_of_le_dist, zero_div]
    rw [Real.dist_eq, sub_zero]
    exact ht

namespace SmoothBump
variable {a : ℝ} (w : SmoothBump a)

theorem integrable : Integrable w.w :=
  w.smooth.continuous.integrable_of_hasCompactSupport w.compact

theorem complexCompact : HasCompactSupport (fun t => (w.w t : ℂ)) := by
  exact w.compact.comp_left Complex.ofReal_zero

theorem complexSmooth : ContDiff ℝ ∞ (fun t => (w.w t : ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp w.smooth

/-- The actual bump as a native Schwartz map, used for the Poisson theorem. -/
def schwartz : 𝓢(ℝ,ℂ) := w.complexCompact.toSchwartzMap w.complexSmooth

@[simp] theorem schwartz_apply (t : ℝ) : w.schwartz t = (w.w t : ℂ) := rfl
end SmoothBump

/-- Fourier convention with frequency πu, i.e. Mathlib Fourier frequency u/2. -/
def bumpHat {a : ℝ} (w : SmoothBump a) (u : ℝ) : ℂ :=
  (𝓕 w.schwartz) (u/2)

theorem bumpHat_integral {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    bumpHat w u = ∫ t : ℝ, (w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I) := by
  rw [bumpHat, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [SmoothBump.schwartz_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private theorem bump_integrand_integrable {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    Integrable (fun t : ℝ => (w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hc := w.complexSmooth.continuous
    fun_prop
  · exact w.complexCompact.mul_right

theorem bumpHat_re_integral {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    (bumpHat w u).re = ∫ t : ℝ, w.w t * Real.cos (Real.pi*u*t) := by
  rw [bumpHat_integral]
  have h := integral_re (bump_integrand_integrable w u)
  change (∫ t : ℝ, ((w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I)).re) =
    (∫ t : ℝ, (w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I)).re at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  rw [show -Real.pi*u*t = -(Real.pi*u*t) by ring, Real.cos_neg]

theorem bumpHat_im_integral {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    (bumpHat w u).im = ∫ t : ℝ, w.w t * Real.sin (-Real.pi*u*t) := by
  rw [bumpHat_integral]
  have h := integral_im (bump_integrand_integrable w u)
  change (∫ t : ℝ, ((w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I)).im) =
    (∫ t : ℝ, (w.w t : ℂ)*Complex.exp (↑(-Real.pi*u*t)*Complex.I)).im at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

theorem bumpHat_im_zero {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    (bumpHat w u).im = 0 := by
  rw [bumpHat_im_integral]
  let f : ℝ → ℝ := fun t => w.w t * Real.sin (-Real.pi*u*t)
  have h := Measure.integral_comp_mul_left f (-1)
  have h' : (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa using h
  have hf : ∀ t, f (-t) = - f t := by
    intro t
    dsimp [f]
    rw [w.even, show -Real.pi*u*(-t) = -(-Real.pi*u*t) by ring, Real.sin_neg]
    ring
  simp_rw [hf, integral_neg] at h'
  change ∫ t : ℝ, f t = 0
  linarith

theorem bumpHat_even {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    bumpHat w (-u) = bumpHat w u := by
  apply Complex.ext
  · rw [bumpHat_re_integral, bumpHat_re_integral]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show Real.pi*(-u)*t = -(Real.pi*u*t) by ring, Real.cos_neg]
  · rw [bumpHat_im_zero, bumpHat_im_zero]

theorem bumpHat_zero {a : ℝ} (w : SmoothBump a) : bumpHat w 0 = 1 := by
  apply Complex.ext
  · rw [bumpHat_re_integral]
    simpa using w.integral_one
  · simp [bumpHat_im_zero]

theorem bumpHat_re_lower {a : ℝ} (w : SmoothBump a) (ha : 0 < a)
    (ha' : a < 1/4) {u : ℝ} (hu : |u| ≤ 1) :
    Real.cos (Real.pi*a) ≤ (bumpHat w u).re := by
  rw [bumpHat_re_integral]
  have hi : Integrable (fun t : ℝ => w.w t * Real.cos (Real.pi*u*t)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hc := w.smooth.continuous
      fun_prop
    · exact w.compact.mul_right
  have hscalar : Integrable (fun t : ℝ => Real.cos (Real.pi*a) * w.w t) :=
    w.integrable.const_mul _
  have hpoint : ∀ t : ℝ, Real.cos (Real.pi*a)*w.w t ≤
      w.w t*Real.cos (Real.pi*u*t) := by
    intro t
    by_cases ht : a ≤ |t|
    · simp [w.outside t ht]
    · have hpa : 0 ≤ Real.pi*a := by positivity
      have hpaπ : Real.pi*a ≤ Real.pi := by
        nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left ha' Real.pi_pos]
      have harg : |Real.pi*u*t| ≤ Real.pi*a := by
        rw [abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le]
        calc
          _ ≤ Real.pi*1*|t| := by gcongr
          _ ≤ Real.pi*a := by nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left (lt_of_not_ge ht) Real.pi_pos]
      have hcos : Real.cos (Real.pi*a) ≤ Real.cos (Real.pi*u*t) := by
        rw [← Real.cos_abs (Real.pi*u*t)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpaπ harg
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hcos (w.nonneg t)
  have h := integral_mono hscalar hi hpoint
  rwa [integral_const_mul, w.integral_one, mul_one] at h

theorem bumpHat_nonzero {a : ℝ} (w : SmoothBump a) (ha : 0 < a)
    (ha' : a < 1/4) {u : ℝ} (hu : |u| ≤ 1) : bumpHat w u ≠ 0 := by
  have hp : 0 < Real.cos (Real.pi*a) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos ha,
      mul_lt_mul_of_pos_left ha' Real.pi_pos]
  intro h
  have h' := bumpHat_re_lower w ha ha' hu
  rw [h, Complex.zero_re] at h'
  linarith

/-- The bump transform itself, at the stated convention, is a Schwartz map. -/
def bumpHatSchwartz {a : ℝ} (w : SmoothBump a) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ ℝ (1/2) (by norm_num)).toContinuousLinearEquiv)
    (𝓕 w.schwartz)

@[simp] theorem bumpHatSchwartz_apply {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    bumpHatSchwartz w u = bumpHat w u := by
  rw [bumpHatSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change (𝓕 w.schwartz) ((1/2:ℝ)*u) = (𝓕 w.schwartz) (u/2)
  congr 1
  ring

theorem bumpHat_smooth {a : ℝ} (w : SmoothBump a) : ContDiff ℝ ∞ (bumpHat w) := by
  convert (bumpHatSchwartz w).smooth ⊤ using 1
  ext x
  simp

#print axioms exists_smooth_bump
#print axioms bumpHat_re_lower
#print axioms bumpHat_smooth
end Erdos1991Cesaro.Uniform
