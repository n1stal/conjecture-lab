module
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Topology ComplexConjugate

namespace GHRAOne

/-- The normalized angular law. Its actual measure, rather than an informal
mean, is used in the arc mixture. -/
def angleMeasure : Measure ℝ :=
  ENNReal.ofReal (1/(2*Real.pi)) • volume.restrict (Icc 0 (2*Real.pi))

instance angleMeasure_probability : IsProbabilityMeasure angleMeasure := by
  constructor
  rw [angleMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

/-- The true arcsine probability of radius a is the pushforward of the
uniform angular law under cosine. -/
def arcsineMeasure (a : ℝ) : Measure ℝ :=
  Measure.map (fun θ : ℝ => a*Real.cos θ) angleMeasure

instance arcsineMeasure_probability (a : ℝ) : IsProbabilityMeasure (arcsineMeasure a) := by
  constructor
  rw [arcsineMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem angle_integral_circleAverage (f : ℂ → ℝ) :
    (∫ θ, f (circleMap 0 1 θ) ∂angleMeasure) = Real.circleAverage f 0 1 := by
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Icc_eq_integral_Ioc]
  simp [one_div]

theorem angle_integrable_of_circleIntegrable {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) :
    Integrable (fun θ => f (circleMap 0 1 θ)) angleMeasure := by
  have hi : IntervalIntegrable (fun θ => f (circleMap 0 1 θ)) volume 0
      (2*Real.pi) := hf
  unfold angleMeasure
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mp hi).smul_measure
    ENNReal.ofReal_ne_top

/-- The quadratic factorization of the affine real projection of the
unit circle: the roots may coincide, but are never zero. -/
private theorem chord_norm_factor (a : ℝ) (ζ r s u : ℂ) (ha : 0<a)
    (hsum : (a:ℂ)*(r+s)=2*ζ) (hprod : r*s=1) (hu : ‖u‖=1) :
    ‖ζ-(a*u.re:ℝ)‖ = (a/2)*‖u-r‖*‖u-s‖ := by
  have hconj : u * conj u = 1 := by
    simpa [hu] using Complex.mul_conj' u
  have haux : u * ((2*u.re:ℝ):ℂ) = u^2+1 := by
    rw [← Complex.add_conj u, mul_add, hconj, pow_two]
  have hfactor : u*(ζ-(a*u.re:ℝ)) = -((a:ℂ)/2)*(u-r)*(u-s) := by
    calc
      _ = u*ζ - ((a:ℂ)/2)*(u*((2*u.re:ℝ):ℂ)) := by push_cast; ring
      _ = u*ζ - ((a:ℂ)/2)*(u^2+1) := by rw [haux]
      _ = -((a:ℂ)/2)*(u-r)*(u-s) := by
        linear_combination -(u/2)*hsum + ((a:ℂ)/2)*hprod
  have hh := congrArg (fun z : ℂ => ‖z‖) hfactor
  simpa [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, hu] using hh

/-- Jensen's circle mean gives the exact log integral of the real
projection in terms of the two quadratic roots, including the singular
boundary case when one or both roots are on the unit circle. -/
private theorem circle_log_projection_factor (a : ℝ) (ζ r s : ℂ) (ha : 0<a)
    (hsum : (a:ℂ)*(r+s)=2*ζ) (hprod : r*s=1) :
    CircleIntegrable (fun u : ℂ => Real.log ‖ζ-(a*u.re:ℝ)‖) 0 1 ∧
      Real.circleAverage (fun u : ℂ => Real.log ‖ζ-(a*u.re:ℝ)‖) 0 1 =
        Real.log (a/2)+Real.posLog ‖r‖+Real.posLog ‖s‖ := by
  let f : ℂ → ℝ := fun u => Real.log ‖ζ-(a*u.re:ℝ)‖
  let c : ℂ → ℝ := fun _ => Real.log (a/2)
  let g : ℂ → ℝ := fun u => Real.log ‖u-r‖
  let h : ℂ → ℝ := fun u => Real.log ‖u-s‖
  have hc : CircleIntegrable c 0 1 := circleIntegrable_const _ _ _
  have hg : CircleIntegrable g 0 1 := circleIntegrable_log_norm_sub_const 1
  have hh : CircleIntegrable h 0 1 := circleIntegrable_log_norm_sub_const 1
  have hfinit : ({r,s} : Set ℂ).Finite := (finite_singleton s).insert r
  have hfin : (({r,s} : Set ℂ)ᶜ) ∈ codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|) :=
    compl_finite_mem_codiscreteWithin hfinit
  have heq : f =ᶠ[codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|)]
      (fun u => c u+g u+h u) := by
    filter_upwards [hfin, self_mem_codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|)] with u hu huc
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hu
    have hn : ‖u‖=1 := by simpa only [mem_sphere_iff_norm, sub_zero, abs_one] using huc
    dsimp [f,c,g,h]
    rw [chord_norm_factor a ζ r s u ha hsum hprod hn,
      Real.log_mul (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.1)))
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.2)),
      Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.1))]
  refine ⟨?_,?_⟩
  · exact CircleIntegrable.congr_codiscreteWithin heq.symm ((hc.add hg).add hh)
  change Real.circleAverage f 0 1 = _
  rw [Real.circleAverage_congr_codiscreteWithin heq (by norm_num)]
  change Real.circleAverage ((c+g)+h) 0 1 = _
  rw [Real.circleAverage_add (hc.add hg) hh, Real.circleAverage_add hc hg]
  simp [c,g,h,Real.circleAverage_const, circleAverage_log_norm_sub_const_eq_posLog]

/-- The arcsine logarithmic integral for any complex point via its two
quadratic roots. This uses the real angle law and Jensen, not a diagonal
choice of log(0) to replace an infinite potential. -/
theorem arcsine_logNorm_factor (a : ℝ) (ζ r s : ℂ) (ha : 0<a)
    (hsum : (a:ℂ)*(r+s)=2*ζ) (hprod : r*s=1) :
    Integrable (fun t : ℝ => Real.log ‖ζ-(t:ℂ)‖) (arcsineMeasure a) ∧
    (∫ t, Real.log ‖ζ-(t:ℂ)‖ ∂arcsineMeasure a) =
      Real.log (a/2)+Real.posLog ‖r‖+Real.posLog ‖s‖ := by
  obtain ⟨hInt,hMean⟩ := circle_log_projection_factor a ζ r s ha hsum hprod
  have hφ : Measurable (fun θ : ℝ => a*Real.cos θ) := by fun_prop
  have hf : Measurable (fun t : ℝ => Real.log ‖ζ-(t:ℂ)‖) :=
    Real.measurable_log.comp (by fun_prop)
  have hi : Integrable (fun θ : ℝ => Real.log ‖ζ-(a*Real.cos θ:ℝ)‖) angleMeasure := by
    simpa only [circleMap_zero_re, one_mul] using angle_integrable_of_circleIntegrable hInt
  refine ⟨?_,?_⟩
  · unfold arcsineMeasure
    exact (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mpr
      (by simpa only [Function.comp_def] using hi)
  rw [arcsineMeasure, integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  calc
    _ = Real.circleAverage (fun u : ℂ => Real.log ‖ζ-(a*u.re:ℝ)‖) 0 1 := by
      simpa only [circleMap_zero_re, one_mul] using angle_integral_circleAverage
        (fun u : ℂ => Real.log ‖ζ-(a*u.re:ℝ)‖)
    _ = _ := hMean

private theorem posLog_small_norm (z : ℂ) (hz : ‖z‖ ≤ 1) : Real.posLog ‖z‖ = 0 :=
  (Real.posLog_eq_zero_iff _).mpr (by simpa [abs_of_nonneg (norm_nonneg z)] using hz)

private theorem posLog_large_norm (z : ℂ) (hz : 1 ≤ ‖z‖) :
    Real.posLog ‖z‖ = Real.log ‖z‖ :=
  Real.posLog_eq_log (by simpa [abs_of_nonneg (norm_nonneg z)] using hz)

private theorem norm_other_root_le {r s : ℂ} (hp : r*s=1) (hr : 1≤‖r‖) : ‖s‖≤1 := by
  have hm : ‖r‖*‖s‖=1 := by rw [←norm_mul,hp,norm_one]
  have h : ‖s‖ ≤ ‖r‖*‖s‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (norm_nonneg s)
  linarith

/-- Exact logarithmic potential of the arcsine law, with true
integrability even at the endpoints or inside its supporting interval. -/
theorem arcsine_logIntegral (a x : ℝ) (ha : 0<a) :
    Integrable (fun t => Real.log |x-t|) (arcsineMeasure a) ∧
      (∫ t, Real.log |x-t| ∂arcsineMeasure a) =
        if |x|≤a then Real.log (a/2)
        else Real.log ((|x|+Real.sqrt (x^2-a^2))/2) := by
  by_cases hx : |x|≤a
  · let q := Real.sqrt (a^2-x^2)
    have hqeq : q^2=a^2-x^2 := Real.sq_sqrt (by
      have h := (sq_le_sq₀ (abs_nonneg x) ha.le).mpr hx
      rw [sq_abs] at h
      linarith)
    let r : ℂ := ⟨x/a,q/a⟩
    let s : ℂ := ⟨x/a,-q/a⟩
    have hsum : (a:ℂ)*(r+s)=2*(x:ℂ) := by
      apply Complex.ext <;> simp [r,s,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im] <;> field_simp [ha.ne'] <;> simp [ha.ne'] <;>
        first | exact Or.inl True.intro | ring
      all_goals exact Or.inl True.intro
    have hprod : r*s=1 := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.one_re, r, s]
        field_simp [ha.ne'] <;> nlinarith [hqeq]
      · simp only [Complex.mul_im, Complex.one_im, r, s]
        ring
    have hrr : ‖r‖=1 := by
      have h : ‖r‖^2=1 := by
        rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
        dsimp [r]
        field_simp [ha.ne'] <;> nlinarith [hqeq]
      apply le_antisymm
      · exact (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp (by rw [h]; norm_num)
      · exact (sq_le_sq₀ zero_le_one (norm_nonneg r)).mp (by rw [h]; norm_num)
    obtain ⟨hi,he⟩ := arcsine_logNorm_factor a (x:ℂ) r s ha hsum hprod
    have hs : ‖s‖≤1 := norm_other_root_le hprod (by rw [hrr])
    rw [posLog_small_norm r (by rw [hrr]),posLog_small_norm s hs,add_zero,add_zero] at he
    refine ⟨?_,?_⟩
    · simpa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hi
    · simpa [hx,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he
  · have hax : a < |x| := lt_of_not_ge hx
    let d := Real.sqrt (x^2-a^2)
    have hd : 0≤d := Real.sqrt_nonneg _
    have hdeq : d^2=x^2-a^2 := Real.sq_sqrt (by
      have h := (sq_le_sq₀ ha.le (abs_nonneg x)).mpr hax.le
      rw [sq_abs] at h
      linarith)
    let t := if 0≤x then d else -d
    have hteq : t^2=x^2-a^2 := by dsimp [t]; split <;> nlinarith [hdeq]
    let r : ℂ := ((x+t)/a:ℝ)
    let s : ℂ := ((x-t)/a:ℝ)
    have hsumR : a*((x+t)/a+(x-t)/a)=2*x := by field_simp [ha.ne'] <;> ring
    have hpR : ((x+t)/a)*((x-t)/a)=1 := by
      field_simp [ha.ne'] <;> nlinarith [hteq]
    have hsum : (a:ℂ)*(r+s)=2*(x:ℂ) := by
      dsimp [r,s]; exact_mod_cast hsumR
    have hp : r*s=1 := by dsimp [r,s]; exact_mod_cast hpR
    have hrn : ‖r‖=(|x|+d)/a := by
      rw [show r=(((x+t)/a:ℝ):ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_div,abs_of_pos ha]
      congr 1
      dsimp [t]
      split_ifs with h
      · rw [abs_of_nonneg h,abs_of_nonneg (add_nonneg h hd)]
      · have h' : x<0 := lt_of_not_ge h
        rw [abs_of_neg h',abs_of_nonpos (by linarith : x + -d ≤ 0)]
        ring
    have hr1 : 1≤‖r‖ := by
      rw [hrn,le_div_iff₀ ha]
      linarith [hd,hax]
    have hs1 := norm_other_root_le hp hr1
    obtain ⟨hi,he⟩ := arcsine_logNorm_factor a (x:ℂ) r s ha hsum hp
    have harg : 0<(|x|+d)/a := div_pos (by linarith [hax,hd,ha]) ha
    have hlog : Real.log (a/2)+Real.posLog ‖r‖+Real.posLog ‖s‖ =
        Real.log ((|x|+d)/2) := by
      rw [posLog_large_norm r hr1,posLog_small_norm s hs1,add_zero,hrn,
        ←Real.log_mul (by positivity) harg.ne']
      congr 1
      field_simp [ha.ne']
    rw [hlog] at he
    refine ⟨?_,?_⟩
    · simpa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hi
    · simpa [hx,d,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

/-- The corresponding arcsine value at the imaginary unit gives the
second stereographic logarithm in the circle potential. -/
theorem arcsine_logOnePlusSq_half (a : ℝ) (ha : 0<a) :
    Integrable (fun t : ℝ => (1/2:ℝ)*Real.log (1+t^2)) (arcsineMeasure a) ∧
      (∫ t, (1/2:ℝ)*Real.log (1+t^2) ∂arcsineMeasure a) =
        Real.log ((1+Real.sqrt (1+a^2))/2) := by
  let q := Real.sqrt (1+a^2)
  have hq : 0≤q := Real.sqrt_nonneg _
  have hqeq : q^2=1+a^2 := Real.sq_sqrt (by positivity)
  let r : ℂ := ⟨0,(1+q)/a⟩
  let s : ℂ := ⟨0,(1-q)/a⟩
  have hsum : (a:ℂ)*(r+s)=2*Complex.I := by
    apply Complex.ext <;> simp [r,s,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> field_simp [ha.ne'] <;> ring
  have hprod : r*s=1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re, r, s]
      field_simp [ha.ne'] <;> nlinarith [hqeq]
    · simp only [Complex.mul_im, Complex.one_im, r, s]
      ring
  have hrn : ‖r‖=(1+q)/a := by
    rw [Complex.norm_def,Complex.normSq_apply]
    dsimp [r]
    rw [zero_mul,zero_add,←pow_two,Real.sqrt_sq (by positivity)]
  have hr1 : 1≤‖r‖ := by
    have hqa : a≤q := (sq_le_sq₀ ha.le hq).mp (by nlinarith [hqeq])
    rw [hrn,le_div_iff₀ ha]; linarith
  have hs1 := norm_other_root_le hprod hr1
  obtain ⟨hi,he⟩ := arcsine_logNorm_factor a Complex.I r s ha hsum hprod
  have hlog : Real.log (a/2)+Real.posLog ‖r‖+Real.posLog ‖s‖ = Real.log ((1+q)/2) := by
    rw [posLog_large_norm r hr1,posLog_small_norm s hs1,add_zero,hrn,
      ←Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [ha.ne']
  rw [hlog] at he
  have hfun : (fun t : ℝ => Real.log ‖Complex.I-(t:ℂ)‖) =
      (fun t : ℝ => (1/2:ℝ)*Real.log (1+t^2)) := by
    funext t
    have hh : ‖Complex.I-(t:ℂ)‖^2=1+t^2 := by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp [Complex.sub_re,Complex.sub_im] <;> ring
    rw [← hh,Real.log_pow]
    ring
  rw [hfun] at hi he
  exact ⟨hi,by simpa [q] using he⟩

/-- Angle-side versions for Fubini in the actual product mixture. -/
theorem angle_logIntegral (a x : ℝ) (ha : 0<a) :
    Integrable (fun θ => Real.log |x-a*Real.cos θ|) angleMeasure ∧
      (∫ θ, Real.log |x-a*Real.cos θ| ∂angleMeasure) =
        if |x|≤a then Real.log (a/2)
        else Real.log ((|x|+Real.sqrt (x^2-a^2))/2) := by
  obtain ⟨hi,he⟩ := arcsine_logIntegral a x ha
  have hφ : Measurable (fun θ : ℝ => a*Real.cos θ) := by fun_prop
  have hf : Measurable (fun t : ℝ => Real.log |x-t|) := Real.measurable_log.comp (by fun_prop)
  unfold arcsineMeasure at hi he
  exact ⟨by simpa [Function.comp_def] using hi.comp_aemeasurable hφ.aemeasurable,
    (integral_map hφ.aemeasurable hf.aestronglyMeasurable).symm.trans he⟩

theorem angle_logOnePlusSq_half (a : ℝ) (ha : 0<a) :
    Integrable (fun θ => (1/2:ℝ)*Real.log (1+(a*Real.cos θ)^2)) angleMeasure ∧
      (∫ θ, (1/2:ℝ)*Real.log (1+(a*Real.cos θ)^2) ∂angleMeasure) =
        Real.log ((1+Real.sqrt (1+a^2))/2) := by
  obtain ⟨hi,he⟩ := arcsine_logOnePlusSq_half a ha
  have hφ : Measurable (fun θ : ℝ => a*Real.cos θ) := by fun_prop
  have hf : Measurable (fun t : ℝ => (1/2:ℝ)*Real.log (1+t^2)) :=
    measurable_const.mul (Real.measurable_log.comp (by fun_prop))
  unfold arcsineMeasure at hi he
  exact ⟨by simpa [Function.comp_def] using hi.comp_aemeasurable hφ.aemeasurable,
    (integral_map hφ.aemeasurable hf.aestronglyMeasurable).symm.trans he⟩

end GHRAOne
