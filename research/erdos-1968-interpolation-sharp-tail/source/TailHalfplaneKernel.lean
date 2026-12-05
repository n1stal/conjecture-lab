module
public import TailBase
public import GHRAEntropyUniformStereo
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Interval

/-- Actual Poisson law at x+ih, as a density on the full real line. -/
def poissonMeasure (h x : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (poissonKernel h (x-y)))

theorem poissonKernel_nonneg {h : ℝ} (hh : 0≤h) (t:ℝ) : 0≤poissonKernel h t := by
  unfold poissonKernel; positivity

theorem poissonKernel_pos {h : ℝ} (hh : 0<h) (t:ℝ) : 0<poissonKernel h t := by
  unfold poissonKernel; positivity

theorem poissonKernel_even (h t:ℝ) : poissonKernel h (-t)=poissonKernel h t := by
  simp [poissonKernel]

theorem poissonKernel_continuous {h:ℝ} (hh:0<h) : Continuous (poissonKernel h) := by
  unfold poissonKernel
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
    (fun t => by positivity)

theorem poissonMeasure_density_measurable (h x:ℝ) :
    Measurable (fun y=>ENNReal.ofReal (poissonKernel h (x-y))) := by
  unfold poissonKernel
  exact Measurable.ennreal_ofReal (by fun_prop)

/-- Affine transport of the already proved literal Cauchy density.  This
uses the actual GHRA beta-zero law, not an assumed half-plane identity. -/
theorem poissonMeasure_map_cauchy (h x:ℝ) (hh:0<h) :
    Measure.map (fun t:ℝ=>x-h*t) (GHRAOne.entropyRealMixture 0)=poissonMeasure h x := by
  let f : ℝ→ℝ := fun t=>x-h*t
  have hfm : Measurable f := by fun_prop
  have hfi : Function.Injective f := by
    intro u v he
    dsimp [f] at he
    have H : h*(u-v)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hh.ne')
  have hf : ∀ t∈(univ:Set ℝ), HasDerivWithinAt f (-h) univ t := by
    intro t ht
    convert ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul h)).hasDerivWithinAt (s:=univ) using 1
    · funext z; rfl
    · ring
  have hsurj : f '' (univ:Set ℝ)=univ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      refine ⟨(x-y)/h,mem_univ _,?_⟩
      dsimp [f]
      field_simp [hh.ne'] <;> ring
  change Measure.map f _ = _
  ext s hs
  rw [poissonMeasure,Measure.map_apply hfm hs,withDensity_apply _ hs]
  let H : ℝ→ℝ≥0∞ := s.indicator (fun _=>1)
  have hH : Measurable H := measurable_const.indicator hs
  have hL : (∫⁻ t, H (f t) ∂GHRAOne.entropyRealMixture 0)=
        ∫⁻ t,GHRAOne.entropyCauchyDensity t*H (f t) :=
    GHRAOne.entropyRealMixture_zero_lintegral (H ∘ f) (hH.comp hfm)
  have hleft : (∫⁻ t,H (f t) ∂GHRAOne.entropyRealMixture 0)=
      (GHRAOne.entropyRealMixture 0) (f ⁻¹' s) := by
    rw [←lintegral_map hH hfm,show H=s.indicator (fun _=>1) by rfl,
      lintegral_indicator_fun_one hs,Measure.map_apply hfm hs]
  rw [←hleft,hL,←lintegral_indicator hs]
  let k : ℝ→ℝ≥0∞ := fun y=>ENNReal.ofReal (poissonKernel h (x-y))*H y
  have hk : (s.indicator (fun y=>ENNReal.ofReal (poissonKernel h (x-y))))=k := by
    funext y
    by_cases hy:y∈s <;> simp [k,H,hy]
  rw [hk]
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hf hfi.injOn k
  simp only [hsurj,Measure.restrict_univ] at hJ
  rw [hJ]
  apply lintegral_congr
  intro t
  have hcoef : h*poissonKernel h (x-f t)=1/(Real.pi*(1+t^2)) := by
    unfold poissonKernel
    dsimp [f]
    have hd : Real.pi*(h^2+(x-(x-h*t))^2)≠0 := by positivity
    have hd' : Real.pi*(1+t^2)≠0 := by positivity
    field_simp [hd,hd'] <;> ring
  simp only [k,abs_neg,abs_of_pos hh,←mul_assoc,←ENNReal.ofReal_mul hh.le]
  rw [hcoef,GHRAOne.entropyCauchyDensity]

/-- Positive-height Poisson measure is exactly a probability. -/
theorem poissonMeasure_probability (h x:ℝ) (hh:0<h) : IsProbabilityMeasure (poissonMeasure h x) := by
  constructor
  rw [←poissonMeasure_map_cauchy h x hh,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,GHRAOne.entropyRealMixture_mass (by norm_num : (0:ℝ)≤1)]
  norm_num

theorem poissonMeasure_integral (h x:ℝ) (hh:0<h) (g:ℝ→ℝ) :
    (∫ y,g y ∂poissonMeasure h x)=∫ y,poissonKernel h (x-y)*g y := by
  unfold poissonMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (poissonMeasure_density_measurable h x)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (poissonKernel_nonneg hh.le _),smul_eq_mul]

theorem poissonKernel_translate_integrable {h:ℝ} (hh:0<h) (x:ℝ) :
    Integrable (fun y=>poissonKernel h (x-y)) := by
  letI : IsProbabilityMeasure (poissonMeasure h x) := poissonMeasure_probability h x hh
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (poissonMeasure h x) := integrable_const _
  unfold poissonMeasure at hi
  have H := (integrable_withDensity_iff_integrable_smul'
    (poissonMeasure_density_measurable h x) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp hi
  simpa only [ENNReal.toReal_ofReal (poissonKernel_nonneg hh.le _),smul_eq_mul,mul_one] using H

theorem poissonKernel_translate_integral {h:ℝ} (hh:0<h) (x:ℝ) :
    (∫ y,poissonKernel h (x-y))=1 := by
  letI : IsProbabilityMeasure (poissonMeasure h x) := poissonMeasure_probability h x hh
  have hI := poissonMeasure_integral h x hh (fun _=>(1:ℝ))
  rw [integral_const,probReal_univ,one_smul] at hI
  simpa only [mul_one] using hI.symm

/-- Analytic antiderivative of the literal Poisson density on an interval. -/
theorem poisson_interval_integral (h x l u:ℝ) (hh:0<h) (hlu:l≤u) :
    (∫ t in Icc l u,poissonKernel h (t-x) ∂volume)=
      (Real.arctan ((u-x)/h)-Real.arctan ((l-x)/h))/Real.pi := by
  let f : ℝ→ℝ := fun t=>Real.arctan ((t-x)/h)/Real.pi
  have hf (t:ℝ) : HasDerivAt f (poissonKernel h (t-x)) t := by
    have hin : HasDerivAt (fun v:ℝ=>(v-x)/h) (1/h) t := by
      exact ((hasDerivAt_id t).sub_const x).div_const h
    have hout := ((Real.hasDerivAt_arctan ((t-x)/h)).comp t hin).div_const Real.pi
    convert hout using 1 <;> dsimp [f, poissonKernel, Function.comp_def] <;>
      field_simp [hh.ne',Real.pi_ne_zero,show 1+((t-x)/h)^2≠0 by positivity,
        show h^2+(t-x)^2≠0 by positivity] <;> ring
  have hi : IntervalIntegrable (fun t=>poissonKernel h (t-x)) volume l u :=
    ((poissonKernel_continuous hh).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hf t) hi]
  dsimp [f]
  ring


theorem poissonKernel_integrable {h:ℝ} (hh:0<h) : Integrable (poissonKernel h) := by
  simpa [zero_sub,poissonKernel_even] using poissonKernel_translate_integrable hh 0

theorem poissonKernel_integral {h:ℝ} (hh:0<h) : (∫ t,poissonKernel h t)=1 := by
  simpa [zero_sub,poissonKernel_even] using poissonKernel_translate_integral hh 0

theorem poissonMeasure_real_apply (h x:ℝ) (hh:0<h) {s:Set ℝ} (hs:MeasurableSet s) :
    (poissonMeasure h x).real s = ∫ y in s,poissonKernel h (x-y) := by
  have hi : IntegrableOn (fun y=>poissonKernel h (x-y)) s volume :=
    (poissonKernel_translate_integrable hh x).integrableOn
  have hp : ∀ᵐ y ∂volume.restrict s,0≤poissonKernel h (x-y) :=
    Eventually.of_forall fun y=>poissonKernel_nonneg hh.le _
  rw [measureReal_def,poissonMeasure,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal hi hp,ENNReal.toReal_ofReal (integral_nonneg fun y=>poissonKernel_nonneg hh.le _)]

/-- With height scaled by h, a single real tail radius works for all h,x. -/
theorem poissonKernel_uniform_tail {τ:ℝ}(hτ:0<τ) :
    ∃ Q:ℝ,0<Q ∧ ∀ h:ℝ,0<h→∀ x:ℝ,
      (∫ y in {y:ℝ| Q*h < |x-y|},poissonKernel h (x-y))≤τ := by
  let μ := GHRAOne.entropyRealMixture 0
  letI : IsProbabilityMeasure μ := ⟨by dsimp [μ]; rw [GHRAOne.entropyRealMixture_mass (by norm_num : (0:ℝ)≤1)]; norm_num⟩
  let T : ℕ→Set ℝ := fun k=>{t | (k:ℝ)+1 < |t|}
  have hTm (k:ℕ) : MeasurableSet (T k) := measurableSet_lt measurable_const (by fun_prop)
  have hTa : Antitone T := by
    intro i j hij t ht
    have H : (i:ℝ)+1≤(j:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hij
    exact H.trans_lt ht
  have hInt : (⋂ k,T k)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro t ht
    obtain ⟨k,hk⟩:=exists_nat_gt |t|
    have h := Set.mem_iInter.mp ht k
    change (k:ℝ)+1 < |t| at h
    linarith
  have hInf : (⨅ k,μ (T k))=0 := by
    rw [←hTa.measure_iInter (fun k=>(hTm k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
      hInt,measure_empty]
  obtain ⟨k,hk⟩:=iInf_lt_iff.mp (show (⨅ k,μ (T k))<ENNReal.ofReal τ by rw [hInf]; exact ENNReal.ofReal_pos.mpr hτ)
  let Q : ℝ := (k:ℝ)+1
  have hQ : 0<Q := by dsimp [Q]; positivity
  refine ⟨Q,hQ,?_⟩
  intro h hh x
  let S : Set ℝ := {y | Q*h < |x-y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hpre : (fun t:ℝ=>x-h*t) ⁻¹' S = T k := by
    ext t
    change Q*h < |x-(x-h*t)| ↔ Q < |t|
    rw [show x-(x-h*t)=h*t by ring,abs_mul,abs_of_pos hh,mul_comm Q h]
    constructor
    · intro ht
      exact lt_of_mul_lt_mul_left ht hh.le
    · intro ht
      exact mul_lt_mul_of_pos_left ht hh
  rw [←poissonMeasure_real_apply h x hh hS,measureReal_def,←poissonMeasure_map_cauchy h x hh,
    Measure.map_apply (by fun_prop) hS,hpre]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hk.le |>.trans_eq
    (ENNReal.toReal_ofReal hτ.le)

end Erdos1968Tail
