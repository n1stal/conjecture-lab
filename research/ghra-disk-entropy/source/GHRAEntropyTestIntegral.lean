module
public import GHRAEntropyUniformStereo

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Complex Real
open scoped BigOperators Classical ENNReal Topology
variable {K : Set ℂ}

theorem entropyRealMixture_le_zero {β:ℝ} (hβ:0≤β) :
    entropyRealMixture β≤entropyRealMixture 0 := by
  unfold entropyRealMixture entropyParamMeasure
  exact Measure.map_mono (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hβ) le_rfl) le_rfl)
    entropyMixMap_measurable

theorem entropyRealMixture_singleton {β:ℝ} (hβ:0≤β) (x:ℝ) :
    entropyRealMixture β {x}=0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ entropyRealMixture 0 {x} := entropyRealMixture_le_zero hβ _
    _ = 0 := by rw [entropyRealMixture_zero_density,withDensity_apply _ (measurableSet_singleton x)]; simp

theorem entropyArcsine_singleton (a:ℝ) (ha:0<a) (x:ℝ) : arcsineMeasure a {x}=0 := by
  rw [←lintegral_indicator_fun_one (measurableSet_singleton x)]
  rw [entropy_arcsine_lintegral a ha _ (measurable_const.indicator (measurableSet_singleton x))]
  have he : (fun t:ℝ=>entropyArcDensity a t*({x}:Set ℝ).indicator (fun _=>1) t)=ᵐ[volume] 0 := by
    filter_upwards [(Set.countable_singleton x).ae_notMem (volume:Measure ℝ)] with t ht
    simp [ht]
  rw [lintegral_congr_ae he]
  change (∫⁻ t:ℝ, (0:ℝ≥0∞))=0
  exact lintegral_zero

def entropyStereoLog (x t : ℝ) : ℝ := Real.log (dist (entropyStereo x) (entropyStereo t))

theorem entropyStereoLog_measurable (x:ℝ) : Measurable (entropyStereoLog x) :=
  Real.measurable_log.comp (continuous_const.dist entropyStereo_continuous).measurable

theorem entropyStereoLog_formula {x t:ℝ} (hxt:x≠t) :
    entropyStereoLog x t=Real.log 2+Real.log |x-t|-(1/2:ℝ)*Real.log (1+x^2)-
      (1/2:ℝ)*Real.log (1+t^2) := by
  unfold entropyStereoLog
  rw [entropyStereo_chord,Real.log_div (mul_ne_zero (by norm_num) (abs_ne_zero.mpr (sub_ne_zero.mpr hxt)))
    (mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' (Real.sqrt_pos.2 (by positivity)).ne'),
    Real.log_mul (by norm_num : (2:ℝ)≠0) (abs_ne_zero.mpr (sub_ne_zero.mpr hxt)),
    Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne' (Real.sqrt_pos.2 (by positivity)).ne',
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity)]
  ring

theorem entropyStereo_log_one (x:ℝ) :
    Real.log (dist (entropyStereo x) 1)=Real.log 2-(1/2:ℝ)*Real.log (1+x^2) := by
  rw [entropyStereo_chord_one,Real.log_div (by norm_num : (2:ℝ)≠0)
    (Real.sqrt_pos.2 (by positivity)).ne',Real.log_sqrt (by positivity)]
  ring

def entropyArcMean (a x : ℝ) : ℝ :=
  if |x|≤a then Real.log (a/2) else Real.log ((|x|+Real.sqrt (x^2-a^2))/2)

def entropyChordMean (u x : ℝ) : ℝ :=
  ∫ θ, entropyStereoLog x (entropyArcSize u*Real.cos θ) ∂angleMeasure

/-- Exact log chord mean on each component arcsine law, from the literal
Jensen log integrals and the diagonal's nullness. -/
theorem entropyChordMean_formula {u:ℝ} (hu0:0<u) (hu1:u<1) (x:ℝ) :
    entropyChordMean u x=Real.log 2+entropyArcMean (entropyArcSize u) x-
      (1/2:ℝ)*Real.log (1+x^2)-Real.log ((1+Real.sqrt (1+entropyArcSize u^2))/2) := by
  let a:=entropyArcSize u
  have ha : 0<a := entropyArcSize_pos hu0 hu1
  have hL:=arcsine_logIntegral a x ha
  have hB:=arcsine_logOnePlusSq_half a ha
  have hzero : arcsineMeasure a {x}=0 := entropyArcsine_singleton a ha x
  have hAE : (fun t:ℝ=>entropyStereoLog x t)=ᵐ[arcsineMeasure a]
      (fun t:ℝ=>Real.log 2+Real.log |x-t|-(1/2:ℝ)*Real.log (1+x^2)-(1/2:ℝ)*Real.log (1+t^2)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with t ht
    exact entropyStereoLog_formula (by simpa [eq_comm] using ht)
  have hInt : Integrable (fun t:ℝ=>entropyStereoLog x t) (arcsineMeasure a) :=
    (((integrable_const (Real.log 2)).add hL.1).sub (integrable_const _)).sub hB.1 |>.congr hAE.symm
  have hI : (∫ t,entropyStereoLog x t ∂arcsineMeasure a)=
      Real.log 2+entropyArcMean a x-(1/2:ℝ)*Real.log (1+x^2)-
       Real.log ((1+Real.sqrt (1+a^2))/2) := by
    have hc1 : Integrable (fun _ : ℝ=>Real.log 2) (arcsineMeasure a) := integrable_const _
    have hc2 : Integrable (fun _ : ℝ=>(1/2:ℝ)*Real.log (1+x^2)) (arcsineMeasure a) := integrable_const _
    have hAdd : Integrable (fun t:ℝ=>Real.log 2+Real.log |x-t|) (arcsineMeasure a) := hc1.add hL.1
    have hSub : Integrable (fun t:ℝ=>Real.log 2+Real.log |x-t|-(1/2:ℝ)*Real.log (1+x^2)) (arcsineMeasure a) := hAdd.sub hc2
    rw [integral_congr_ae hAE,integral_sub hSub hB.1,integral_sub hAdd hc2,integral_add hc1 hL.1,hB.2]
    rw [hL.2]
    simp [entropyArcMean]
  unfold arcsineMeasure at hI
  rw [integral_map (by fun_prop : AEMeasurable (fun θ:ℝ=>a*Real.cos θ) angleMeasure)
    (entropyStereoLog_measurable x).aestronglyMeasurable] at hI
  exact hI

/-- Joint integrable true logarithmic chord on the finite parameter law.
The beta-zero uniform circle comparison provides the integrability even
at the unbounded a_u as u tends to zero. -/
theorem entropyChordParam_integrable {β:ℝ} (hβ:0≤β) (x:ℝ) :
    Integrable (fun p:ℝ×ℝ=>entropyStereoLog x (entropyArcSize p.1*Real.cos p.2))
      (entropyParamMeasure β) := by
  have hi : Integrable (entropyStereoLog x) (entropyRealMixture β) :=
    (entropyCauchy_stereo_log_mean x).1.mono_measure (entropyRealMixture_le_zero hβ)
  unfold entropyRealMixture at hi
  exact (integrable_map_measure (entropyStereoLog_measurable x).aestronglyMeasurable
    entropyMixMap_measurable.aemeasurable).1 hi

theorem entropyChordMean_integrable {β:ℝ} (hβ:0≤β) (x:ℝ) :
    Integrable (fun u=>entropyChordMean u x) (volume.restrict (Ioo β 1)) :=
  (entropyChordParam_integrable hβ x).integral_prod_left

theorem entropyChordMean_integral {β:ℝ} (hβ:0≤β) (x:ℝ) :
    (∫ t,entropyStereoLog x t ∂entropyRealMixture β)=
      ∫ u in Ioo β 1,entropyChordMean u x ∂volume := by
  rw [entropyRealMixture,integral_map entropyMixMap_measurable.aemeasurable
    (entropyStereoLog_measurable x).aestronglyMeasurable]
  exact integral_prod _ (entropyChordParam_integrable hβ x)

theorem entropyChordMean_zero (x:ℝ) :
    (∫ u in Ioo (0:ℝ) 1,entropyChordMean u x ∂volume)=0 := by
  rw [← entropyChordMean_integral (by norm_num : (0:ℝ)≤0)]
  exact (entropyCauchy_stereo_log_mean x).2

/-- Splitting an integrable beta-zero mean at beta is exact (singleton
endpoint null); this supplies the removed-mixture comparison. -/
theorem entropyChordMean_split {β:ℝ} (hβ0:0<β) (hβ1:β<1) (x:ℝ) :
    (∫ u in Ioo β 1,entropyChordMean u x ∂volume)=
      -(∫ u in Ioo 0 β,entropyChordMean u x ∂volume) := by
  have hfull:=entropyChordMean_zero x
  have hi:=entropyChordMean_integrable (by norm_num : (0:ℝ)≤0) x
  have h₁ : IntegrableOn (fun u=>entropyChordMean u x) (Ioo 0 β) volume :=
    hi.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hβ1.le) le_rfl)
  have h₂ := entropyChordMean_integrable hβ0.le x
  simp_rw [restrict_Ioo_eq_restrict_Ioc] at hfull hi ⊢
  change Integrable (fun u=>entropyChordMean u x) (volume.restrict (Ioo 0 β)) at h₁
  rw [restrict_Ioo_eq_restrict_Ioc] at h₁ h₂
  rw [← Ioc_union_Ioc_eq_Ioc hβ0.le hβ1.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂] at hfull
  linarith

/-- The arcsine potential is at least its value at the center; exactly
constant on the closed support. -/
theorem entropyArcMean_ge_center {a:ℝ} (ha:0<a) (x:ℝ) :
    entropyArcMean a 0 ≤ entropyArcMean a x := by
  have h0 : entropyArcMean a 0=Real.log (a/2) := by simp [entropyArcMean,ha.le]
  rw [h0,entropyArcMean]
  split_ifs with h
  · exact le_rfl
  · exact Real.log_le_log (by positivity) (by linarith [le_of_not_ge h,Real.sqrt_nonneg (x^2-a^2)])

theorem entropyArcMean_eq_center {a:ℝ} (ha:0<a) {x:ℝ} (hx:|x|≤a) :
    entropyArcMean a x=entropyArcMean a 0 := by simp [entropyArcMean,hx,ha.le]

theorem entropyChordMean_diff {u:ℝ} (hu0:0<u) (hu1:u<1) (x:ℝ) :
    entropyChordMean u x-entropyChordMean u 0 =
      entropyArcMean (entropyArcSize u) x-entropyArcMean (entropyArcSize u) 0-
      (1/2:ℝ)*Real.log (1+x^2) := by
  rw [entropyChordMean_formula hu0 hu1,entropyChordMean_formula hu0 hu1]
  simp <;> ring

/-- The antipodal center value in the mixture, evaluated by the native
exact scalar log antiderivative supplied in GHRAEntropyBase. -/
theorem entropyChordMean_center {u:ℝ} (hu0:0<u) (hu1:u<1) :
    entropyChordMean u 0=Real.log 2+(Real.log (1-u)-Real.log (1+u))/2 := by
  have ha := entropyArcSize_pos hu0 hu1
  rw [entropyChordMean_formula hu0 hu1,entropyArcMean,if_pos (by simpa using ha.le),
    entropyArcSize_sqrt_one_add hu0 hu1]
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.log_one,mul_zero,sub_zero]
  rw [Real.log_div (by positivity) (by norm_num : (2:ℝ)≠0),
    Real.log_div (by positivity) (by norm_num : (2:ℝ)≠0)]
  unfold entropyArcSize
  rw [Real.log_div (Real.sqrt_pos.2 (by nlinarith : 0<1-u^2)).ne' hu0.ne',
    Real.log_sqrt (by nlinarith : 0≤1-u^2)]
  have h1 : 1-u^2=(1-u)*(1+u) := by ring
  have h2 : 1+u⁻¹=(1+u)/u := by field_simp [hu0.ne'] <;> ring
  rw [h1,Real.log_mul (by linarith : 1-u≠0) (by positivity : 1+u≠0),
    h2,Real.log_div (by positivity : 1+u≠0) hu0.ne']
  ring

end GHRAOne
