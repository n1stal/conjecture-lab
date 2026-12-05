module
public import GHRAEntropyCauchy
public import GHRAEntropyMean

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Complex Real Metric
open scoped BigOperators Classical ENNReal Topology

/-- Exact tan parametrization of the beta-zero Cauchy law. -/
theorem entropyCauchy_tan_lintegral (H : ℝ→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t,H t ∂entropyRealMixture 0)=
      ENNReal.ofReal (1/Real.pi)*∫⁻ θ in Ioo (-(Real.pi/2)) (Real.pi/2),H (Real.tan θ) := by
  rw [entropyRealMixture_zero_lintegral H hH]
  let I : Set ℝ := Ioo (-(Real.pi/2)) (Real.pi/2)
  have him : Real.tan '' I=univ := by
    ext t
    constructor
    · intro _; trivial
    · intro _
      exact ⟨Real.arctan t,⟨Real.neg_pi_div_two_lt_arctan t,Real.arctan_lt_pi_div_two t⟩,Real.tan_arctan t⟩
  have hf : ∀ θ∈I, HasDerivWithinAt Real.tan (1/Real.cos θ^2) I θ := by
    intro θ hθ
    exact (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hθ).ne').hasDerivWithinAt
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul (show MeasurableSet I from measurableSet_Ioo)
    hf Real.strictMonoOn_tan.injOn (fun t=>entropyCauchyDensity t*H t)
  rw [him,Measure.restrict_univ] at hJ
  have hMt : Measurable Real.tan := by
    have heq : Real.tan = fun θ=>Real.sin θ/Real.cos θ := funext Real.tan_eq_sin_div_cos
    rw [heq]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hHt : Measurable (fun θ : ℝ=>H (Real.tan θ)) := hH.comp hMt
  rw [hJ,←lintegral_const_mul _ hHt]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with θ hθ
  have hc := Real.cos_pos_of_mem_Ioo hθ
  have htan : (1+Real.tan θ^2)*Real.cos θ^2=1 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [entropyCauchyDensity,abs_of_nonneg (by positivity : 0≤1/Real.cos θ^2),←mul_assoc,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/Real.cos θ^2)]
  have hcoef : (1/Real.cos θ^2)*(1/(Real.pi*(1+Real.tan θ^2))) = 1/Real.pi := by
    field_simp [hc.ne',Real.pi_ne_zero,show 1+Real.tan θ^2≠0 by positivity]
    nlinarith [congrArg (fun z : ℝ=>Real.pi*z) htan]
  rw [hcoef]

private theorem entropyStereo_tan {θ:ℝ} (hθ : θ∈Ioo (-(Real.pi/2)) (Real.pi/2)) :
    entropyStereo (Real.tan θ)=circleMap (0:ℂ) 1 (Real.pi-2*θ) := by
  have hc:=Real.cos_pos_of_mem_Ioo hθ
  unfold entropyStereo
  apply (div_eq_iff (entropyStereo_denom_ne (Real.tan θ))).2
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,Complex.mul_re,
      Complex.sub_re,sub_zero,Complex.sub_im,Complex.ofReal_im,Complex.I_im,zero_sub,
      circleMap_zero_re,one_mul,circleMap_zero_im,Real.cos_pi_sub,Real.cos_two_mul,
      Real.sin_pi_sub,Real.sin_two_mul,Real.tan_eq_sin_div_cos]
    field_simp [hc.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ,congrArg (fun z:ℝ=>2*Real.sin θ*z) (Real.sin_sq_add_cos_sq θ)]
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,Complex.mul_im,
      Complex.sub_re,Complex.ofReal_re,Complex.I_re,sub_zero,Complex.sub_im,zero_sub,
      circleMap_zero_re,one_mul,circleMap_zero_im,Real.cos_pi_sub,Real.cos_two_mul,
      Real.sin_pi_sub,Real.sin_two_mul,Real.tan_eq_sin_div_cos]
    field_simp [hc.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Exact pushforward of the beta-zero stereo mixture is uniform arclength
on the actual unit circle. This is the comparison law used to remove all
endpoint derivative calculations from the test-potential maximum. -/
theorem entropyCauchy_stereo_map :
    Measure.map entropyStereo (entropyRealMixture 0)=
      Measure.map (circleMap (0:ℂ) 1) angleMeasure := by
  ext s hs
  let H : ℂ→ℝ≥0∞ := s.indicator (fun _=>1)
  have hH : Measurable H := measurable_const.indicator hs
  have hL := entropyCauchy_tan_lintegral (H ∘ entropyStereo)
      (hH.comp entropyStereo_continuous.measurable)
  change (∫⁻ t,H (entropyStereo t) ∂entropyRealMixture 0) = _ at hL
  rw [←lintegral_map hH entropyStereo_continuous.measurable,show H = s.indicator (fun _=>1) by rfl,
    lintegral_indicator_fun_one hs] at hL
  rw [hL]
  let I : Set ℝ := Ioo (-(Real.pi/2)) (Real.pi/2)
  let f : ℝ→ℝ := fun θ=>Real.pi-2*θ
  have hf : ∀ θ∈I, HasDerivWithinAt f (-2) I θ := by
    intro θ hθ
    convert ((hasDerivAt_const θ Real.pi).sub ((hasDerivAt_id θ).const_mul 2)).hasDerivWithinAt (s := I) using 1
    · funext z
      simp only [f,Pi.sub_apply,id] <;> ring
    · ring
  have hfi : InjOn f I := by
    intro a _ b _ he
    dsimp [f] at he
    linarith
  have him : f '' I=Ioo 0 (2*Real.pi) := by
    ext x
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      dsimp [f]
      exact ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
    · intro hx
      refine ⟨(Real.pi-x)/2,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
      dsimp [f]; ring
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul (show MeasurableSet I from measurableSet_Ioo)
    hf hfi (fun θ=>H (circleMap 0 1 θ))
  rw [him] at hJ
  norm_num at hJ
  have hMf : Measurable (fun θ : ℝ=>H (circleMap 0 1 (f θ))) := hH.comp ((continuous_circleMap 0 1).comp (continuous_const.sub (continuous_const.mul continuous_id))).measurable
  rw [lintegral_const_mul _ hMf] at hJ
  have he : (∫⁻ θ in I, (H ∘ entropyStereo) (Real.tan θ))=
      ∫⁻ θ in I,H (circleMap 0 1 (f θ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with θ hθ
    rw [Function.comp_apply,entropyStereo_tan hθ]
  rw [he,←show
    ENNReal.ofReal (1/(2*Real.pi))*2=ENNReal.ofReal (1/Real.pi) by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero],mul_assoc,←hJ]
  rw [←lintegral_indicator_fun_one hs,lintegral_map hH (continuous_circleMap 0 1).measurable,
    angleMeasure,lintegral_smul_measure,restrict_Ioo_eq_restrict_Icc]
  rfl

/-- Uniform beta-zero log chord potential is exactly zero at every boundary point. -/
theorem entropyCauchy_stereo_log_mean (x : ℝ) :
    Integrable (fun t:ℝ=>Real.log (dist (entropyStereo x) (entropyStereo t))) (entropyRealMixture 0) ∧
    (∫ t,Real.log (dist (entropyStereo x) (entropyStereo t)) ∂entropyRealMixture 0)=0 := by
  let H : ℂ→ℝ := fun z=>Real.log (dist (entropyStereo x) z)
  have hm : Measurable H := Real.measurable_log.comp (continuous_const.dist continuous_id).measurable
  have hc : CircleIntegrable H 0 1 := by
    unfold H
    simpa [dist_comm,dist_eq_norm] using (circleIntegrable_log_norm_sub_const (a:=entropyStereo x) (c:=0) 1)
  have hi : Integrable (fun θ=>H (circleMap 0 1 θ)) angleMeasure:=angle_integrable_of_circleIntegrable hc
  have hmap : Integrable H (Measure.map (circleMap 0 1) angleMeasure) :=
    (integrable_map_measure hm.aestronglyMeasurable (continuous_circleMap 0 1).measurable.aemeasurable).2
      (by simpa [Function.comp_def] using hi)
  rw [← entropyCauchy_stereo_map] at hmap
  have hreal := (integrable_map_measure hm.aestronglyMeasurable entropyStereo_continuous.measurable.aemeasurable).1 hmap
  refine ⟨hreal,?_⟩
  change (∫ t,H (entropyStereo t) ∂entropyRealMixture 0)=0
  rw [←integral_map entropyStereo_continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    entropyCauchy_stereo_map,integral_map (continuous_circleMap 0 1).measurable.aemeasurable hm.aestronglyMeasurable,
    angle_integral_circleAverage]
  have he : H=(fun z=>Real.log (dist z (entropyStereo x))) := by funext z; simp [H,dist_comm]
  rw [he,log_circleAverage_max _ _ (by norm_num),dist_zero_left,entropyStereo_norm,max_self,Real.log_one]

end GHRAOne
