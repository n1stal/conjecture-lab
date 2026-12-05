module
public import TailPoissonKernel
public import TailHalfplaneKernel
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Complex Metric
open scoped Classical ENNReal Topology

/-- The actual semigroup law follows from the proved stereographic Cauchy
law and mean value for a rational function without a pole on the closed disk. -/
theorem poisson_semigroup (a b x:ℝ)(ha:0<a)(hb:0<b) :
    conv (poissonKernel a) (poissonKernel b) x=poissonKernel (a+b) x := by
  let A : ℂ := (x:ℂ)-((a+b:ℝ):ℂ)*Complex.I
  let B : ℂ := -(x:ℂ)+((a-b:ℝ):ℂ)*Complex.I
  let F : ℂ→ℂ := fun z=>(1-z)/(A+B*z)
  let L : ℂ→L[ℝ] ℝ := Real.pi⁻¹ • Complex.imCLM
  let Q : ℂ→ℝ := L ∘ F
  have hAB : ‖B‖<‖A‖ := by
    have h : ‖A‖ ^ 2-‖B‖ ^ 2=4*a*b := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp [A,B,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    by_contra! hle
    have hm:=mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (norm_nonneg B) (norm_nonneg A))
    nlinarith [mul_pos ha hb]
  have hden (z:ℂ) (hz:‖z‖≤1):A+B*z≠0 := by
    intro he
    have hh : A= -(B*z):=eq_neg_of_add_eq_zero_left he
    have hn:=congrArg norm hh
    rw [norm_neg,norm_mul] at hn
    have hle:=mul_le_mul_of_nonneg_left hz (norm_nonneg B)
    linarith
  have hD : DifferentiableOn ℂ F (closedBall (0:ℂ) 1) := by
    intro z hz
    have hn : ‖z‖≤1 := by simpa [mem_closedBall,dist_eq_norm] using hz
    apply DifferentiableAt.differentiableWithinAt
    exact ((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div
      ((differentiableAt_const A).add ((differentiableAt_const B).mul differentiableAt_id)) (hden z hn)
  have hDC : DiffContOnCl ℂ F (ball (0:ℂ) |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    simpa [abs_one,closure_ball _ (by norm_num : (1:ℝ)≠0)] using hD
  have hCI : CircleIntegrable F 0 1 := by
    apply ContinuousOn.circleIntegrable'
    exact hD.continuousOn.mono (by simpa only [abs_one] using
      (sphere_subset_closedBall : sphere (0:ℂ) 1 ⊆ closedBall 0 1))
  have hQmean : Real.circleAverage Q 0 1=Q 0 := by
    change Real.circleAverage (L ∘ F) 0 1=L (F 0)
    rw [L.circleAverage_comp_comm hCI,hDC.circleAverage]
  have hQm : Measurable Q := by
    apply L.continuous.measurable.comp
    unfold F
    fun_prop
  have hQboundary (t:ℝ) : Q (GHRAOne.entropyStereo t)=poissonKernel a (x+b*t) := by
    let z:=GHRAOne.entropyStereo t
    have hz : ‖z‖≤1:= (GHRAOne.entropyStereo_norm t).le
    have hY : (x:ℂ)+(b:ℂ)*(t:ℂ)-(a:ℂ)*Complex.I≠0 := by
      intro he
      have hi:=congrArg Complex.im he
      simp [Complex.mul_im] at hi
      linarith
    have he : F z=1/((x:ℂ)+(b:ℂ)*(t:ℂ)-(a:ℂ)*Complex.I) := by
      dsimp [F]
      apply (div_eq_div_iff (hden z hz) hY).2
      dsimp [z,GHRAOne.entropyStereo,A,B]
      simp only [Complex.ofReal_add,Complex.ofReal_sub]
      field_simp [GHRAOne.entropyStereo_denom_ne t] <;> ring
    change L (F z)=_
    rw [he]
    change Real.pi⁻¹ * ((1:ℂ)/((x:ℂ)+(b:ℂ)*(t:ℂ)-(a:ℂ)*Complex.I)).im = _
    rw [Complex.div_im]
    simp [Complex.normSq_apply,Complex.mul_im,Complex.mul_re,poissonKernel,div_eq_mul_inv,mul_inv_rev] <;> ring
  have hQzero : Q 0=poissonKernel (a+b) x := by
    have hA : A≠0 := by simpa [zero_mul,add_zero] using hden 0 (by norm_num)
    have hF0 : F 0=(1:ℂ)/A := by simp [F]
    change L (F 0)=_
    rw [hF0]
    change Real.pi⁻¹*((1:ℂ)/A).im=_
    rw [Complex.div_im]
    simp [A,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,poissonKernel,div_eq_mul_inv,mul_inv_rev] <;> ring
  calc
    conv (poissonKernel a) (poissonKernel b) x =
      ∫ y, poissonKernel a (x-y)*poissonKernel b y := rfl
    _ = ∫ y,poissonKernel b (0-y)*poissonKernel a (x-y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        change poissonKernel a (x-y)*poissonKernel b y=poissonKernel b (0-y)*poissonKernel a (x-y)
        rw [zero_sub,pk_even,mul_comm]
    _ = ∫ y,poissonKernel a (x-y) ∂poissonMeasure b 0 :=
      (poissonMeasure_integral b 0 hb _).symm
    _ = ∫ t,poissonKernel a (x+b*t) ∂GHRAOne.entropyRealMixture 0 := by
      rw [←poissonMeasure_map_cauchy b 0 hb]
      have hm : Measurable (fun y:ℝ=>poissonKernel a (x-y)) :=
        ((pk_continuous ha).comp (continuous_const.sub continuous_id)).measurable
      rw [integral_map (by fun_prop : Measurable (fun t:ℝ=>0-b*t)).aemeasurable hm.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun t=>by
        change poissonKernel a (x-(0-b*t))=poissonKernel a (x+b*t)
        rw [show x-(0-b*t)=x+b*t by ring]
    _ = ∫ t,Q (GHRAOne.entropyStereo t) ∂GHRAOne.entropyRealMixture 0 := by simp_rw [hQboundary]
    _ = ∫ θ,Q (circleMap 0 1 θ) ∂GHRAOne.angleMeasure := by
      rw [←integral_map GHRAOne.entropyStereo_continuous.measurable.aemeasurable hQm.aestronglyMeasurable,
        GHRAOne.entropyCauchy_stereo_map,integral_map (continuous_circleMap 0 1).measurable.aemeasurable hQm.aestronglyMeasurable]
    _ = Q 0 := by rw [GHRAOne.angle_integral_circleAverage,hQmean]
    _ = _ := hQzero

theorem poisson_semigroup_translate (a b x c:ℝ)(ha:0<a)(hb:0<b) :
    conv (poissonKernel a) (fun y=>poissonKernel b (y-c)) x=poissonKernel (a+b) (x-c) := by
  rw [←poisson_semigroup a b (x-c) ha hb]
  unfold conv
  calc
    _ = ∫ y:ℝ,poissonKernel a (x-c-(y-c))*poissonKernel b (y-c) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by
        change poissonKernel a (x-y)*poissonKernel b (y-c)=
          poissonKernel a (x-c-(y-c))*poissonKernel b (y-c)
        rw [show x-c-(y-c)=x-y by ring]
    _ = _ := integral_sub_right_eq_self
      (fun y:ℝ=>poissonKernel a (x-c-y)*poissonKernel b y) c


end Erdos1968Tail
