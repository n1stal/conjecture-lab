module
public import TailScaleCutoffArithmetic
public import TailScaleCutoffLower
public import TailHalfplaneMarginal
public import TailWeight

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory
open scoped Classical ENNReal Topology

private def cutoffU {n:ℕ} (R:Row n) (h x y:ℝ) : ℝ :=
  ((rowM R (y:ℂ)+rowG R (y:ℂ)).re-
    (rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x

private def cutoffV {n:ℕ} (R:Row n) (h x y:ℝ) : ℝ :=
  ((rowM R (y:ℂ)-rowG R (y:ℂ)).re-
    (rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).re)/rowGamma R h x

private theorem cutoffU_measurable {n:ℕ} (R:Row n) (h x:ℝ) :
    Measurable (cutoffU R h x) := by
  have hM := (cauchyTransform_measurable (node R) (rowWeight R)).comp
    Complex.continuous_ofReal.measurable
  have hG := (cauchyTransform_measurable (node R) (rowSignedWeight R)).comp
    Complex.continuous_ofReal.measurable
  unfold cutoffU
  exact ((Complex.continuous_re.measurable.comp (hM.add hG)).sub measurable_const).div measurable_const

private theorem cutoffV_measurable {n:ℕ} (R:Row n) (h x:ℝ) :
    Measurable (cutoffV R h x) := by
  have hM := (cauchyTransform_measurable (node R) (rowWeight R)).comp
    Complex.continuous_ofReal.measurable
  have hG := (cauchyTransform_measurable (node R) (rowSignedWeight R)).comp
    Complex.continuous_ofReal.measurable
  unfold cutoffV
  exact ((Complex.continuous_re.measurable.comp (hM.sub hG)).sub measurable_const).div measurable_const

private theorem cutoffUV_eq {n:ℕ} (R:Row n) (hn:0<n)
    {h:ℝ} (hh:0<h) (x y:ℝ) :
    |cutoffU R h x y-cutoffV R h x y|/2=scaleZ R h x y := by
  have hγ := rowGamma_pos R hn hh x
  have he : cutoffU R h x y-cutoffV R h x y =
      2*rowGReal R y/rowGamma R h x := by
    unfold cutoffU cutoffV
    rw [Complex.add_re,Complex.sub_re,rowG_real_eq,Complex.ofReal_re]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_pos hγ,scaleZ,rowG_real_eq,Complex.norm_real,Real.norm_eq_abs]
  ring

/-- Exact all-row lower slack at the last geometric scale. The cutoff
height is chosen BEFORE the row length. Only the proved finite-row Cauchy
marginal convergence enters the final eventual quantifier. -/
theorem scaleSlack_eventual_lower :
    ∃ D c t₀ : ℝ, 0<D ∧ 0<c ∧ 0<t₀ ∧ ∀ t≥t₀,
      let Δ:ℝ:=(t^2)⁻¹
      let j:=Nat.ceil ((t+D)/Δ)
      ∀ h:ℝ, 0<h → h<scaleEta Δ j/2 →
        ∃ N:ℕ, ∀ n≥N, ∀ R:Row n,
          c/(t*Real.sqrt t)≤scaleSlack R t (1+Δ) h Δ j := by
  let C₀:ℝ:=16
  let D:ℝ:=16*C₀+8
  let c:ℝ:=1/(16*Real.pi)
  let t₀:ℝ:=max 4 (16*C₀+9)
  have hC₀ : 0<C₀ := by norm_num [C₀]
  have hD : 0<D := by dsimp [D]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have ht₀ : 0<t₀ := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
  refine ⟨D,c,t₀,hD,hc,ht₀,?_⟩
  intro t ht
  dsimp only
  let Δ:ℝ:=(t^2)⁻¹
  let j:=Nat.ceil ((t+D)/Δ)
  let L:=scaleL Δ j
  let a:=L/(scaleR Δ*t*(1+Δ))
  have hpar := scaleCutoff_parameters hC₀ ht
  change 0<Δ ∧ Δ≤1 ∧ 0<j ∧ t+D≤L ∧ L<t+D+Δ ∧
    1≤a ∧ a≤2 ∧ 1+4*C₀/L+2/t≤a at hpar
  obtain ⟨hΔ,hΔ1,hj,hLlo,hLhi,ha,ha2,hmargin⟩ := hpar
  have htpos : 0<t := ht₀.trans_le ht
  let ξ:ℝ:=1/(16*Real.pi*(t*Real.sqrt t))
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  intro h hh hhη
  change h<scaleEta Δ j/2 at hhη
  have hmarg := row_marginal_eventual h hh ξ hξ
  rw [Filter.eventually_atTop] at hmarg
  obtain ⟨N,hN⟩:=hmarg
  refine ⟨max N 1,?_⟩
  intro n hn R
  have hnpos : 0<n := (by decide : 0<1).trans_le ((le_max_right N 1).trans hn)
  have hNn : N≤n := (le_max_left _ _).trans hn
  let μ:Measure ℝ:=volume.restrict centralInterval
  let W:ℝ→ℝ:=scaleW R t (1+Δ) h Δ j
  let r:ℝ→ℝ:=fun x=>conv (scaleKernel Δ j h) (rowGamma R h) x/rowGamma R h x
  have hL : 0<L := scaleL_pos hΔ hj
  have hJ (x:ℝ) : 0<scaleJ R Δ j x := scaleJ_pos R hnpos hΔ hj x
  have hγ (x:ℝ) : 0<rowGamma R h x := rowGamma_pos R hnpos hh x
  have hR : 0<scaleR Δ := Real.exp_pos _
  have hrEq (x:ℝ) : r x=(scaleR Δ/L*scaleJ R Δ j x)/rowGamma R h x := by
    unfold r
    rw [scaleK_gamma_eq R hnpos hΔ hj hh hhη x]
  have hr (x:ℝ) : 0<r x := by
    rw [hrEq]
    exact div_pos (mul_pos (div_pos hR hL) (hJ x)) (hγ x)
  have hrm : Measurable r := by
    have he : r=fun x=>(scaleR Δ/L*scaleJ R Δ j x)/rowGamma R h x := funext hrEq
    rw [he]
    exact (measurable_const.mul (continuous_scaleJ R hΔ j).measurable).div
      ((continuous_rowGamma R hh).measurable)
  have hWm : Measurable W := by
    unfold W scaleW
    exact (continuous_scaleJ R hΔ j).measurable.div
      (measurable_const.mul (continuous_rowGamma R hh).measurable)
  have hEq (x:ℝ) : W x=a*r x := by
    rw [hrEq]
    unfold W a scaleW
    field_simp [hR.ne',hL.ne',htpos.ne',show 1+Δ≠0 by positivity,(hγ x).ne']
    <;> ring
  have hm : (∫ x in centralInterval,min 2 (1/r x))≤1+4*C₀/L := by
    have hm' := scaleK_reciprocal_bound R hnpos hΔ hΔ1 hj hh hhη
    simpa [r,L,C₀] using hm'
  have hmean := reciprocal_window_mean hr hrm hWm ha ha2 htpos hEq hm hmargin
  let H:ℝ→ℝ:=fun x=>∫ y,poissonKernel h (x-y)*max 0 (min 2 (W x)-scaleZ R h x y)
  have hrow (x:ℝ) : H x = ∫ y,max 0 (min 2 (W x)-scaleZ R h x y) ∂poissonMeasure h x :=
    (poissonMeasure_integral h x hh _).symm
  have hHn (x:ℝ) : 0≤H x := by
    rw [hrow]
    exact integral_nonneg fun y=>le_max_left _ _
  have hHb (x:ℝ) : H x≤2 := by
    rw [hrow]
    letI : IsProbabilityMeasure (poissonMeasure h x) := poissonMeasure_probability h x hh
    have hbound (y:ℝ) : max 0 (min 2 (W x)-scaleZ R h x y)≤2 := by
      have hz : 0≤scaleZ R h x y := div_nonneg (norm_nonneg _) (hγ x).le
      apply max_le (by norm_num)
      exact (sub_le_self _ hz).trans (min_le_left _ _)
    have h := integral_mono_of_nonneg (μ:=poissonMeasure h x)
      (Eventually.of_forall fun y=>le_max_left (0:ℝ) (min 2 (W x)-scaleZ R h x y))
      (integrable_const (2:ℝ)) (Eventually.of_forall hbound)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hHm : AEStronglyMeasurable H μ := by
    have hGm : Measurable (fun y:ℝ=>rowG R (y:ℂ)) :=
      (cauchyTransform_measurable _ _).comp Complex.continuous_ofReal.measurable
    have hz : Measurable (fun xy:ℝ×ℝ=>scaleZ R h xy.1 xy.2) := by
      unfold scaleZ
      exact (hGm.norm.comp measurable_snd).div
        ((continuous_rowGamma R hh).measurable.comp measurable_fst)
    have hk : Measurable (fun xy:ℝ×ℝ=>poissonKernel h (xy.1-xy.2)) :=
      (poissonKernel_continuous hh).measurable.comp (measurable_fst.sub measurable_snd)
    have hfm : Measurable (fun xy:ℝ×ℝ=>poissonKernel h (xy.1-xy.2)*
      max 0 (min 2 (W xy.1)-scaleZ R h xy.1 xy.2)) :=
      hk.mul (measurable_const.max ((measurable_const.min (hWm.comp measurable_fst)).sub hz))
    exact (hfm.aestronglyMeasurable (μ:=μ.prod volume)).integral_prod_right'
  have hHi : IntegrableOn H centralInterval := by
    change Integrable H μ
    letI : IsProbabilityMeasure μ := cutoff_central_prob
    exact (integrable_const (2:ℝ)).mono_nonneg hHm
      (Eventually.of_forall hHn) (Eventually.of_forall hHb)
  have hpoint (x:ℝ) (hx:x∈centralInterval) :
      max 0 (min 2 (W x)-1)*Real.sqrt (max 0 (min 2 (W x)-1))/(8*Real.pi)-ξ≤H x := by
    have hx1 : x∈Icc (-1:ℝ) 1 := by
      change -(1/2:ℝ)≤x ∧ x≤1/2 at hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hwpos : 0<W x := by
      rw [hEq]
      exact mul_pos (zero_lt_one.trans_le ha) (hr x)
    have hwlo : 0≤min 2 (W x) := le_min (by norm_num) hwpos.le
    have hw2 : min 2 (W x)≤2 := min_le_left _ _
    letI : IsProbabilityMeasure (poissonMeasure h x) := poissonMeasure_probability h x hh
    have hmarg' (b:ℝ) (hb:|b|≤1) (_:1≤min 2 (W x)) :
        standardWindowMass b (min 2 (W x))-ξ≤
          (poissonMeasure h x).real {y|b-min 2 (W x)≤cutoffU R h x y ∧ cutoffU R h x y≤b+min 2 (W x)} ∧
        standardWindowMass b (min 2 (W x))-ξ≤
          (poissonMeasure h x).real {y|b-min 2 (W x)≤cutoffV R h x y ∧ cutoffV R h x y≤b+min 2 (W x)} := by
      exact hN n hNn R x b (min 2 (W x)) hx1 hb hwlo hw2
    have hlo := coupling_slack (poissonMeasure h x)
      (cutoffU_measurable R h x) (cutoffV_measurable R h x) hwlo hw2 hξ.le hmarg'
    simp_rw [cutoffUV_eq R hnpos hh x] at hlo
    rw [hrow]
    exact hlo
  have hlow := integrate_window_transport htpos hWm hHi hmean hpoint
  change 1/(8*Real.pi*(t*Real.sqrt t))-ξ≤scaleSlack R t (1+Δ) h Δ j at hlow
  have he : c/(t*Real.sqrt t)=1/(8*Real.pi*(t*Real.sqrt t))-ξ := by
    dsimp [c,ξ]
    field_simp [Real.pi_ne_zero,htpos.ne',(Real.sqrt_pos.mpr htpos).ne'] <;> ring
  rw [he]
  exact hlow

#print axioms scaleSlack_eventual_lower
end Erdos1968Tail
