module
public import TailHalfplaneCayley
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open MeasureTheory Set Filter Complex Real
open scoped ENNReal Topology

/-- Exact real boundary interval event for the totalized rational transform. -/
def cauchyIntervalSet {n:ℕ} (a w:Fin n→ℝ)(l u:ℝ) : Set ℝ :=
  {y | l≤(cauchyTransform a w (y:ℂ)).re ∧ (cauchyTransform a w (y:ℂ)).re≤u}

theorem cauchyIntervalSet_measurable {n:ℕ} (a w:Fin n→ℝ)(l u:ℝ) :
    MeasurableSet (cauchyIntervalSet a w l u) := by
  have hf : Measurable (fun y:ℝ=>(cauchyTransform a w (y:ℂ)).re) :=
    Complex.continuous_re.measurable.comp ((cauchyTransform_measurable a w).comp Complex.continuous_ofReal.measurable)
  exact (measurableSet_le measurable_const hf).inter (measurableSet_le hf measurable_const)

/-- Literal half-plane interval harmonic-measure law, proved by bounded
DCT of the interior Cayley means. Exact finite poles and both level
preimages are removed; no generic half-plane representation is assumed. -/
theorem cauchy_interval_measure {n:ℕ} (a w:Fin n→ℝ) (hw:∀i,0≤w i)(hsum:∑i,w i=1)
    (x h l u:ℝ)(hh:0<h)(hlu:l≤u) :
    (poissonMeasure h x).real (cauchyIntervalSet a w l u)=
      (∫ t in Icc l u,poissonKernel (-(cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)).im)
        (t-(cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)).re) ∂volume) := by
  classical
  let μ := GHRAOne.entropyRealMixture 0
  letI : IsProbabilityMeasure μ := ⟨by dsimp [μ]; rw [GHRAOne.entropyRealMixture_mass (by norm_num : (0:ℝ)≤1)]; norm_num⟩
  letI : NullSingletonClass μ := by
    constructor
    intro t
    dsimp [μ]
    rw [GHRAOne.entropyRealMixture_zero_density,withDensity_apply _ (measurableSet_singleton t)]
    simp
  let s : ℕ→ℝ := fun k=>1-1/((k:ℝ)+1)
  have hs0 (k:ℕ) : 0≤s k := by
    dsimp [s]
    have hk : (0:ℝ)≤(k:ℝ) := Nat.cast_nonneg k
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0<(k:ℝ)+1)).mpr (by linarith))
  have hs1 (k:ℕ) : s k<1 := by dsimp [s]; exact sub_lt_self _ (by positivity)
  have hsLim : Tendsto s atTop (𝓝 1) := by
    simpa only [s,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  let g : ℕ→ℝ→ℝ := fun k t=>hpWindow l u (cauchyTransform a w
    (hpCayley x h ((s k:ℂ)*GHRAOne.entropyStereo t)))
  let S := cauchyIntervalSet a w l u
  let B : Set ℝ := Set.range a ∪ {y:ℝ | (cauchyTransform a w (y:ℂ)).re=l} ∪
    {y:ℝ | (cauchyTransform a w (y:ℂ)).re=u}
  have hB : B.Finite := ((Set.finite_range a).union (cauchyTransform_level_finite a w hw hsum l)).union
    (cauchyTransform_level_finite a w hw hsum u)
  let aff : ℝ→ℝ := fun t=>x-h*t
  have haffm : Measurable aff := by fun_prop
  have haffinj : Function.Injective aff := by
    intro v z he
    dsimp [aff] at he
    have H : h*(v-z)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hh.ne')
  have hbad : (aff ⁻¹' B).Finite := hB.preimage haffinj.injOn
  let f : ℝ→ℝ := fun t=>if aff t∈S then 1 else 0
  have hpoint : ∀ᵐ t ∂μ,Tendsto (fun k=>g k t) atTop (𝓝 (f t)) := by
    filter_upwards [hbad.countable.ae_notMem μ] with t ht
    let y := aff t
    have hyB : y∉B := ht
    have hynode : ∀i,(y:ℂ)≠(a i:ℂ) := by
      intro i he
      exact hyB (Or.inl (Or.inl ⟨i,(Complex.ofReal_injective he).symm⟩))
    have hyl : (cauchyTransform a w (y:ℂ)).re≠l := by
      intro he; exact hyB (Or.inl (Or.inr he))
    have hyu : (cauchyTransform a w (y:ℂ)).re≠u := by intro he; exact hyB (Or.inr he)
    have hcast : Tendsto (fun k:ℕ=>(s k:ℂ)) atTop (𝓝 (1:ℂ)) := by
      simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsLim
    have hmul : Tendsto (fun k=>(s k:ℂ)*GHRAOne.entropyStereo t) atTop
        (𝓝 (GHRAOne.entropyStereo t)) := by simpa only [one_mul] using hcast.mul tendsto_const_nhds
    have hphi : Tendsto (fun k=>hpCayley x h ((s k:ℂ)*GHRAOne.entropyStereo t)) atTop (𝓝 (y:ℂ)) := by
      have H := (hpCayley_analyticAt (x:=x) (h:=h) (GHRAOne.entropyStereo_ne_one t)).continuousAt.tendsto.comp hmul
      simpa only [Function.comp_def,hpCayley_stereo,aff,y] using H
    let z := cauchyTransform a w (y:ℂ)
    have hzlim : Tendsto (fun k=>cauchyTransform a w (hpCayley x h ((s k:ℂ)*GHRAOne.entropyStereo t))) atTop
        (𝓝 z) := by
      simpa only [Function.comp_def,z] using (cauchyTransform_analyticAt a w hynode).continuousAt.tendsto.comp hphi
    have hzl : z≠(l:ℂ) := by intro he; exact hyl (by simpa [z] using congrArg Complex.re he)
    have hzu : z≠(u:ℂ) := by intro he; exact hyu (by simpa [z] using congrArg Complex.re he)
    have hlim := (hpWindow_continuousAt hzl hzu).tendsto.comp hzlim
    have hzreal : z=(z.re:ℂ) := by
      apply Complex.ext
      · simp
      · simpa [z] using cauchyTransform_im_real a w y
    have hwreal : hpWindow l u z=f t := by
      rw [show hpWindow l u z=hpWindow l u (z.re:ℂ) by rw [←hzreal],hpWindow_real hlu hyl hyu]
      by_cases hp : l≤(cauchyTransform a w (aff t:ℂ)).re ∧
          (cauchyTransform a w (aff t:ℂ)).re≤u <;>
        simp [f,S,y,cauchyIntervalSet,hp]
    rw [hwreal] at hlim
    simpa only [Function.comp_def,g] using hlim
  have hgm (k:ℕ) : Measurable (g k) := (hpWindow_measurable l u).comp
    ((cauchyTransform_measurable a w).comp ((hpCayley_measurable x h).comp
      (continuous_const.mul GHRAOne.entropyStereo_continuous).measurable))
  have hconv : Tendsto (fun k=>∫ t,g k t ∂μ) atTop (𝓝 (∫ t,f t ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
      (fun k=>(hgm k).aestronglyMeasurable) (integrable_const _)
      (fun k=>Eventually.of_forall fun t=>by simpa only [Real.norm_eq_abs,g] using hpWindow_abs_le l u _) hpoint
  have hconst : (fun k=>∫ t,g k t ∂μ)=fun _=>hpWindow l u (cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)) := by
    funext k
    exact hpWindow_cayley_mean a w hw hsum x h l u (s k) hh (hs0 k) (hs1 k)
  rw [hconst] at hconv
  have hI : hpWindow l u (cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I))=∫ t,f t ∂μ :=
    tendsto_nhds_unique tendsto_const_nhds hconv
  have hSm : MeasurableSet S := cauchyIntervalSet_measurable a w l u
  let b : ℝ→ℝ := S.indicator (fun _=>1)
  have hbm : Measurable b := measurable_const.indicator hSm
  have hfi : (∫ t,f t ∂μ)=(poissonMeasure h x).real S := by
    have he : f=(fun t=>b (aff t)) := by
      funext t
      by_cases ht:aff t∈S <;> simp [f,b,ht]
    rw [he]
    rw [←integral_map haffm.aemeasurable hbm.aestronglyMeasurable,
      show Measure.map aff μ=poissonMeasure h x from poissonMeasure_map_cauchy h x hh,
      show b=S.indicator (fun _=>1) by rfl,integral_indicator hSm,integral_const,
      measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
  rw [←hfi,←hI]
  exact hpWindow_poisson hlu (cauchyTransform_im_neg a w hw hsum
    (z:=((x:ℂ)+(h:ℂ)*Complex.I)) (by simpa [Complex.mul_im] using hh))

/-- Native Poisson law in the direct original integral form. -/
theorem cauchy_interval_law {n:ℕ} (a w:Fin n→ℝ) (hw:∀i,0≤w i)(hsum:∑i,w i=1)
    (x h l u:ℝ)(hh:0<h)(hlu:l≤u) :
    (∫ y:ℝ,if l≤(cauchyTransform a w (y:ℂ)).re ∧ (cauchyTransform a w (y:ℂ)).re≤u then
      poissonKernel h (x-y) else 0)=
      (∫ t in Icc l u,poissonKernel (-(cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)).im)
        (t-(cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)).re) ∂volume) := by
  rw [←cauchy_interval_measure a w hw hsum x h l u hh hlu,
    poissonMeasure_real_apply h x hh (cauchyIntervalSet_measurable a w l u),
    ←integral_indicator (cauchyIntervalSet_measurable a w l u)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    by_cases hy : y∈cauchyIntervalSet a w l u
    · simp only [cauchyIntervalSet,mem_setOf_eq] at hy
      simp [cauchyIntervalSet,hy]
    · simp only [cauchyIntervalSet,mem_setOf_eq] at hy
      simp [cauchyIntervalSet,hy]

#print axioms cauchy_interval_measure
#print axioms cauchy_interval_law
end Erdos1968Tail
