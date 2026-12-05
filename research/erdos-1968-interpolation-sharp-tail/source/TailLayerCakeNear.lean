module
public import TailLayerCakeScale
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical ENNReal Topology BigOperators

/-- A near pair below the normalized cumulative window really is in the
strict polynomial ramp-bad region.  The comparison is done at the finest
mesh size and is therefore uniform over all earlier mesh points. -/
theorem scalePairEvent_mem_bad {n:ℕ}(R:Row n)(hn:0<n){t β h Δ Q:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(hQ:0≤Q)
    {j J:ℕ}(hj0:0<j)(hj:j≤J)
    (hsmall:Q*h≤1/2)(hβnear:(1+Q*h/scaleEta Δ J)^2≤β)
    {x y:ℝ}(hx:x∈centralInterval)(hy:∀i:Fin n,y≠node R i)
    (hd:|x-y|≤Q*h)(he:(x,y)∈scalePairEvent R t β h Δ j) :
    y∈scaleBad R t Δ j := by
  have hη0:=scaleEta_pos Δ J
  have hη:=scaleEta_pos Δ j
  have hηle:=scaleEta_antitone hΔ.le hj
  have hQh:=mul_nonneg hQ hh.le
  have hdiv : |x-y|/scaleEta Δ j ≤ Q*h/scaleEta Δ J := by
    apply (div_le_div_iff₀ hη hη0).2
    calc
      |x-y| *scaleEta Δ J ≤ Q*h*scaleEta Δ J := mul_le_mul_of_nonneg_right hd hη0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hηle hQh
  have hadd : 1+|x-y|/scaleEta Δ j ≤ 1+Q*h/scaleEta Δ J := by linarith only [hdiv]
  have hcoef : (1+|x-y|/scaleEta Δ j)^2≤β :=
    (pow_le_pow_left₀ (by positivity : 0≤1+|x-y|/scaleEta Δ j) hadd 2).trans hβnear
  have hJ : scaleJ R Δ j x≤β*scaleJ R Δ j y :=
    (scaleJ_near_le R hn hΔ hj0 x y).trans
      (mul_le_mul_of_nonneg_right hcoef (scaleJ_nonneg R hn hΔ j y))
  have hγ:=rowGamma_pos R hn hh x
  have hg : t*β*‖rowG R (y:ℂ)‖<scaleJ R Δ j x := by
    change scaleZ R h x y < scaleW R t β h Δ j x at he
    unfold scaleZ scaleW at he
    have h := (div_lt_div_iff₀ hγ (mul_pos (mul_pos ht hβ) hγ)).mp he
    apply (mul_lt_mul_iff_of_pos_right hγ).mp
    nlinarith only [h]
  have hb : t*‖rowG R (y:ℂ)‖<scaleJ R Δ j y := by
    have h := hg.trans_le hJ
    apply (mul_lt_mul_iff_of_pos_right hβ).mp
    nlinarith only [h]
  change -(1/2:ℝ)≤x ∧ x≤1/2 at hx
  have hd' := abs_le.mp (hd.trans hsmall)
  refine ⟨⟨by linarith [hx.1,hd'.2],by linarith [hx.2,hd'.1]⟩,hy,hb⟩

/-- The Poisson near/far comparison in its general weighted form.
The y-weight need be integrable only on the actual ramp-bad subset. -/
theorem scaleEvent_integral_localized {n:ℕ}(R:Row n)(hn:0<n){t β h Δ Q τ C:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(hQ:0≤Q)(hτ:0≤τ)(hC:0≤C)
    {j J:ℕ}(hj0:0<j)(hj:j≤J)
    (hsmall:Q*h≤1/2)(hβnear:(1+Q*h/scaleEta Δ J)^2≤β)
    (htail:∀x:ℝ,(∫ y in {y:ℝ|Q*h< |x-y|},poissonKernel h (x-y))≤τ)
    (w:ℝ→ℝ)(hwc:Continuous w)(hwn:∀x,0≤w x)
    (hwnear:∀x y:ℝ,|x-y|≤Q*h→w x≤C*w y) :
    scaleEventIntegral R t β h Δ j w ≤
      C*(∫ y in scaleBad R t Δ j,w y)+τ*(∫ x in centralInterval,w x) := by
  let E:=scalePairEvent R t β h Δ j
  let B:=scaleBad R t Δ j
  let T:Set (ℝ×ℝ):={p|Q*h< |p.1-p.2|}
  have hE:=scalePairEvent_measurable R hn ht hβ hh hΔ j
  have hB:=layer_measurable_scaleBad R (t:=t) hΔ j
  have hT:MeasurableSet T:=measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hwi : IntegrableOn w centralInterval :=
    hwc.continuousOn.integrableOn_compact (show IsCompact centralInterval from isCompact_Icc)
  have hBw : IntegrableOn w B :=
    IntegrableOn.mono_set (hwc.continuousOn.integrableOn_compact (isCompact_Icc (a:=(-1:ℝ)) (b:=1)))
      (scaleBad_subset_unit R t Δ j)
  have hmw:Measurable (B.indicator w):=hwc.measurable.indicator hB
  have hIw:=hBw.integrable_indicator hB
  have hnBw (y:ℝ):0≤B.indicator w y:=by
    by_cases hy:y∈B <;> simp [hy,hwn]
  let f : ℝ×ℝ→ℝ := fun p=>pairPoisson h p*w p.1*E.indicator (fun _=>1) p
  let g : ℝ×ℝ→ℝ := fun p=>pairPoisson h p*(B.indicator w p.2)
  let q : ℝ×ℝ→ℝ := fun p=>pairPoisson h p*w p.1*T.indicator (fun _=>1) p
  have hf:Integrable f centralPairMeasure:=
    pairPoisson_mul_fst_event_integrable hh w hwc.measurable hwi hwn hE
  have hg:Integrable g centralPairMeasure:=pairPoisson_mul_snd_integrable hh _ hmw hIw hnBw
  have hq:Integrable q centralPairMeasure:=pairPoisson_mul_fst_event_integrable hh w hwc.measurable hwi hwn hT
  have hmajor : ∀ᵐ p ∂centralPairMeasure,f p≤C*g p+q p := by
    have hpair_x : ∀ᵐ p:ℝ×ℝ ∂centralPairMeasure,p.1∈centralInterval := by
      unfold centralPairMeasure
      apply (Measure.ae_prod_iff_ae_ae (p:=fun p:ℝ×ℝ=>p.1∈centralInterval)
        (centralInterval_measurable.preimage measurable_fst)).2
      filter_upwards [ae_restrict_mem centralInterval_measurable] with x hx
      exact Eventually.of_forall fun _=>hx
    have hnodem : MeasurableSet {y:ℝ|∀i:Fin n,y≠node R i} := by
      have he:{y:ℝ|∀i:Fin n,y≠node R i}=⋂ i:Fin n, ({node R i}:Set ℝ)ᶜ := by ext y;simp
      rw [he]
      exact MeasurableSet.iInter fun i=>(measurableSet_singleton (node R i)).compl
    have hnonpole : ∀ᵐ y:ℝ ∂volume,∀i:Fin n,y≠node R i :=
      ae_all_iff.mpr fun i=>(volume:Measure ℝ).ae_ne (node R i)
    have hpair_y : ∀ᵐ p:ℝ×ℝ ∂centralPairMeasure,∀i:Fin n,p.2≠node R i := by
      unfold centralPairMeasure
      apply (Measure.ae_prod_iff_ae_ae (p:=fun p:ℝ×ℝ=>∀i:Fin n,p.2≠node R i)
        (hnodem.preimage measurable_snd)).2
      exact Eventually.of_forall fun _=>hnonpole
    filter_upwards [hpair_x,hpair_y] with p hx hy
    have hp:0≤pairPoisson h p:=poissonKernel_nonneg hh.le _
    have hg0 : 0≤g p:=mul_nonneg hp (hnBw p.2)
    have hq0 : 0≤q p:=by
      dsimp only [q]
      by_cases hz:p∈T <;> simp [hz,mul_nonneg hp (hwn p.1)]
    by_cases he:p∈E
    · by_cases hclose:|p.1-p.2|≤Q*h
      · have hmem : p.2∈B := scalePairEvent_mem_bad R hn ht hβ hh hΔ hQ hj0 hj hsmall hβnear hx hy hclose he
        have hnotT:p∉T := not_lt_of_ge hclose
        dsimp only [f,g,q]
        rw [Set.indicator_of_mem he,Set.indicator_of_mem hmem,Set.indicator_of_notMem hnotT,mul_one,mul_zero,add_zero]
        have h := mul_le_mul_of_nonneg_left (hwnear p.1 p.2 hclose) hp
        nlinarith only [h]
      · have htT:p∈T := lt_of_not_ge hclose
        have H : f p=q p := by simp [f,q,he,htT]
        rw [H]
        linarith only [mul_nonneg hC hg0]
    · have H:f p=0:=by simp [f,he]
      rw [H]
      exact add_nonneg (mul_nonneg hC hg0) hq0
  have hnear: (∫ p,g p ∂centralPairMeasure)≤∫ y in B,w y := by
    have h:=pairPoisson_mul_snd_integral_le hh _ hmw hIw hnBw
    rw [integral_indicator hB] at h
    exact h
  have hfar : (∫ p,q p ∂centralPairMeasure)≤τ*(∫ x in centralInterval,w x) :=
    pairPoisson_far_le hh hτ htail w hwc.measurable hwi hwn
  change (∫ p,f p ∂centralPairMeasure)≤C*(∫ y in B,w y)+τ*(∫ x in centralInterval,w x)
  calc
    _ ≤ ∫ p,C*g p+q p ∂centralPairMeasure := integral_mono_ae hf ((hg.const_mul C).add hq) hmajor
    _ = C*(∫ p,g p ∂centralPairMeasure)+∫ p,q p ∂centralPairMeasure := by
      rw [integral_add (hg.const_mul C) hq,integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hnear hC) hfar

end Erdos1968Tail
