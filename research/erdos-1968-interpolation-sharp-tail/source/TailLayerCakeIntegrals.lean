module
public import TailLayerCakeDiscrete
public import TailHalfplaneKernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical ENNReal Topology BigOperators

/-- The full, untruncated Poisson joint integration law; x is restricted
only to the unit-length central interval and y ranges over all ℝ. -/
def centralPairMeasure : Measure (ℝ×ℝ) :=
  (volume.restrict centralInterval).prod volume

def pairPoisson (h:ℝ) (p:ℝ×ℝ) : ℝ := poissonKernel h (p.1-p.2)

theorem centralInterval_measurable : MeasurableSet centralInterval := measurableSet_Icc

theorem centralInterval_real_volume : volume.real centralInterval=1 := by
  unfold centralInterval
  rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem centralInterval_subset_unit : centralInterval ⊆ Set.Icc (-1:ℝ) 1 := by
  intro x hx
  change -(1/2:ℝ)≤x ∧ x≤1/2 at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem pairPoisson_measurable {h:ℝ} (hh:0<h) : Measurable (pairPoisson h) :=
  (poissonKernel_continuous hh).measurable.comp (measurable_fst.sub measurable_snd)

private theorem poisson_translate_other_integrable {h:ℝ}(hh:0<h)(y:ℝ) :
    Integrable (fun x:ℝ=>poissonKernel h (x-y)) := by
  convert poissonKernel_translate_integrable hh y using 1
  funext x
  rw [← neg_sub,poissonKernel_even]

private theorem poisson_translate_other_integral' {h:ℝ}(hh:0<h)(y:ℝ) :
    (∫ x:ℝ,poissonKernel h (x-y))=1 := by
  have he : (fun x:ℝ=>poissonKernel h (x-y)) = fun x=>poissonKernel h (y-x) := by
    funext x
    rw [←neg_sub,poissonKernel_even]
  rw [he,poissonKernel_translate_integral hh]

/-- Positive integrable row weights, no uniform-in-row bound required. -/
theorem pairPoisson_mul_fst_integrable {h:ℝ}(hh:0<h)(w:ℝ→ℝ)
    (hwm:Measurable w)(hwi:IntegrableOn w centralInterval)(hwn:∀ x,0≤w x) :
    Integrable (fun p:ℝ×ℝ=>pairPoisson h p*w p.1) centralPairMeasure := by
  have hm : Measurable (fun p:ℝ×ℝ=>pairPoisson h p*w p.1) :=
    (pairPoisson_measurable hh).mul (hwm.comp measurable_fst)
  change Integrable _ ((volume.restrict centralInterval).prod volume)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_,?_⟩
  · exact Eventually.of_forall fun x=>(poissonKernel_translate_integrable hh x).mul_const (w x)
  · have he (x:ℝ) : (∫ y:ℝ,‖pairPoisson h (x,y)*w x‖)=w x := by
      simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poissonKernel_nonneg hh.le _) (hwn _)),pairPoisson]
      rw [integral_mul_const,poissonKernel_translate_integral hh,one_mul]
    have heq : (fun x:ℝ=>∫ y:ℝ,‖pairPoisson h (x,y)*w x‖)=w := funext he
    rw [heq]
    exact hwi

theorem pairPoisson_mul_fst_integral {h:ℝ}(hh:0<h)(w:ℝ→ℝ)
    (hwm:Measurable w)(hwi:IntegrableOn w centralInterval)(hwn:∀ x,0≤w x) :
    (∫ p:ℝ×ℝ,pairPoisson h p*w p.1 ∂centralPairMeasure)=∫ x in centralInterval,w x := by
  have hi:=pairPoisson_mul_fst_integrable hh w hwm hwi hwn
  unfold centralPairMeasure at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    simp only [pairPoisson]
    rw [integral_mul_const,poissonKernel_translate_integral hh,one_mul]

/-- Fubini with a weight in the y-variable. Integrating the x Poisson
kernel over the central interval has mass at most one. -/
theorem pairPoisson_mul_snd_integrable {h:ℝ}(hh:0<h)(w:ℝ→ℝ)
    (hwm:Measurable w)(hwi:Integrable w)(hwn:∀ y,0≤w y) :
    Integrable (fun p:ℝ×ℝ=>pairPoisson h p*w p.2) centralPairMeasure := by
  have hm : Measurable (fun p:ℝ×ℝ=>pairPoisson h p*w p.2) :=
    (pairPoisson_measurable hh).mul (hwm.comp measurable_snd)
  change Integrable _ ((volume.restrict centralInterval).prod volume)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_,?_⟩
  · exact Eventually.of_forall fun y=>((poisson_translate_other_integrable hh y).integrableOn).mul_const (w y)
  · apply hwi.mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards with y
    have hb : (∫ x in centralInterval,poissonKernel h (x-y))≤1 := by
      rw [← poisson_translate_other_integral' hh y]
      exact setIntegral_le_integral (poisson_translate_other_integrable hh y)
        (Eventually.of_forall fun _=>poissonKernel_nonneg hh.le _)
    have hn : 0≤∫ x in centralInterval,poissonKernel h (x-y) :=
      integral_nonneg (fun _=>poissonKernel_nonneg hh.le _)
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poissonKernel_nonneg hh.le _) (hwn _)),pairPoisson]
    rw [integral_mul_const,abs_of_nonneg (mul_nonneg hn (hwn y))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (hwn y)

theorem pairPoisson_mul_snd_integral_le {h:ℝ}(hh:0<h)(w:ℝ→ℝ)
    (hwm:Measurable w)(hwi:Integrable w)(hwn:∀ y,0≤w y) :
    (∫ p:ℝ×ℝ,pairPoisson h p*w p.2 ∂centralPairMeasure)≤∫ y,w y := by
  have hi:=pairPoisson_mul_snd_integrable hh w hwm hwi hwn
  unfold centralPairMeasure at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_mono hi.integral_prod_right hwi
  intro y
  have hb : (∫ x in centralInterval,poissonKernel h (x-y))≤1 := by
    rw [← poisson_translate_other_integral' hh y]
    exact setIntegral_le_integral (poisson_translate_other_integrable hh y)
      (Eventually.of_forall fun _=>poissonKernel_nonneg hh.le _)
  simp only [pairPoisson]
  rw [integral_mul_const]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (hwn y)

/-- A bounded measurable multiplier between zero and one preserves the
joint Poisson integrability of any nonnegative x-weight. -/
theorem pairPoisson_mul_fst_event_integrable {h:ℝ}(hh:0<h)(w:ℝ→ℝ)
    (hwm:Measurable w)(hwi:IntegrableOn w centralInterval)(hwn:∀ x,0≤w x)
    {B:Set (ℝ×ℝ)}(hB:MeasurableSet B) :
    Integrable (fun p:ℝ×ℝ=>pairPoisson h p*w p.1*B.indicator (fun _=>1) p) centralPairMeasure := by
  have hi:=pairPoisson_mul_fst_integrable hh w hwm hwi hwn
  have hm : Measurable (fun p:ℝ×ℝ=>pairPoisson h p*w p.1*B.indicator (fun _=>1) p) :=
    ((pairPoisson_measurable hh).mul (hwm.comp measurable_fst)).mul (measurable_const.indicator hB)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with p
  have hp0 : 0≤pairPoisson h p*w p.1 := mul_nonneg (poissonKernel_nonneg hh.le _) (hwn _)
  by_cases hp:p∈B
  · rw [Set.indicator_of_mem hp,mul_one,Real.norm_eq_abs,abs_of_nonneg hp0]
  · rw [Set.indicator_of_notMem hp,mul_zero,norm_zero]
    exact hp0

/-- The far-pair term is bounded by τ times the x-weight integral for
any row, using uniform kernel mass, not any probabilistic independence. -/
theorem pairPoisson_far_le {h Q τ:ℝ}(hh:0<h)(hτ:0≤τ)
    (htail:∀ x:ℝ,(∫ y in {y:ℝ|Q*h< |x-y|},poissonKernel h (x-y))≤τ)
    (w:ℝ→ℝ)(hwm:Measurable w)(hwi:IntegrableOn w centralInterval)(hwn:∀ x,0≤w x) :
    (∫ p:ℝ×ℝ,pairPoisson h p*w p.1*({p:ℝ×ℝ|Q*h< |p.1-p.2|}:Set (ℝ×ℝ)).indicator (fun _=>1) p ∂centralPairMeasure)
      ≤τ*(∫ x in centralInterval,w x) := by
  let B : Set (ℝ×ℝ) := {p|Q*h< |p.1-p.2|}
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have hi:=pairPoisson_mul_fst_event_integrable hh w hwm hwi hwn hB
  change (∫ p:ℝ×ℝ,pairPoisson h p*w p.1*B.indicator (fun _=>1) p ∂centralPairMeasure)≤_
  unfold centralPairMeasure at hi ⊢
  rw [integral_prod _ hi,←integral_const_mul]
  apply integral_mono hi.integral_prod_left (hwi.const_mul τ)
  intro x
  let S : Set ℝ := {y|Q*h< |x-y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_const.sub measurable_id))
  have he : (fun y:ℝ=>pairPoisson h (x,y)*w x*B.indicator (fun _=>1) (x,y))=
      S.indicator (fun y=>poissonKernel h (x-y)*w x) := by
    funext y
    by_cases hy:y∈S
    · have hyB:(x,y)∈B := hy
      simp [S,B,hy,hyB,pairPoisson]
    · have hyB:(x,y)∉B := hy
      simp [S,B,hy,hyB,pairPoisson]
  change (∫ y:ℝ,pairPoisson h (x,y)*w x*B.indicator (fun _=>1) (x,y))≤τ*w x
  rw [he,integral_indicator hS,integral_mul_const]
  simpa only [mul_comm τ (w x)] using mul_le_mul_of_nonneg_right (htail x) (hwn x)

end Erdos1968Tail
