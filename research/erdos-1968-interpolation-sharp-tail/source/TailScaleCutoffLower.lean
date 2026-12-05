module
public import TailCouplingSlack

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory
open scoped Classical ENNReal

/-- The one-dimensional interval used for the transport average has
Lebesgue mass exactly one. -/
theorem cutoff_central_prob :
    IsProbabilityMeasure ((volume:Measure ℝ).restrict centralInterval) := by
  apply isProbabilityMeasure_iff_real.mpr
  rw [measureReal_restrict_apply_univ]
  unfold centralInterval
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- Conversion of the PSD reciprocal-ratio estimate into a positive
integrated window surplus. This step requires no properties of the row
apart from the exact positive ratio. -/
theorem reciprocal_window_mean {r W:ℝ→ℝ} {a t B:ℝ}
    (hr:∀ x,0<r x) (hrm:Measurable r) (hW:Measurable W)
    (ha:1≤a) (ha2:a≤2) (ht:0<t)
    (hEq:∀ x,W x=a*r x)
    (hB:(∫ x in centralInterval,min 2 (1/r x))≤B)
    (hmargin:B+2/t≤a) :
    1/t ≤ ∫ x in centralInterval,max 0 (min 2 (W x)-1) := by
  let μ : Measure ℝ := volume.restrict centralInterval
  letI : IsProbabilityMeasure μ := cutoff_central_prob
  let q : ℝ→ℝ := fun x=>max 0 (min 2 (W x)-1)
  let f : ℝ→ℝ := fun x=>min 2 (1/r x)
  let m := ∫ x,q x∂μ
  have hqm : Measurable q := by dsimp [q]; fun_prop
  have hfm : Measurable f := by dsimp [f]; fun_prop
  have hq0 (x:ℝ):0≤q x := le_max_left _ _
  have hq1 (x:ℝ):q x≤1 := by
    apply max_le (by norm_num)
    linarith [min_le_left (2:ℝ) (W x)]
  have hf0 (x:ℝ):0≤f x := le_min (by norm_num) (one_div_nonneg.mpr (hr x).le)
  have hf2 (x:ℝ):f x≤2 := min_le_left _ _
  have hqi : Integrable q μ := (integrable_const (1:ℝ)).mono_nonneg hqm.aestronglyMeasurable
    (Eventually.of_forall hq0) (Eventually.of_forall hq1)
  have hfi : Integrable f μ := (integrable_const (2:ℝ)).mono_nonneg hfm.aestronglyMeasurable
    (Eventually.of_forall hf0) (Eventually.of_forall hf2)
  have hpoint (x:ℝ):a*(1-q x)≤f x := by
    have hrx := hr x
    have hWx := hEq x
    have hwpos : 0<W x := by rw [hWx]; positivity
    have ha0 : 0≤a := by linarith
    by_cases hh : W x≤1
    · have hqz : q x=0 := by
        dsimp [q]
        rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      rw [hqz,sub_zero,mul_one]
      dsimp [f]
      exact le_min ha2 ((le_div_iff₀ hrx).mpr (by linarith))
    · by_cases hh2 : 2≤W x
      · have hqone:q x=1 := by
          dsimp [q]
          rw [min_eq_left hh2]
          norm_num
        rw [hqone,sub_self,mul_zero]
        exact hf0 x
      · have hwlo : 1≤W x := le_of_not_ge hh
        have hwhi : W x≤2 := le_of_not_ge hh2
        have hqEq : q x=W x-1 := by
          dsimp [q]
          rw [min_eq_right hwhi,max_eq_right (sub_nonneg.mpr hwlo)]
        rw [hqEq]
        dsimp [f]
        apply le_min
        · have hh3 := mul_le_mul_of_nonneg_left (show 1-(W x-1)≤1 by linarith) ha0
          linarith
        · apply (le_div_iff₀ hrx).mpr
          have hh3 : (1-(W x-1))*W x≤1 := by
            nlinarith [sq_nonneg (W x-1)]
          calc
            a*(1-(W x-1))*r x = (1-(W x-1))*W x := by rw [hWx]; ring
            _ ≤ 1 := hh3
  have hi := integral_mono (((integrable_const (1:ℝ)).sub hqi).const_mul a) hfi hpoint
  rw [integral_const_mul] at hi
  change a*(∫ x,1-q x∂μ)≤_ at hi
  rw [integral_sub (integrable_const _) hqi,
    integral_const,probReal_univ,one_smul] at hi
  change a*(1-m)≤∫x,f x∂μ at hi
  change (∫ x,f x∂μ)≤B at hB
  have hm : 0≤m := integral_nonneg hq0
  have hmul : a*m≤2*m := mul_le_mul_of_nonneg_right ha2 hm
  change 1/t≤m
  have he : a*(1-m)=a-a*m := by ring
  have htwo : 2/t=2*(1/t) := by ring
  rw [he] at hi
  rw [htwo] at hmargin
  linarith only [hi,hB,hmargin,hmul]

/-- The integrated probability slack has order t⁻³/² once the first
moment of the positive window excess is at least t⁻¹. -/
theorem integrate_window_transport {W H:ℝ→ℝ} {t ξ:ℝ}
    (ht:0<t) (hW:Measurable W)
    (hHi:IntegrableOn H centralInterval)
    (hmean:1/t≤∫ x in centralInterval,max 0 (min 2 (W x)-1))
    (hpoint:∀ x∈centralInterval,
      (max 0 (min 2 (W x)-1))*Real.sqrt (max 0 (min 2 (W x)-1))/(8*Real.pi)-ξ≤H x) :
    1/(8*Real.pi*(t*Real.sqrt t))-ξ ≤ ∫ x in centralInterval,H x := by
  let μ:Measure ℝ := volume.restrict centralInterval
  letI : IsProbabilityMeasure μ := cutoff_central_prob
  let q:ℝ→ℝ := fun x=>max 0 (min 2 (W x)-1)
  have hqm : Measurable q := by dsimp [q]; fun_prop
  have hq0 (x:ℝ):0≤q x := le_max_left _ _
  have hq1 (x:ℝ):q x≤1 := by
    apply max_le (by norm_num)
    linarith [min_le_left (2:ℝ) (W x)]
  have hj := integral_mul_sqrt_ge μ hqm hq0 hq1
  let m := ∫ x,q x∂μ
  change m*Real.sqrt m≤∫ x,q x*Real.sqrt (q x)∂μ at hj
  change 1/t≤m at hmean
  have hm0 : 0≤m := integral_nonneg hq0
  have hsq := Real.sqrt_le_sqrt hmean
  have hs := mul_le_mul hmean hsq (Real.sqrt_nonneg _) hm0
  have htarget : 1/(t*Real.sqrt t)≤m*Real.sqrt m := by
    calc
      _ = (1/t)*Real.sqrt (1/t) := by rw [Real.sqrt_div zero_le_one,Real.sqrt_one]; ring
      _ ≤ _ := hs
  have hqsi : Integrable (fun x=>q x*Real.sqrt (q x)) μ := by
    apply (integrable_const (1:ℝ)).mono_nonneg (by fun_prop)
    · exact Eventually.of_forall fun x=>mul_nonneg (hq0 x) (Real.sqrt_nonneg _)
    · exact Eventually.of_forall fun x=>
        (mul_le_of_le_one_right (hq0 x) (by simpa using Real.sqrt_le_sqrt (hq1 x))).trans (hq1 x)
  have hloi : Integrable (fun x=>q x*Real.sqrt (q x)/(8*Real.pi)-ξ) μ :=
    (hqsi.div_const _).sub (integrable_const ξ)
  have hHi' : Integrable H μ := hHi
  have hae : ∀ᵐ x∂μ,x∈centralInterval := ae_restrict_mem measurableSet_Icc
  have hlow := integral_mono_ae hloi hHi' (hae.mono hpoint)
  rw [integral_sub (hqsi.div_const _) (integrable_const _),integral_div,
    integral_const,probReal_univ,one_smul] at hlow
  change _ ≤ ∫x,H x∂μ
  calc
    _ = (1/(t*Real.sqrt t))/(8*Real.pi)-ξ := by ring
    _ ≤ m*Real.sqrt m/(8*Real.pi)-ξ :=
      sub_le_sub_right (div_le_div_of_nonneg_right htarget (by positivity)) _
    _ ≤ (∫x,q x*Real.sqrt (q x)∂μ)/(8*Real.pi)-ξ :=
      sub_le_sub_right (div_le_div_of_nonneg_right hj (by positivity)) _
    _ ≤ _ := hlow

end Erdos1968Tail
