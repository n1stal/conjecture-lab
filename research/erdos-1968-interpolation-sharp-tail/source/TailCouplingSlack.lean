module
public import TailCouplingWindow
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory
open scoped Classical ENNReal

/-- Arbitrary measurable coupling of two real random variables; no
independence assumption is imposed. A continuum of shifted interval
windows converts their marginal surplus into integrated transport slack. -/
theorem coupling_slack {X : Type*} [MeasurableSpace X]
    (μ:Measure X) [IsProbabilityMeasure μ] {U V:X→ℝ}
    (hU:Measurable U) (hV:Measurable V) {W ξ:ℝ}
    (hW:0≤W) (hW2:W≤2) (hξ:0≤ξ)
    (hmarg : ∀ a:ℝ, |a|≤1 → 1≤W →
      standardWindowMass a W-ξ ≤ μ.real {y|a-W≤U y ∧ U y≤a+W} ∧
      standardWindowMass a W-ξ ≤ μ.real {y|a-W≤V y ∧ V y≤a+W}) :
    (max 0 (W-1))*Real.sqrt (max 0 (W-1))/(8*Real.pi)-ξ ≤
      ∫ y, max 0 (W-|U y-V y|/2) ∂μ := by
  let F : X→ℝ := fun y=>max 0 (W-|U y-V y|/2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFn (y:X) : 0≤F y := le_max_left _ _
  have hFb (y:X) : F y≤W := max_le hW (sub_le_self _ (by positivity))
  have hFi : Integrable F μ := (integrable_const W).mono_nonneg hF.aestronglyMeasurable
    (Eventually.of_forall hFn) (Eventually.of_forall hFb)
  change _ ≤ ∫ y,F y ∂μ
  by_cases hW1 : W≤1
  · rw [max_eq_left (sub_nonpos.mpr hW1)]
    simp only [zero_mul,zero_div,zero_sub]
    exact (neg_nonpos.mpr hξ).trans (integral_nonneg hFn)
  have hW1' : 1≤W := le_of_lt (lt_of_not_ge hW1)
  let d:=W-1
  let q:=Real.sqrt d/2
  have hd : 0≤d := sub_nonneg.mpr hW1'
  have hd1 : d≤1 := by dsimp [d]; linarith
  have hq : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := by
    have hs := Real.sqrt_le_sqrt hd1
    rw [Real.sqrt_one] at hs
    dsimp [q]; linarith
  let I : Set ℝ := Icc (-q) q
  let τ : Measure ℝ := volume.restrict I
  have hτfinite : IsFiniteMeasure τ := by
    constructor
    change (volume.restrict I) Set.univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    dsimp [I]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure τ := hτfinite
  let S : Set (ℝ×X) := {ay| ay.1-W≤U ay.2 ∧ U ay.2≤ay.1+W ∧
    ay.1-W≤V ay.2 ∧ V ay.2≤ay.1+W}
  have hS : MeasurableSet S := by
    dsimp [S]
    exact (measurableSet_le (measurable_fst.sub measurable_const) (hU.comp measurable_snd)).inter
      ((measurableSet_le (hU.comp measurable_snd) (measurable_fst.add measurable_const)).inter
      ((measurableSet_le (measurable_fst.sub measurable_const) (hV.comp measurable_snd)).inter
        (measurableSet_le (hV.comp measurable_snd) (measurable_fst.add measurable_const))))
  let k : ℝ×X→ℝ := S.indicator (fun _=>1)
  have hk : Measurable k := measurable_const.indicator hS
  have hki : Integrable k (τ.prod μ) := (integrable_const (1:ℝ)).mono hk.aestronglyMeasurable
    (Eventually.of_forall fun ay=>by by_cases ha:ay∈S <;> simp [k,ha])
  have hrows (a:ℝ) (ha:a∈I) : d/(4*Real.pi)-2*ξ ≤
      ∫ y,k (a,y) ∂μ := by
    let A : Set X := {y|a-W≤U y ∧ U y≤a+W}
    let B : Set X := {y|a-W≤V y ∧ V y≤a+W}
    have hA : MeasurableSet A :=
      (measurableSet_le measurable_const hU).inter (measurableSet_le hU measurable_const)
    have hB : MeasurableSet B :=
      (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
    have ha' : |a|≤q := abs_le.mpr ha
    have hmar := hmarg a (ha'.trans hq1) hW1'
    have hstd := standardWindowMass_lower hW1' hW2 (by simpa [q,d] using ha')
    have huu : μ.real (A∪B)≤1 := by
      calc
        _ ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
        _ = 1 := probReal_univ
    have hadd := measureReal_union_add_inter (μ:=μ) (s:=A) hB
    have hrow : (fun y=>k (a,y)) = (A∩B).indicator (fun _=>1) := by
      funext y
      by_cases hy:y∈A∩B
      · have hy' : (a,y)∈S := by simpa [A,B,S,and_assoc] using hy
        simp [k,hy,hy']
      · have hy' : (a,y)∉S := by
          simpa [A,B,S,and_assoc] using hy
        simp [k,hy,hy']
    rw [hrow]
    change _ ≤ ∫ y, (A∩B).indicator (1:X→ℝ) y ∂μ
    rw [integral_indicator_one (hA.inter hB)]
    change standardWindowMass a W-ξ ≤ μ.real A ∧
      standardWindowMass a W-ξ ≤ μ.real B at hmar
    change 1/2+d/(8*Real.pi) ≤ standardWindowMass a W at hstd
    have hdouble : 2*(d/(8*Real.pi))=d/(4*Real.pi) := by ring
    linarith [hmar.1,hmar.2]
  have hcols (y:X) : (∫ a,k (a,y) ∂τ) ≤ 2*F y := by
    let C : Set ℝ := Icc (max (U y) (V y)-W) (min (U y) (V y)+W)
    have he (a:ℝ) : (a,y)∈S ↔ a∈C := by
      change (a-W≤U y ∧ U y≤a+W ∧ a-W≤V y ∧ V y≤a+W) ↔
        max (U y) (V y)-W≤a ∧ a≤min (U y) (V y)+W
      -- Explicit endpoint inequalities, including the empty-interval case.
      constructor
      · rintro ⟨h1,h2,h3,h4⟩
        have hh1 : max (U y) (V y)≤a+W := max_le h2 h4
        have hh2 : a-W≤min (U y) (V y) := le_min h1 h3
        exact ⟨by linarith,by linarith⟩
      · rintro ⟨h1,h2⟩
        have hh1 : U y≤max (U y) (V y) := le_max_left _ _
        have hh2 : V y≤max (U y) (V y) := le_max_right _ _
        have hh3 : min (U y) (V y)≤U y := min_le_left _ _
        have hh4 : min (U y) (V y)≤V y := min_le_right _ _
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have hcol : (fun a=>k (a,y))=C.indicator (fun _=>1) := by
      funext a
      by_cases ha:a∈C
      · simp [k,ha,(he a).mpr ha]
      · simp [k,ha,show (a,y)∉S from fun hs=>ha ((he a).mp hs)]
    rw [hcol]
    change (∫ a,C.indicator (1:ℝ→ℝ) a ∂τ) ≤ _
    rw [integral_indicator_one (show MeasurableSet C from measurableSet_Icc)]
    have hmono : τ.real C≤volume.real C := by
      dsimp [τ]
      rw [measureReal_restrict_apply measurableSet_Icc]
      exact measureReal_mono inter_subset_left (by
        dsimp [C]
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top)
    apply hmono.trans
    dsimp [C,F]
    rw [Real.volume_real_Icc]
    have hlen : min (U y) (V y)+W-(max (U y) (V y)-W)=2*W-|U y-V y| := by
      by_cases hUV : U y≤V y
      · rw [min_eq_left hUV,max_eq_right hUV,abs_of_nonpos (sub_nonpos.mpr hUV)]
        ring
      · have hVU : V y≤U y := le_of_not_ge hUV
        rw [min_eq_right hVU,max_eq_left hVU,abs_of_nonneg (sub_nonneg.mpr hVU)]
        ring
    rw [hlen]
    have heq : max (2*W-|U y-V y|) 0 =
        2*max 0 (W-|U y-V y|/2) := by
      by_cases hh : W-|U y-V y|/2≤0
      · rw [max_eq_right (by linarith),max_eq_left hh,mul_zero]
      · rw [max_eq_left (by linarith),max_eq_right (le_of_not_ge hh)]
        ring
    exact heq.le
  have hmass : τ.real Set.univ=Real.sqrt d := by
    dsimp [τ,I]
    rw [measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by linarith)]
    dsimp [q]; ring
  have hlow : Real.sqrt d*(d/(4*Real.pi)-2*ξ) ≤
      ∫ a,∫ y,k (a,y) ∂μ ∂τ := by
    have ha : ∀ᵐ a∂τ, a∈I := ae_restrict_mem measurableSet_Icc
    have hh := integral_mono_ae (integrable_const (d/(4*Real.pi)-2*ξ))
      hki.integral_prod_left (ha.mono hrows)
    simpa only [integral_const,hmass,smul_eq_mul] using hh
  have hupp : (∫ y,∫ a,k (a,y) ∂τ ∂μ) ≤ 2*∫ y,F y ∂μ := by
    have hh := integral_mono hki.integral_prod_right (hFi.const_mul 2) hcols
    simpa only [integral_const_mul] using hh
  rw [← integral_prod k hki] at hlow
  rw [← integral_prod_symm k hki] at hupp
  have hcombine := hlow.trans hupp
  have hs1 : Real.sqrt d≤1 := by simpa using Real.sqrt_le_sqrt hd1
  have herror : ξ*Real.sqrt d≤ξ := mul_le_of_le_one_right hξ hs1
  have hh : Real.sqrt d*(d/(4*Real.pi)-2*ξ) =
      2*(d*Real.sqrt d/(8*Real.pi))-2*(ξ*Real.sqrt d) := by ring
  rw [hh] at hcombine
  rw [max_eq_right hd]
  change d*Real.sqrt d/(8*Real.pi)-ξ ≤ _
  linarith

/-- Jensen for x ↦ x√x on a probability space, via a polynomial
supporting tangent inequality. No additional convex-integral theorem
or rpow rewriting is needed. -/
theorem integral_mul_sqrt_ge {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsProbabilityMeasure μ] {f:X→ℝ}
    (hf:Measurable f) (hlo:∀ x,0≤f x) (hhi:∀ x,f x≤1) :
    (∫ x,f x∂μ)*Real.sqrt (∫ x,f x∂μ) ≤ ∫ x,f x*Real.sqrt (f x)∂μ := by
  let m:=∫ x,f x∂μ
  have hfi : Integrable f μ := (integrable_const (1:ℝ)).mono_nonneg hf.aestronglyMeasurable
    (Eventually.of_forall hlo) (Eventually.of_forall hhi)
  have hm : 0≤m := integral_nonneg hlo
  have hfs : Integrable (fun x=>f x*Real.sqrt (f x)) μ := by
    apply (integrable_const (1:ℝ)).mono_nonneg (by fun_prop)
    · exact Eventually.of_forall (fun x=>mul_nonneg (hlo x) (Real.sqrt_nonneg _))
    · apply Eventually.of_forall
      intro x
      have hs : Real.sqrt (f x)≤1 := by simpa using Real.sqrt_le_sqrt (hhi x)
      exact (mul_le_of_le_one_right (hlo x) hs).trans (hhi x)
  have hpoint (x:X) :
      (3/2:ℝ)*Real.sqrt m*f x-(1/2)*m*Real.sqrt m≤f x*Real.sqrt (f x) := by
    let a:=Real.sqrt m
    let b:=Real.sqrt (f x)
    have ha : 0≤a := Real.sqrt_nonneg _
    have hb : 0≤b := Real.sqrt_nonneg _
    have ha2 : a^2=m := Real.sq_sqrt hm
    have hb2 : b^2=f x := Real.sq_sqrt (hlo x)
    have hh : 0≤(b-a)^2*(2*b+a) := mul_nonneg (sq_nonneg _) (by positivity)
    change (3/2:ℝ)*a*f x-(1/2)*m*a≤f x*b
    rw [←ha2,←hb2]
    nlinarith only [hh]
  have hi := integral_mono ((hfi.const_mul _).sub (integrable_const _)) hfs hpoint
  change (∫ x,(3/2:ℝ)*Real.sqrt m*f x-(1/2)*m*Real.sqrt m∂μ) ≤ _ at hi
  rw [integral_sub (hfi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hi
  change m*Real.sqrt m≤_
  change (3/2:ℝ)*Real.sqrt m*m-(1/2)*m*Real.sqrt m≤_ at hi
  linarith

end Erdos1968Tail
