module
public import KLRLeadingPartition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Complex MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal

def inverseWeight (P : Polynomial ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖P.derivative.eval z‖)⁻¹^2)

/-- A measurable transported reciprocal Jacobian on a singly covered sheet. -/
theorem leading_piece_weight (P : Polynomial ℂ) {B : Set ℂ}
    (hB : MeasurableSet B) (hinj : InjOn P.eval B)
    (hreg : ∀ z ∈ B, P.derivative.eval z ≠ 0) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ z ∈ B, g (P.eval z) = inverseWeight P z) ∧
      (∀ w ∉ P.eval '' B, g w = 0) ∧
      (∫⁻ w, g w ∂volume) = volume B := by
  classical
  by_cases hne : B.Nonempty
  · haveI : Nonempty B := ⟨⟨hne.some,hne.some_mem⟩⟩
    let D := fun z => complexMulReal (P.derivative.eval z)
    have hder : ∀ z ∈ B, HasFDerivWithinAt P.eval (D z) B z :=
      fun z hz => (polynomial_real_fderiv P z).hasFDerivWithinAt
    have hme := MeasureTheory.measurableEmbedding_of_fderivWithin hB hder hinj
    have hIm : MeasurableSet (P.eval '' B) :=
      MeasureTheory.measurable_image_of_fderivWithin hB hder hinj
    let v : ℂ → ℂ := fun w => (hme.invFun w).val
    have hv : Measurable v := measurable_subtype_coe.comp hme.measurable_invFun
    let W := fun w => inverseWeight P (v w)
    have hW : Measurable W := by
      unfold W inverseWeight
      exact ENNReal.measurable_ofReal.comp
        (((P.derivative.continuous.measurable.comp hv).norm.inv).pow_const 2)
    let g := (P.eval '' B).indicator W
    have hg0 : ∀ w ∉ P.eval '' B, g w = 0 :=
      fun w hw => indicator_of_notMem hw _
    have hg : Measurable g := hW.indicator hIm
    have hg_eq (z : ℂ) (hz : z ∈ B) : g (P.eval z) = inverseWeight P z := by
      have he : v (P.eval z) = z := by
        have h := hme.leftInverse_invFun ⟨z,hz⟩
        exact congrArg Subtype.val h
      simp only [g,indicator_of_mem (mem_image_of_mem _ hz),W,he]
    refine ⟨g,hg,hg_eq,hg0,?_⟩
    have hi : (∫⁻ w, g w ∂volume) = ∫⁻ w in P.eval '' B, g w ∂volume := by
      rw [← lintegral_indicator hIm]
      apply congrArg (fun g : ℂ → ℝ≥0∞ => ∫⁻ w, g w ∂volume)
      funext w
      by_cases hw : w ∈ P.eval '' B
      · simp [hw]
      · simp [hw,hg0 w hw]
    rw [hi,MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB hder hinj g]
    calc
      _ = ∫⁻ z in B, (1:ℝ≥0∞) ∂volume := by
        apply setLIntegral_congr_fun hB
        intro z hz
        change ENNReal.ofReal |(D z).det| * g (P.eval z) = 1
        rw [hg_eq z hz]
        change ENNReal.ofReal |(complexMulReal (P.derivative.eval z)).det| *
          inverseWeight P z = 1
        rw [complexMulReal_det,abs_of_nonneg (sq_nonneg _),inverseWeight,
          ←ENNReal.ofReal_mul (sq_nonneg _)]
        have hz0 : ‖P.derivative.eval z‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (hreg z hz)
        rw [←mul_pow,mul_inv_cancel₀ hz0,one_pow,ENNReal.ofReal_one]
      _ = volume B := by simp
  · have hE : B=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst B
    exact ⟨fun _ => 0,measurable_const,by simp,by simp,by simp⟩

end KLR2025
