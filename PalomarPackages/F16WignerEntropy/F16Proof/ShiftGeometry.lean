module
public import F16Proof.ShiftError
@[expose] public section
/-! Averaged physical two-copy geometry. The shifted product is a literal
complex Wigner-kernel product, fixed by the independently derived transform. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

def shiftSet (ρ:DensitySpectrum m)(h:Phase m):Set (Phase m):=
  {z|z+h∈flatSet ρ ∧ h-z∈flatSet ρ}
def shiftSize (ρ:DensitySpectrum m)(h:Phase m):ℝ:=
  convolution (indR (flatSet ρ)) (indR (flatSet ρ)) ((2:ℝ) • h)

theorem shiftSet_measurable (ρ:DensitySpectrum m)(h:Phase m):
    MeasurableSet (shiftSet ρ h):=by
  have hm1:Measurable (fun z:Phase m=>z+h):=measurable_id.add measurable_const
  have hm2:Measurable (fun z:Phase m=>h-z):=measurable_const.sub measurable_id
  change MeasurableSet (((fun z:Phase m=>z+h) ⁻¹' flatSet ρ) ∩ ((fun z:Phase m=>h-z) ⁻¹' flatSet ρ))
  exact ((flatSet_measurable ρ).preimage hm1).inter ((flatSet_measurable ρ).preimage hm2)

theorem shiftSet_finite (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(h:Phase m):
    ν (shiftSet ρ h)≠⊤:=by
  have hsub:shiftSet ρ h⊆(fun z:Phase m=>z+h) ⁻¹' flatSet ρ:=fun z hz=>hz.1
  have hh:=measure_mono hsub (μ:=ν)
  rw [(measurePreserving_add_right ν h).measure_preimage (flatSet_measurable ρ).nullMeasurableSet] at hh
  exact ne_top_of_le_ne_top (flatSet_finite ρ hρ) hh

theorem shiftSize_eq (ρ:DensitySpectrum m)(h:Phase m):
    (ν (shiftSet ρ h)).toReal=shiftSize ρ h:=by
  have he(z:Phase m):indR (shiftSet ρ h) z=shiftedPair (indR (flatSet ρ)) h z:=by
    by_cases h1:z+h∈flatSet ρ <;> by_cases h2:h-z∈flatSet ρ <;>
      simp [indR,shiftedPair,shiftSet,h1,h2]
  rw [←show (∫ z,indR (shiftSet ρ h) z)=(ν (shiftSet ρ h)).toReal from
    integral_indicator_one (shiftSet_measurable ρ h)]
  simp_rw [he,shiftedPair_convolution,shiftSize]

theorem shiftSize_measurable (ρ:DensitySpectrum m):Measurable (shiftSize ρ):=
  (convolution_measurable (indR_meas _ (flatSet_measurable ρ))
    (indR_meas _ (flatSet_measurable ρ))).comp ((continuous_id.const_smul (2:ℝ)).measurable)

theorem flat_shift_indicator (ρ:DensitySpectrum m)(hL:0<flatL ρ)(h z:Phase m):
    shiftedPair (flatQ ρ) h z=(flatL ρ)⁻¹*indR (shiftSet ρ h) z:=by
  by_cases h1:z+h∈flatSet ρ <;> by_cases h2:h-z∈flatSet ρ <;>
    simp [flatQ,indR,shiftedPair,shiftSet,h1,h2]
  rw [←pow_two,inv_pow,Real.sq_sqrt hL.le]

theorem shiftFlatEnergy_eq (ρ:DensitySpectrum m)(hL:0<flatL ρ)(h:Phase m):
    shiftFlatEnergy ρ h=((flatL ρ)⁻¹)^2*shiftSize ρ h:=by
  unfold shiftFlatEnergy
  simp_rw [flat_shift_indicator ρ hL,mul_pow,indR_sq]
  have he : (∫ z,indR (shiftSet ρ h) z)=(ν (shiftSet ρ h)).toReal:=
    integral_indicator_one (shiftSet_measurable ρ h)
  rw [integral_const_mul,he,shiftSize_eq]

theorem mean_flat_eq_shift (ρ:DensitySpectrum m)(hL:0<flatL ρ)(h:Phase m):
    averageDensity (flatU ρ) h=M m^2*shiftFlatEnergy ρ h:=by
  unfold averageDensity flatU convolution
  rw [shiftFlatEnergy_eq ρ hL]
  simp_rw [show ∀z:Phase m,(flatL ρ)⁻¹*indR (flatSet ρ) z*
      ((flatL ρ)⁻¹*indR (flatSet ρ) ((2:ℝ) • h-z)) =
      ((flatL ρ)⁻¹)^2*(indR (flatSet ρ) z*indR (flatSet ρ) ((2:ℝ) • h-z)) by intro z;ring,
    integral_const_mul]
  rfl

end
end F16
