module
public import F16Proof.L2Rounding
public import Mathlib.Analysis.Convolution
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

def shiftedPair (a:Phase m→ℝ)(h z:Phase m):ℝ:=a (z+h)*a (h-z)

theorem shiftedPair_meas {a:Phase m→ℝ}(ha:Measurable a)(h:Phase m):
    Measurable (shiftedPair a h):=
  (ha.comp (measurable_id.add measurable_const)).mul
    (ha.comp (measurable_const.sub measurable_id))

theorem shiftedPair_integrable {a:Phase m→ℝ}(ha:MemLp a 2 ν)(h:Phase m):
    Integrable (shiftedPair a h) ν:=
  (ha.comp_measurePreserving (measurePreserving_add_right ν h)).integrable_mul
    (ha.comp_measurePreserving (phase_reflect_preserving h))

theorem bounded_product_memLp {a b:Phase m→ℝ} (ha:Measurable a)(hb:Measurable b)
    (hb2:MemLp b 2 ν)(K:ℝ)(hK:0≤K)(hab:∀z,|a z|≤K):
    MemLp (fun z=>a z*b z) 2 ν:=by
  apply (hb2.const_mul K).of_le ((ha.mul hb).aestronglyMeasurable)
  exact Eventually.of_forall fun z=>by
    change |a z*b z|≤|K*b z|
    rw [abs_mul,abs_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hab z) (abs_nonneg _)

theorem shiftedPair_memLp {a:Phase m→ℝ}(ha:Measurable a)(ha2:MemLp a 2 ν)
    (K:ℝ)(hK:0≤K)(hB:∀z,|a z|≤K)(h:Phase m):
    MemLp (shiftedPair a h) 2 ν:=
  bounded_product_memLp (ha.comp (measurable_id.add measurable_const))
    (ha.comp (measurable_const.sub measurable_id))
    (ha2.comp_measurePreserving (phase_reflect_preserving h)) K hK (fun z=>hB (z+h))

theorem shiftedPair_convolution (a:Phase m→ℝ)(h:Phase m):
    (∫ z,shiftedPair a h z)=convolution a a ((2:ℝ) • h):=by
  have hEq (z:Phase m):shiftedPair a h z=a (z+h)*a ((2:ℝ) • h-(z+h)):=by
    unfold shiftedPair
    congr 2
    module
  simp_rw [hEq]
  exact integral_add_right_eq_self (fun z:Phase m=>a z*a ((2:ℝ) • h-z)) h

theorem convolution_integrable_any {a b:Phase m→ℝ}(ha:Integrable a ν)(hb:Integrable b ν):
    Integrable (convolution a b) ν:=
  ha.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hb

theorem convolution_integral_any {a b:Phase m→ℝ}(ha:Integrable a ν)(hb:Integrable b ν):
    (∫ s,convolution a b s)=(∫ z,a z)*(∫ z,b z):=
  MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) ha hb

theorem integrate_shiftedPair {a:Phase m→ℝ}(ha:Integrable a ν):
    Integrable (fun h=>∫ z,shiftedPair a h z) ν ∧
      (∫ h,∫ z,shiftedPair a h z)=(M m^2)⁻¹*(∫ z,a z)^2:=by
  simp_rw [shiftedPair_convolution]
  refine ⟨?_,?_⟩
  · exact (convolution_integrable_any ha ha).comp_smul (by norm_num : (2:ℝ)≠0)
  · rw [integral_dilate_two (convolution a a),convolution_integral_any ha ha]
    ring

theorem square_integrable_of_memLp {a:Phase m→ℝ}(ha:MemLp a 2 ν):
    Integrable (fun z=>(a z)^2) ν:=by
  simpa [Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha


end
end F16
