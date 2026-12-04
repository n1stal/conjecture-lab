module
public import F16Proof.ShiftCore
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

theorem flatQ_bound (ρ:DensitySpectrum m)(hL:0<flatL ρ)(z:Phase m):
    |flatQ ρ z|≤(Real.sqrt (flatL ρ))⁻¹:=by
  by_cases hz:z∈flatSet ρ <;> simp [flatQ,indR,hz,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

def shiftError (ρ:DensitySpectrum m)(i:ℕ)(h:Phase m):ℝ:=
  ∫ z,(shiftedPair (pureAmp (ρ.wave i)) h z-shiftedPair (flatQ ρ) h z)^2

def shiftFlatEnergy (ρ:DensitySpectrum m)(h:Phase m):ℝ:=
  ∫ z,(shiftedPair (flatQ ρ) h z)^2

theorem integrated_shift_error (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)
    (hL:0<flatL ρ):
    Integrable (shiftError ρ i) ν ∧
      (∫ h,shiftError ρ i h)≤(M m^2)⁻¹*(2*etaRound ρ hρ i):=by
  let a:=pureAmp (ρ.wave i)
  let q:=flatQ ρ
  let a2 (z:Phase m):ℝ:=(a z)^2
  let q2 (z:Phase m):ℝ:=(q z)^2
  let aq (z:Phase m):ℝ:=a z*q z
  have hA:=pureAmp_memLp ρ i
  have hQ:=flatQ_memLp ρ hρ
  have hAm:=pureAmp_measurable (ρ.wave_meas i)
  have hQm:Measurable q:=measurable_const.mul (indR_meas _ (flatSet_measurable ρ))
  have hAb:∀z,|a z|≤1:=pureAmp_abs_bound (ρ.wave_mem i) (ρ.wave_sq i)
  have hQb:=flatQ_bound ρ hL
  have hAi:Integrable a2 ν:=square_integrable_of_memLp hA
  have hQi:Integrable q2 ν:=square_integrable_of_memLp hQ
  have hAQ:Integrable aq ν:=hA.integrable_mul hQ
  have hA2:MemLp a2 2 ν:=by
    simpa [a2,pow_two] using bounded_product_memLp hAm hAm hA 1 (by norm_num) hAb
  have hQ2:MemLp q2 2 ν:=by
    simpa [q2,pow_two] using bounded_product_memLp hQm hQm hQ _ (by positivity) hQb
  have hAQ2:MemLp aq 2 ν:=bounded_product_memLp hAm hQm hQ 1 (by norm_num) hAb
  have hOuterA:=integrate_shiftedPair hAi
  have hOuterQ:=integrate_shiftedPair hQi
  have hOuterAQ:=integrate_shiftedPair hAQ
  have he (h:Phase m):shiftError ρ i h=
      (∫ z,shiftedPair a2 h z)+(∫ z,shiftedPair q2 h z)-2*(∫ z,shiftedPair aq h z):=by
    have hpa:=shiftedPair_integrable hA2 h
    have hpq:=shiftedPair_integrable hQ2 h
    have hpaq:Integrable (fun z=>2*shiftedPair aq h z) ν:=
      (shiftedPair_integrable hAQ2 h).const_mul _
    have hpSum:Integrable (fun z=>shiftedPair a2 h z+shiftedPair q2 h z) ν:=hpa.add hpq
    rw [←integral_const_mul,←integral_add hpa hpq,←integral_sub hpSum hpaq]
    unfold shiftError
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by unfold shiftedPair a2 q2 aq a q;ring
  have hfEq : shiftError ρ i = fun h=>
      (∫ z,shiftedPair a2 h z)+(∫ z,shiftedPair q2 h z)-2*(∫ z,shiftedPair aq h z):=funext he
  have hs:Integrable (fun h=>(∫ z,shiftedPair a2 h z)+(∫ z,shiftedPair q2 h z)) ν:=
    hOuterA.1.add hOuterQ.1
  have ht:Integrable (fun h=>2*(∫ z,shiftedPair aq h z)) ν:=hOuterAQ.1.const_mul 2
  rw [hfEq]
  refine ⟨hs.sub ht,?_⟩
  rw [integral_sub hs ht,integral_add hOuterA.1 hOuterQ.1,integral_const_mul,hOuterA.2,hOuterQ.2,hOuterAQ.2]
  have hma:(∫ z,a2 z)=1:=by simpa [a2,a,pow_two] using spectral_amp_orthogonal ρ i i
  have hmq:(∫ z,q2 z)=1:=by
    simp_rw [q2,q,flatQ_sq ρ hL]
    exact (flatProb ρ hρ hL).mass
  let A:=pureLp ρ i
  let Q:=flatQLp ρ hρ
  have hi:(∫ z,aq z)=inner ℝ A Q:=by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(pureAmp_memLp ρ i).coeFn_toLp,(flatQ_memLp ρ hρ).coeFn_toLp] with z ha hq
    change aq z=inner ℝ (A z) (Q z)
    rw [show A z=a z from ha,show Q z=q z from hq]
    simp [aq,RCLike.inner_apply',mul_comm]
  have hn:etaRound ρ hρ i=2-2*inner ℝ A Q:=by
    unfold etaRound
    change ‖A-Q‖^2=_
    rw [norm_sub_sq_real,show ‖A‖=1 from pureLp_norm ρ i,show ‖Q‖=1 from flatQLp_norm ρ hρ hL]
    ring
  rw [hma,hmq,hi,hn]
  have hineq:2-2*(inner ℝ A Q)^2≤2*(2-2*inner ℝ A Q):=by
    nlinarith [sq_nonneg (1-inner ℝ A Q)]
  have hh := mul_le_mul_of_nonneg_left hineq (show 0≤(M m^2)⁻¹ by positivity)
  linarith


end
end F16
