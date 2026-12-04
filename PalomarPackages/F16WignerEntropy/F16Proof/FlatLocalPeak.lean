module
public import F16Proof.FlatContinuous
@[expose] public section
/-! A near-flat physical pure Wigner amplitude forces an intermediate
intersection size, with explicit constants in one mode. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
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

theorem epsRound_integral (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ):
    epsRound ρ hρ i ^2=∫ z,(pureAmp (ρ.wave i) z-flatP ρ z)^2:=by
  unfold epsRound
  apply real_lp_normSq_ae
  filter_upwards [Lp.coeFn_sub (pureLp ρ i) (flatPLp ρ hρ),
    (pureAmp_memLp ρ i).coeFn_toLp,(flatP_memLp ρ hρ).coeFn_toLp] with z hz ha hp
  rw [hz]
  change pureLp ρ i z-flatPLp ρ hρ z=_
  rw [show pureLp ρ i z=pureAmp (ρ.wave i) z from ha,
    show flatPLp ρ hρ z=flatP ρ z from hp]

theorem flatP_norm_interval (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ):
    1-epsRound ρ hρ i≤‖flatPLp ρ hρ‖ ∧
    ‖flatPLp ρ hρ‖≤1+epsRound ρ hρ i:=by
  have h1:=norm_le_norm_sub_add (pureLp ρ i) (flatPLp ρ hρ)
  have h2:=norm_le_norm_sub_add (flatPLp ρ hρ) (pureLp ρ i)
  rw [pureLp_norm] at h1 h2
  rw [norm_sub_rev (flatPLp ρ hρ) (pureLp ρ i)] at h2
  unfold epsRound
  constructor <;> linarith

theorem flatP_bound (ρ:DensitySpectrum m)(z:Phase m):
    |flatP ρ z|≤coeffC ρ:=by
  by_cases hz:z∈flatSet ρ <;>
    simp [flatP,indR,hz,abs_of_pos (c_pos ρ), (c_pos ρ).le]

theorem exists_large_amp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)
    (he:epsRound ρ hρ i<(13/200)*‖flatPLp ρ hρ‖):
    ∃ z:Phase m,(187/200)*coeffC ρ≤pureAmp (ρ.wave i) z:=by
  by_contra! hh
  let a:=pureAmp (ρ.wave i)
  let p:=flatP ρ
  have hi : Integrable (fun z=>(a z-p z)^2) ν:=
    square_integrable_of_memLp ((pureAmp_memLp ρ i).sub (flatP_memLp ρ hρ))
  have hj : Integrable (fun z=>(p z)^2) ν:=square_integrable_of_memLp (flatP_memLp ρ hρ)
  have hpt(z:Phase m):(13/200:ℝ)^2*(p z)^2≤(a z-p z)^2:=by
    by_cases hz:z∈flatSet ρ
    · have hzp:p z=coeffC ρ:=by simp [p,flatP,indR,hz]
      have hza:a z<(187/200)*coeffC ρ:=hh z
      rw [hzp]
      have hp1:0≤(13/200)*coeffC ρ:=mul_nonneg (by norm_num) (c_pos ρ).le
      have hp2:(13/200)*coeffC ρ≤coeffC ρ-a z:=by linarith
      have hsq:((13/200)*coeffC ρ)^2≤(coeffC ρ-a z)^2:=
        (sq_le_sq₀ hp1 (by linarith)).mpr hp2
      nlinarith
    · have hzp:p z=0:=by simp [p,flatP,indR,hz]
      rw [hzp];nlinarith [sq_nonneg (a z)]
  have hI:=integral_mono (hj.const_mul ((13/200:ℝ)^2)) hi hpt
  rw [integral_const_mul] at hI
  have hP:‖flatPLp ρ hρ‖^2=∫ z,(p z)^2:=
    real_lp_normSq_ae (flatPLp ρ hρ) ((flatP_memLp ρ hρ).coeFn_toLp)
  change (13/200:ℝ)^2*(∫ z,(p z)^2)≤∫ z,(a z-p z)^2 at hI
  rw [←hP,←epsRound_integral ρ hρ i] at hI
  have hneg:=mul_pos (sub_pos.mpr he)
    (show 0<(13/200)*‖flatPLp ρ hρ‖+epsRound ρ hρ i by linarith [show 0≤epsRound ρ hρ i from norm_nonneg _])
  nlinarith

theorem flat_convolution (ρ:DensitySpectrum m)(h:Phase m):
    convolution (flatP ρ) (flatP ρ) ((2:ℝ) • h)=coeffC ρ^2*shiftSize ρ h:=by
  unfold convolution flatP shiftSize
  simp_rw [show ∀z:Phase m,coeffC ρ*indR (flatSet ρ) z*
      (coeffC ρ*indR (flatSet ρ) ((2:ℝ) • h-z))=
      coeffC ρ^2*(indR (flatSet ρ) z*indR (flatSet ρ) ((2:ℝ) • h-z)) by intro;ring,
    integral_const_mul]
  rfl

theorem pure_convolution (ρ:DensitySpectrum m)(i:ℕ)(h:Phase m):
    convolution (pureAmp (ρ.wave i)) (pureAmp (ρ.wave i)) ((2:ℝ) • h)=
      (pureAmp (ρ.wave i) h)^2:=by
  rw [outer_interference (ρ.wave_meas i) (ρ.wave_meas i) (ρ.wave_mem i) (ρ.wave_mem i)]
  have he:(1/2:ℝ) • ((2:ℝ) • h)=h:=by module
  rw [he]
  have hre:amp (ρ.wave i) (ρ.wave i) h=(pureAmp (ρ.wave i) h:ℂ):=by
    apply Complex.ext
    · rfl
    · simp [amp_self_real]
  rw [hre,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem one_eps_constants (ρ:DensitySpectrum 1)(hρ:WignerPositive ρ)(i:ℕ)
    (ht:1-(1/960:ℝ)≤purity ρ)
    (he:epsRound ρ hρ i≤Real.sqrt ((8/3)*(1/960))+Real.sqrt 2*(1/960)):
    epsRound ρ hρ i<11/200 ∧ epsRound ρ hρ i<(9/40)*coeffC ρ^2 ∧
      coeffC ρ≤1/2:=by
  have hs:Real.sqrt ((8/3:ℝ)*(1/960))≤53/1000:=by
    have h:=Real.sq_sqrt (show 0≤(8/3:ℝ)*(1/960) by norm_num)
    have h0:=Real.sqrt_nonneg ((8/3:ℝ)*(1/960))
    by_contra! hh
    have hm:=mul_pos (sub_pos.mpr hh) (show 0<Real.sqrt ((8/3:ℝ)*(1/960))+53/1000 by positivity)
    nlinarith
  have hs2:Real.sqrt 2≤3/2:=by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have he':epsRound ρ hρ i<11/200:=by linarith
  have hc1:499/1000≤coeffC ρ:=by unfold coeffC M;norm_num;linarith
  have hc2:coeffC ρ≤1/2:=by unfold coeffC M;norm_num;linarith [purity_le_one ρ]
  have hsq:(499/1000:ℝ)^2≤coeffC ρ^2:=(sq_le_sq₀ (by norm_num) (c_pos ρ).le).mpr hc1
  exact ⟨he',by linarith,hc2⟩

theorem exists_one_shift (ρ:DensitySpectrum 1)(hρ:WignerPositive ρ)(i:ℕ)
    (he:epsRound ρ hρ i<11/200)
    (hec:epsRound ρ hρ i<(9/40)*coeffC ρ^2):
    ∃ h:Phase 1,shiftSize ρ h=2/5:=by
  have hnorm:=flatP_norm_interval ρ hρ i
  have hbig:epsRound ρ hρ i <(13/200)*‖flatPLp ρ hρ‖:=by linarith [hnorm.1]
  obtain ⟨z,hz⟩:=exists_large_amp ρ hρ i hbig
  have hC:=c_pos ρ
  have hc2:0<coeffC ρ^2:=by positivity
  have hzz:((187/200)*coeffC ρ)^2≤(pureAmp (ρ.wave i) z)^2:=
    (sq_le_sq₀ (by positivity) (by linarith)).mpr hz
  have hconv:=convolution_sub_bound (pureAmp_memLp ρ i) (flatP_memLp ρ hρ) ((2:ℝ) • z)
  rw [pure_convolution,flat_convolution] at hconv
  change |(pureAmp (ρ.wave i) z)^2-coeffC ρ^2*shiftSize ρ z|≤
    epsRound ρ hρ i*(‖pureLp ρ i‖+‖flatPLp ρ hρ‖) at hconv
  rw [pureLp_norm] at hconv
  have he1:0≤epsRound ρ hρ i:=norm_nonneg _
  have h1:=mul_le_mul_of_nonneg_left hnorm.2 he1
  have h2:=mul_le_mul_of_nonneg_right hec.le (show 0≤2+epsRound ρ hρ i by positivity)
  have h3:=mul_le_mul_of_nonneg_left he.le (show 0≤(9/40)*coeffC ρ^2 by positivity)
  have h4:epsRound ρ hρ i*(1+‖flatPLp ρ hρ‖)≤(9/40)*coeffC ρ^2*(2+11/200):=by
    linarith
  have h5:coeffC ρ^2*(2/5)<coeffC ρ^2*shiftSize ρ z:=by
    have hh:=le_abs_self ((pureAmp (ρ.wave i) z)^2-coeffC ρ^2*shiftSize ρ z)
    have hgap:=mul_pos (show (0:ℝ)<(187/200)^2-(9/40)*(2+11/200)-2/5 by norm_num) hc2
    nlinarith
  have hz':(2/5:ℝ)≤shiftSize ρ z:=le_of_lt ((mul_lt_mul_iff_right₀ hc2).mp h5)
  exact exists_shiftSize_eq ρ hρ (by decide) (2/5) (by norm_num) ⟨z,hz'⟩

end
end F16
