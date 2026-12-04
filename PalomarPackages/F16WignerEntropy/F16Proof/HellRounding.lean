module
public import F16Proof.RenyiMoments
@[expose] public section
/-! Actual Hellinger-budget rounding, using the already verified physical flat density. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem hell_flat_l2_deviation (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hk:Integrable (hellProfile ρ) ν)
    (hb:(∫ z,hellProfile ρ z)≤δ):
    (∫ z,(B ρ z-flatP ρ z)^2)≤(6:ℝ)*δ:=by
  have hC:=c_pos ρ
  have hK:=k_pos ρ
  have hi:Integrable (fun z=>(B ρ z-flatP ρ z)^2) ν:=by
    have hm:MemLp (fun z=>B ρ z-flatP ρ z) 2 ν:=(B_memLp ρ).sub (flatP_memLp ρ hρ)
    simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have point(z:Phase m):(B ρ z-flatP ρ z)^2≤(6)*purity ρ*hellProfile ρ z:=by
    have h:=hell_flat (scaledB_nonneg ρ hρ z)
    have he:=mul_le_mul_of_nonneg_left h (sq_nonneg (coeffC ρ))
    rw [←flatIndicator_eq ρ z] at he
    unfold scaledB at he
    have hl:coeffC ρ^2*(B ρ z/coeffC ρ-indR (flatSet ρ) z)^2=
        (B ρ z-flatP ρ z)^2:=by
      unfold flatP
      field_simp [hC.ne']
    rw [hl] at he
    have hr:coeffC ρ^2*((6:ℝ)*hellTerm (B ρ z/coeffC ρ))=
      (6)*purity ρ*hellProfile ρ z:=by
      unfold hellProfile scaledB coeffK coeffC
      field_simp [M_ne_zero m,(purity_pos ρ).ne']
      <;> ring
    rwa [hr] at he
  have h:=integral_mono hi (hk.const_mul ((6)*purity ρ)) point
  rw [integral_const_mul] at h
  have hK0:0≤∫ z,hellProfile ρ z:=integral_nonneg (hellProfile_nonneg ρ hρ)
  have h1:=mul_le_mul_of_nonneg_right (purity_le_one ρ) hK0
  nlinarith

theorem hell_flat_Z_bounds (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hk:Integrable (hellProfile ρ) ν)(hb:(∫ z,hellProfile ρ z)≤δ):
    -(24:ℝ)*δ≤flatZ ρ-1 ∧ flatZ ρ-1≤(6:ℝ)*δ:=by
  let f(z:Phase m):ℝ:=coeffK ρ*(2*scaledB ρ z-(scaledB ρ z)^2-indR (flatSet ρ) z)
  have hf:Integrable f ν:=
    ((((scaledB_integrable ρ hρ).const_mul 2).sub (scaledB_sq_integrable ρ)).sub
      (flatIndicator_integrable ρ hρ)).const_mul _
  have he : (∫ z,f z)=1-flatZ ρ:=by
    have h1:Integrable (fun z=>2*scaledB ρ z) ν:=(scaledB_integrable ρ hρ).const_mul 2
    have h2:Integrable (fun z=>2*scaledB ρ z-(scaledB ρ z)^2) ν:=h1.sub (scaledB_sq_integrable ρ)
    unfold f
    rw [integral_const_mul,integral_sub h2 (flatIndicator_integrable ρ hρ),
      integral_sub h1 (scaledB_sq_integrable ρ),
      integral_const_mul,scaledB_mass ρ hρ,scaledB_sq_mass,flatIndicator_mass,flatZ]
    field_simp [(k_pos ρ).ne'];ring
  have hp : ∀ z,-(6:ℝ)*hellProfile ρ z≤f z ∧ f z≤(24:ℝ)*hellProfile ρ z:=by
    intro z
    let x:=scaledB ρ z
    have hx:=scaledB_nonneg ρ hρ z
    have hkl:=(show 0≤hellTerm x from sq_nonneg _)
    have h:=flat_mass_decomposition (x:=x)
    have hK:0<coeffK ρ:=k_pos ρ
    have hid:f z=coeffK ρ*(2*x-x^2-flatten x):=by simp [f,x,flatIndicator_eq]
    rw [hid,h]
    change -(6:ℝ)*(coeffK ρ*hellTerm x)≤_ ∧ _≤(24:ℝ)*(coeffK ρ*hellTerm x)
    by_cases hh:1/2≤x
    · simp only [hh,ite_true]
      have h' : (x-flatten x)^2≤(6)*hellTerm x:=hell_flat hx
      simp only [flatten,hh,ite_true] at h'
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h' hK.le]
      · nlinarith [mul_nonneg hK.le (sq_nonneg (x-1)),mul_nonneg hK.le hkl]
    · simp only [hh,ite_false]
      have h' := hell_outside hx (lt_of_not_ge hh)
      constructor
      · have hh' : 0≤x*(2-x):=mul_nonneg hx (by linarith)
        nlinarith [mul_nonneg hK.le hh',mul_nonneg hK.le hkl]
      · have hh' : x*(2-x)≤2*x:=by nlinarith [sq_nonneg x]
        have h1:=mul_le_mul_of_nonneg_left h' hK.le
        have h2:=mul_le_mul_of_nonneg_left hh' hK.le
        nlinarith
  have h1:=integral_mono (hk.const_mul (-(6:ℝ))) hf (fun z=>(hp z).1)
  have h2:=integral_mono hf (hk.const_mul (24:ℝ)) (fun z=>(hp z).2)
  change (∫ z,-(6:ℝ)*hellProfile ρ z)≤∫ z,f z at h1
  change (∫ z,f z)≤∫ z,(24:ℝ)*hellProfile ρ z at h2
  rw [integral_const_mul,he] at h1
  rw [he,integral_const_mul] at h2
  constructor <;> linarith

theorem hell_flatL_pos (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hδb:δ≤1/960)(hk:Integrable (hellProfile ρ) ν)(hb:(∫ z,hellProfile ρ z)≤δ):
    0<flatL ρ:=by
  have h:= (hell_flat_Z_bounds ρ hρ δ hδ hk hb).1
  have hp:0<flatZ ρ:=by linarith
  exact pos_of_mul_pos_right hp (k_pos ρ).le

theorem hell_flat_tv_integral_bound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)
    (δ:ℝ)(hδ:0≤δ)(hk:Integrable (hellProfile ρ) ν)(hb:(∫ z,hellProfile ρ z)≤δ):
    roundingD ρ≤Real.sqrt ((6)*flatZ ρ*δ)+(12)*δ:=by
  let E:=flatSet ρ
  let x:=scaledB ρ
  let k:=coeffK ρ
  let e(z:Phase m):ℝ:=|x z-1|
  have hE:=flatSet_measurable ρ
  have hfinite:=flatSet_finite ρ hρ
  have hk0:0<k:=k_pos ρ
  have hX:=scaledB_integrable ρ hρ
  have hX2:=scaledB_memLp ρ
  have hL0:0≤flatL ρ:=ENNReal.toReal_nonneg
  have hEprob : IsFiniteMeasure (Measure.restrict ν E):=
    ⟨by simpa [E,Measure.restrict_apply MeasurableSet.univ] using lt_top_iff_ne_top.mpr hfinite⟩
  letI := hEprob
  have hE2:MemLp e 2 (Measure.restrict ν E):=by
    have hconst : MemLp (fun _:Phase m=>(1:ℝ)) 2 (Measure.restrict ν E):=memLp_const 1
    have h:MemLp (fun z=>x z-1) 2 (Measure.restrict ν E):=(hX2.mono_measure Measure.restrict_le_self).sub hconst
    simpa [e,Real.norm_eq_abs] using h.norm
  have hEin := hE2.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hEsq:Integrable (fun z=>(e z)^2) (Measure.restrict ν E):=by
    simpa [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hE2.aestronglyMeasurable).mp hE2
  have hC :=set_integral_sq_le E hE hE2 hfinite
  have hIn: k*(∫ z in E,(e z)^2)≤(6:ℝ)*δ:=by
    have hpt: ∀ᵐ z ∂(Measure.restrict ν E),k*(e z)^2≤(6)*hellProfile ρ z:=by
      filter_upwards [ae_restrict_mem hE] with z hz
      have h:=hell_flat (scaledB_nonneg ρ hρ z)
      simp only [flatten,show 1/2≤scaledB ρ z from hz,ite_true] at h
      unfold e x
      rw [sq_abs]
      have hh:=mul_le_mul_of_nonneg_left h hk0.le
      simpa [hellProfile,k,mul_assoc,mul_left_comm,mul_comm] using hh
    have h :=integral_mono_ae (hEsq.const_mul k) (hk.integrableOn.const_mul (6)) hpt
    rw [integral_const_mul,integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hk (Eventually.of_forall (hellProfile_nonneg ρ hρ))).trans hb)
      (by norm_num))
  have hCI: k*(∫ z in E,e z)≤Real.sqrt ((6)*flatZ ρ*δ):=by
    have h0:0≤k*(∫ z in E,e z):=mul_nonneg hk0.le (integral_nonneg fun _=>abs_nonneg _)
    have hr:0≤(6:ℝ)*flatZ ρ*δ:=by unfold flatZ;positivity
    apply (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hr,mul_pow]
    have h1:=mul_le_mul_of_nonneg_left hC (sq_nonneg k)
    have h2:=mul_le_mul_of_nonneg_left hIn (mul_nonneg hk0.le hL0)
    change (_:ℝ)≤(6)*(k*flatL ρ)*δ
    change (∫ z in E,e z)^2≤flatL ρ*(∫ z in E,e z^2) at hC
    nlinarith
  have hOut: k*(∫ z in Eᶜ,x z)≤(12:ℝ)*δ:=by
    have hpt:∀ᵐ z ∂(Measure.restrict ν Eᶜ),k*x z≤(12)*hellProfile ρ z:=by
      filter_upwards [ae_restrict_mem hE.compl] with z hz
      have hh:scaledB ρ z<1/2:=lt_of_not_ge (show ¬1/2≤scaledB ρ z from hz)
      have h:=mul_le_mul_of_nonneg_left (hell_outside (scaledB_nonneg ρ hρ z) hh) hk0.le
      simpa [hellProfile,k,x,mul_assoc,mul_left_comm,mul_comm] using h
    have h:=integral_mono_ae (hX.integrableOn.const_mul k) (hk.integrableOn.const_mul (12)) hpt
    rw [integral_const_mul,integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hk (Eventually.of_forall (hellProfile_nonneg ρ hρ))).trans hb)
      (by norm_num))
  have hd:roundingD ρ=k*((∫ z in E,e z)+(∫ z in Eᶜ,x z)):=by
    unfold roundingD
    have he : (fun z:Phase m=>|densityP ρ z-flatP ρ z/M m|)=fun z=>
        k*(E.indicator e z+Eᶜ.indicator x z):=by
      funext z
      have hpoint:densityP ρ z-flatP ρ z/M m=k*(x z-indR E z):=by
        unfold densityP flatP x k scaledB coeffK coeffC E
        field_simp [(purity_pos ρ).ne',M_ne_zero m]
        <;> ring
      rw [hpoint,abs_mul,abs_of_nonneg hk0.le]
      by_cases hz:z∈E
      · simp [E,e,indR,hz]
      · have hx0:0≤x z:=scaledB_nonneg ρ hρ z
        simp [E,indR,hz,abs_of_nonneg hx0]
    rw [he,integral_const_mul,integral_add]
    · rw [integral_indicator hE,integral_indicator hE.compl]
    · exact (integrable_indicator_iff hE).mpr hEin
    · exact (integrable_indicator_iff hE.compl).mpr hX.integrableOn
  rw [hd,mul_add]
  exact add_le_add hCI hOut

theorem eps_bound_hell (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hi:purity ρ≤ρ.weight i)
    (δ:ℝ)(hδ:0≤δ)(hk:Integrable (hellProfile ρ) ν)(hb:(∫ z,hellProfile ρ z)≤δ)
    (ht:1-δ≤purity ρ):
    epsRound ρ hρ i≤Real.sqrt ((6)*δ)+Real.sqrt 2*δ:=by
  have hA:=near_pure_error ρ i hi
  have hB:=hell_flat_l2_deviation ρ hρ δ hδ hk hb
  have hLp:‖mixedLp ρ-flatPLp ρ hρ‖^2=∫ z,(B ρ z-flatP ρ z)^2:=by
    apply real_lp_normSq_ae
    filter_upwards [Lp.coeFn_sub (mixedLp ρ) (flatPLp ρ hρ),
      mixedLp_ae ρ,(flatP_memLp ρ hρ).coeFn_toLp] with z hz hb hp
    change (mixedLp ρ-flatPLp ρ hρ:RealPhaseLp m) z=_
    rw [hz]
    change mixedLp ρ z-flatPLp ρ hρ z=_
    rw [hb,show flatPLp ρ hρ z=flatP ρ z from hp]
  have hN:‖mixedLp ρ-flatPLp ρ hρ‖≤Real.sqrt ((6)*δ):=by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hLp,Real.sq_sqrt (by positivity)]
    exact hB
  have htri:=norm_sub_le (pureLp ρ i) (flatPLp ρ hρ)
  have ht' : ‖pureLp ρ i-flatPLp ρ hρ‖≤
      ‖pureLp ρ i-mixedLp ρ‖+‖mixedLp ρ-flatPLp ρ hρ‖:=by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (pureLp ρ i-mixedLp ρ) (mixedLp ρ-flatPLp ρ hρ)
  have hη:=mul_le_mul_of_nonneg_left (show 1-purity ρ≤δ by linarith) (Real.sqrt_nonneg 2)
  unfold epsRound
  linarith


end
end F16
