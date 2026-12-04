module
public import F16Proof.EntropyMeasure
public import F16Proof.ProbabilityGeometry
public import F16Proof.FourierIndicator
public import F16Proof.ExactEndgame
@[expose] public section
/-! Physical KL rounding to a finite-measure flat density. This module
uses the kernel-checked scalar estimates, not an assumed flatness theorem. -/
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

def flatSet (ρ:DensitySpectrum m):Set (Phase m):={z|1/2≤scaledB ρ z}
def flatL (ρ:DensitySpectrum m):ℝ:=(ν (flatSet ρ)).toReal
def flatZ (ρ:DensitySpectrum m):ℝ:=coeffK ρ*flatL ρ
def flatP (ρ:DensitySpectrum m)(z:Phase m):ℝ:=coeffC ρ*indR (flatSet ρ) z
def flatU (ρ:DensitySpectrum m)(z:Phase m):ℝ:=(flatL ρ)⁻¹*indR (flatSet ρ) z
def flatQ (ρ:DensitySpectrum m)(z:Phase m):ℝ:=(Real.sqrt (flatL ρ))⁻¹*indR (flatSet ρ) z
def roundingD (ρ:DensitySpectrum m):ℝ:=∫ z,|densityP ρ z-flatP ρ z/M m|

theorem scaledB_measurable (ρ:DensitySpectrum m):Measurable (scaledB ρ):=
  (B_measurable ρ).div_const _
theorem scaledB_memLp (ρ:DensitySpectrum m):MemLp (scaledB ρ) 2 ν:=by
  change MemLp (fun z=>B ρ z/coeffC ρ) 2 ν
  have he:(fun z=>B ρ z/coeffC ρ)=(fun z=>(coeffC ρ)⁻¹*B ρ z):=by
    funext z;rw [div_eq_mul_inv,mul_comm]
  rw [he]
  exact (B_memLp ρ).const_mul _
theorem scaledB_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    Integrable (scaledB ρ) ν:=(B_integrable ρ hρ).div_const _
theorem scaledB_sq_integrable (ρ:DensitySpectrum m):
    Integrable (fun z=>(scaledB ρ z)^2) ν:=by
  simpa [Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm (scaledB_memLp ρ).aestronglyMeasurable).mp (scaledB_memLp ρ)
theorem scaledB_mass (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    (∫ z,scaledB ρ z)=(coeffK ρ)⁻¹:=by
  unfold scaledB
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,B_mass ρ hρ]
  unfold coeffK coeffC
  field_simp [(purity_pos ρ).ne',M_ne_zero m]
  <;> ring
theorem scaledB_sq_mass (ρ:DensitySpectrum m):
    (∫ z,(scaledB ρ z)^2)=(coeffK ρ)⁻¹:=by
  unfold scaledB
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const,B_normSq]
  unfold coeffK coeffC
  field_simp [(purity_pos ρ).ne',M_ne_zero m]
  <;> ring

theorem flatSet_measurable (ρ:DensitySpectrum m):MeasurableSet (flatSet ρ):=
  measurableSet_le measurable_const (scaledB_measurable ρ)

theorem flatSet_finite (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):ν (flatSet ρ)≠⊤:=by
  have he: (∫⁻ z,(flatSet ρ).indicator (fun _=>ENNReal.ofReal (1/2:ℝ)) z)≤
      ∫⁻ z,ENNReal.ofReal (scaledB ρ z):=by
    apply lintegral_mono
    intro z
    by_cases hz:z∈flatSet ρ
    · simpa [hz] using ENNReal.ofReal_le_ofReal (show 1/2≤scaledB ρ z from hz)
    · simp [hz]
  rw [lintegral_indicator (flatSet_measurable ρ),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at he
  intro he'
  rw [he'] at he
  simp at he
  have hfin: (∫⁻ z,ENNReal.ofReal (scaledB ρ z))≠⊤:=
    (lintegral_ofReal_ne_top_iff_integrable (scaledB_measurable ρ).aestronglyMeasurable
      (Eventually.of_forall (scaledB_nonneg ρ hρ))).mpr (scaledB_integrable ρ hρ)
  exact hfin he

theorem flatIndicator_eq (ρ:DensitySpectrum m)(z:Phase m):indR (flatSet ρ) z=flatten (scaledB ρ z):=by
  by_cases hz:z∈flatSet ρ
  · simp only [indR,Set.indicator_of_mem hz,flatten,show 1/2≤scaledB ρ z from hz,ite_true]
  · simp only [indR,Set.indicator_of_notMem hz,flatten,show ¬1/2≤scaledB ρ z from hz,ite_false]
theorem flatIndicator_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    MemLp (indR (flatSet ρ)) 2 ν:=
  memLp_indicator_const _ (flatSet_measurable ρ).nullMeasurableSet _ (Or.inr (flatSet_finite ρ hρ))
theorem flatIndicator_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    Integrable (indR (flatSet ρ)) ν:=
  (integrable_indicator_iff (flatSet_measurable ρ)).mpr
    (integrableOn_const (flatSet_finite ρ hρ))
theorem flatIndicator_mass (ρ:DensitySpectrum m):∫ z,indR (flatSet ρ) z=flatL ρ:=
  integral_indicator_one (flatSet_measurable ρ)
theorem indR_sq (S:Set (Phase m))(z:Phase m):(indR S z)^2=indR S z:=by
  by_cases hz:z∈S <;> simp [indR,hz]
theorem indR_nonneg (S:Set (Phase m))(z:Phase m):0 ≤ indR S z:=by
  by_cases hz:z∈S <;> simp [indR,hz]

theorem flatP_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):MemLp (flatP ρ) 2 ν:=
  (flatIndicator_memLp ρ hρ).const_mul _
theorem flatP_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):Integrable (flatP ρ) ν:=
  (flatIndicator_integrable ρ hρ).const_mul _

theorem flat_l2_deviation (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hk:Integrable (klProfile ρ) ν)
    (hb:(∫ z,klProfile ρ z)≤δ):
    (∫ z,(B ρ z-flatP ρ z)^2)≤(8/3:ℝ)*δ:=by
  have hC:=c_pos ρ
  have hK:=k_pos ρ
  have hi:Integrable (fun z=>(B ρ z-flatP ρ z)^2) ν:=by
    have hm:MemLp (fun z=>B ρ z-flatP ρ z) 2 ν:=(B_memLp ρ).sub (flatP_memLp ρ hρ)
    simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have point(z:Phase m):(B ρ z-flatP ρ z)^2≤(8/3)*purity ρ*klProfile ρ z:=by
    have h:=kl_flat (scaledB_nonneg ρ hρ z)
    have he:=mul_le_mul_of_nonneg_left h (sq_nonneg (coeffC ρ))
    rw [←flatIndicator_eq ρ z] at he
    unfold scaledB at he
    have hl:coeffC ρ^2*(B ρ z/coeffC ρ-indR (flatSet ρ) z)^2=
        (B ρ z-flatP ρ z)^2:=by
      unfold flatP
      field_simp [hC.ne']
    rw [hl] at he
    have hr:coeffC ρ^2*((8/3:ℝ)*klTerm (B ρ z/coeffC ρ))=
      (8/3)*purity ρ*klProfile ρ z:=by
      unfold klProfile scaledB coeffK coeffC
      field_simp [M_ne_zero m,(purity_pos ρ).ne']
      <;> ring
    rwa [hr] at he
  have h:=integral_mono hi (hk.const_mul ((8/3)*purity ρ)) point
  rw [integral_const_mul] at h
  have hK0:0≤∫ z,klProfile ρ z:=integral_nonneg (klProfile_nonneg ρ hρ)
  have h1:=mul_le_mul_of_nonneg_right (purity_le_one ρ) hK0
  nlinarith

theorem flat_Z_bounds (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hk:Integrable (klProfile ρ) ν)(hb:(∫ z,klProfile ρ z)≤δ):
    -(32/3:ℝ)*δ≤flatZ ρ-1 ∧ flatZ ρ-1≤(8/3:ℝ)*δ:=by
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
  have hp : ∀ z,-(8/3:ℝ)*klProfile ρ z≤f z ∧ f z≤(32/3:ℝ)*klProfile ρ z:=by
    intro z
    let x:=scaledB ρ z
    have hx:=scaledB_nonneg ρ hρ z
    have hkl:=kl_nonneg hx
    have h:=flat_mass_decomposition (x:=x)
    have hK:0<coeffK ρ:=k_pos ρ
    have hid:f z=coeffK ρ*(2*x-x^2-flatten x):=by simp [f,x,flatIndicator_eq]
    rw [hid,h]
    change -(8/3:ℝ)*(coeffK ρ*klTerm x)≤_ ∧ _≤(32/3:ℝ)*(coeffK ρ*klTerm x)
    by_cases hh:1/2≤x
    · simp only [hh,ite_true]
      have h' : (x-flatten x)^2≤(8/3)*klTerm x:=kl_flat hx
      simp only [flatten,hh,ite_true] at h'
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h' hK.le]
      · nlinarith [mul_nonneg hK.le (sq_nonneg (x-1)),mul_nonneg hK.le hkl]
    · simp only [hh,ite_false]
      have h' := kl_outside hx (lt_of_not_ge hh)
      constructor
      · have hh' : 0≤x*(2-x):=mul_nonneg hx (by linarith)
        nlinarith [mul_nonneg hK.le hh',mul_nonneg hK.le hkl]
      · have hh' : x*(2-x)≤2*x:=by nlinarith [sq_nonneg x]
        have h1:=mul_le_mul_of_nonneg_left h' hK.le
        have h2:=mul_le_mul_of_nonneg_left hh' hK.le
        nlinarith
  have h1:=integral_mono (hk.const_mul (-(8/3:ℝ))) hf (fun z=>(hp z).1)
  have h2:=integral_mono hf (hk.const_mul (32/3:ℝ)) (fun z=>(hp z).2)
  change (∫ z,-(8/3:ℝ)*klProfile ρ z)≤∫ z,f z at h1
  change (∫ z,f z)≤∫ z,(32/3:ℝ)*klProfile ρ z at h2
  rw [integral_const_mul,he] at h1
  rw [he,integral_const_mul] at h2
  constructor <;> linarith

theorem flatL_pos (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (hδb:δ≤1/960)(hk:Integrable (klProfile ρ) ν)(hb:(∫ z,klProfile ρ z)≤δ):
    0<flatL ρ:=by
  have h:= (flat_Z_bounds ρ hρ δ hδ hk hb).1
  have hp:0<flatZ ρ:=by linarith
  exact pos_of_mul_pos_right hp (k_pos ρ).le

theorem flat_tv_integral_bound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)
    (δ:ℝ)(hδ:0≤δ)(hk:Integrable (klProfile ρ) ν)(hb:(∫ z,klProfile ρ z)≤δ):
    roundingD ρ≤Real.sqrt ((8/3)*flatZ ρ*δ)+(16/3)*δ:=by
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
  have hIn: k*(∫ z in E,(e z)^2)≤(8/3:ℝ)*δ:=by
    have hpt: ∀ᵐ z ∂(Measure.restrict ν E),k*(e z)^2≤(8/3)*klProfile ρ z:=by
      filter_upwards [ae_restrict_mem hE] with z hz
      have h:=kl_flat (scaledB_nonneg ρ hρ z)
      simp only [flatten,show 1/2≤scaledB ρ z from hz,ite_true] at h
      unfold e x
      rw [sq_abs]
      have hh:=mul_le_mul_of_nonneg_left h hk0.le
      simpa [klProfile,k,mul_assoc,mul_left_comm,mul_comm] using hh
    have h :=integral_mono_ae (hEsq.const_mul k) (hk.integrableOn.const_mul (8/3)) hpt
    rw [integral_const_mul,integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hk (Eventually.of_forall (klProfile_nonneg ρ hρ))).trans hb)
      (by norm_num))
  have hCI: k*(∫ z in E,e z)≤Real.sqrt ((8/3)*flatZ ρ*δ):=by
    have h0:0≤k*(∫ z in E,e z):=mul_nonneg hk0.le (integral_nonneg fun _=>abs_nonneg _)
    have hr:0≤(8/3:ℝ)*flatZ ρ*δ:=by unfold flatZ;positivity
    apply (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hr,mul_pow]
    have h1:=mul_le_mul_of_nonneg_left hC (sq_nonneg k)
    have h2:=mul_le_mul_of_nonneg_left hIn (mul_nonneg hk0.le hL0)
    change (_:ℝ)≤(8/3)*(k*flatL ρ)*δ
    change (∫ z in E,e z)^2≤flatL ρ*(∫ z in E,e z^2) at hC
    nlinarith
  have hOut: k*(∫ z in Eᶜ,x z)≤(16/3:ℝ)*δ:=by
    have hpt:∀ᵐ z ∂(Measure.restrict ν Eᶜ),k*x z≤(16/3)*klProfile ρ z:=by
      filter_upwards [ae_restrict_mem hE.compl] with z hz
      have hh:scaledB ρ z<1/2:=lt_of_not_ge (show ¬1/2≤scaledB ρ z from hz)
      have h:=mul_le_mul_of_nonneg_left (kl_outside (scaledB_nonneg ρ hρ z) hh) hk0.le
      simpa [klProfile,k,x,mul_assoc,mul_left_comm,mul_comm] using h
    have h:=integral_mono_ae (hX.integrableOn.const_mul k) (hk.integrableOn.const_mul (16/3)) hpt
    rw [integral_const_mul,integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hk (Eventually.of_forall (klProfile_nonneg ρ hρ))).trans hb)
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

end
end F16
