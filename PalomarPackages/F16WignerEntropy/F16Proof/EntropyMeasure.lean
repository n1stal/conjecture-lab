module
public import F16Proof.MassTV
public import F16Proof.ScalarBounds
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
/-! Actual ordinary phase-space measure conversion and entropy rounding.
Infinite Shannon entropy is not totalized to zero. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))
local notation "μp" => (volume : Measure (Pos m))

def physicalRescale (m:ℕ):Phase m≃ᵐ Phase m :=
  let e := MeasurableEquiv.toLp 2 (Pos m×Pos m)
  let q : Pos m≃ᵐ Pos m :=(Homeomorph.smul (Units.mk0 (2:ℝ) (by norm_num))).toMeasurableEquiv
  let p : Pos m≃ᵐ Pos m :=(Homeomorph.smul (Units.mk0 (Real.pi⁻¹)
    (inv_ne_zero Real.pi_ne_zero))).toMeasurableEquiv
  e.symm.trans ((q.prodCongr p).trans e)

theorem physicalRescale_apply (r:Phase m):
    physicalRescale m r=phasePair ((2:ℝ) • r.fst) (Real.pi⁻¹ • r.snd):=rfl

theorem physicalRescale_map :
    Measure.map (physicalRescale m) ν=
      ENNReal.ofReal (Real.pi^m/M m) • ν :=by
  let f(q:Pos m):Pos m:=(2:ℝ) • q
  let g(p:Pos m):Pos m:=Real.pi⁻¹ • p
  have hf:Measurable f:=(continuous_id.const_smul (2:ℝ)).measurable
  have hg:Measurable g:=(continuous_id.const_smul (Real.pi⁻¹)).measurable
  let e : Pos m×Pos m≃ᵐ Phase m:=MeasurableEquiv.toLp 2 (Pos m×Pos m)
  have hmp : MeasurePreserving e (Measure.prod μp μp) ν :=
    WithLp.volume_preserving_toLp (Pos m) (Pos m)
  have hmi : MeasurePreserving e.symm ν (Measure.prod μp μp) :=hmp.symm e
  have hMap : (physicalRescale m : Phase m→Phase m)=e ∘ Prod.map f g ∘ e.symm:=rfl
  rw [hMap,←Measure.map_map (e.measurable) ((hf.prodMap hg).comp e.symm.measurable),
    ←Measure.map_map (hf.prodMap hg) e.symm.measurable,hmi.map_eq,
    ←Measure.map_prod_map μp μp hf hg]
  have h1:Measure.map f μp=ENNReal.ofReal ((M m)⁻¹) • μp:=by
    change Measure.map (fun x:Pos m=>(2:ℝ) • x) μp=_
    rw [Measure.map_addHaar_smul μp (by norm_num : (2:ℝ)≠0),
      finrank_euclideanSpace_fin,abs_of_nonneg (by positivity),M]
  have h2:Measure.map g μp=ENNReal.ofReal (Real.pi^m) • μp:=by
    change Measure.map (fun x:Pos m=>Real.pi⁻¹ • x) μp=_
    rw [Measure.map_addHaar_smul μp (inv_ne_zero Real.pi_ne_zero),
      finrank_euclideanSpace_fin, inv_pow,inv_inv,abs_of_nonneg (by positivity)]
  rw [h1,h2,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (M_pos m).le),Measure.map_smul _ e.measurable.aemeasurable,hmp.map_eq]
  congr 2
  ring

theorem physicalRescale_lintegral (f:Phase m→ℝ≥0∞):
    (∫⁻ r,f (physicalRescale m r))=
      ENNReal.ofReal (Real.pi^m/M m)*(∫⁻ z,f z) :=by
  rw [←lintegral_map_equiv f (physicalRescale m),physicalRescale_map,
    lintegral_smul_measure,smul_eq_mul]

def logDensityTerm (ρ:DensitySpectrum m)(z:Phase m):ℝ:=
  -B ρ z*Real.log (B ρ z)
def logDensityIntegral (ρ:DensitySpectrum m):ℝ≥0∞:=
  ∫⁻ z,ENNReal.ofReal (logDensityTerm ρ z)

theorem B_le_one (ρ:DensitySpectrum m)(z:Phase m):B ρ z≤1:=
  (le_abs_self _).trans (B_abs_bound ρ z)

theorem logDensity_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(z:Phase m):
    0≤logDensityTerm ρ z:=by
  rcases eq_or_lt_of_le (B_nonneg ρ hρ z) with hz|hz
  · simp [logDensityTerm,←hz]
  · unfold logDensityTerm
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hz.le (B_le_one ρ z))

theorem logDensity_measurable (ρ:DensitySpectrum m):Measurable (logDensityTerm ρ):=
  (B_measurable ρ).neg.mul (Real.measurable_log.comp (B_measurable ρ))

theorem shannon_rescaled (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    shannon ρ=ENNReal.ofReal (M m)⁻¹ * logDensityIntegral ρ+
      ENNReal.ofReal ((m:ℝ)*Real.log Real.pi) :=by
  let P:ℝ:=Real.pi^m
  let L:ℝ:=(m:ℝ)*Real.log Real.pi
  have hP:0<P:=by unfold P;positivity
  have hL:0≤L:=by unfold L; exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  have hlog : Real.log P⁻¹ = -L :=by
    unfold P L
    rw [Real.log_inv,Real.log_pow]
  have he (r:Phase m):
      -(physicalWigner ρ r)*Real.log (physicalWigner ρ r)=
      P⁻¹*(logDensityTerm ρ (physicalRescale m r)+L*B ρ (physicalRescale m r)):=by
    rw [Wigner_rescale,←physicalRescale_apply]
    let z:=physicalRescale m r
    change -(P⁻¹*B ρ z)*Real.log (P⁻¹*B ρ z)=
      P⁻¹*(-B ρ z*Real.log (B ρ z)+L*B ρ z)
    rcases eq_or_lt_of_le (B_nonneg ρ hρ z) with hz|hz
    · rw [←hz]
      simp
    · rw [Real.log_mul (inv_ne_zero hP.ne') hz.ne',hlog]
      ring
  unfold shannon
  simp_rw [he,ENNReal.ofReal_mul (inv_nonneg.mpr hP.le),
    ENNReal.ofReal_add (logDensity_nonneg ρ hρ _) (mul_nonneg hL (B_nonneg ρ hρ _)),
    ENNReal.ofReal_mul hL]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hh (z:Phase m):Measurable (fun r:Phase m=>
      ENNReal.ofReal (logDensityTerm ρ (physicalRescale m r))) :=
    ((logDensity_measurable ρ).comp (physicalRescale m).measurable).ennreal_ofReal
  rw [lintegral_add_left (hh 0),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1:=physicalRescale_lintegral (fun z=>ENNReal.ofReal (logDensityTerm ρ z))
  have h2:=physicalRescale_lintegral (fun z=>ENNReal.ofReal (B ρ z))
  rw [h1,h2,B_lmass ρ hρ]
  change ENNReal.ofReal P⁻¹*(ENNReal.ofReal (P/M m)*logDensityIntegral ρ+
      ENNReal.ofReal L*(ENNReal.ofReal (P/M m)*ENNReal.ofReal (M m)))=_
  have hA : ENNReal.ofReal P⁻¹*ENNReal.ofReal (P/M m)=ENNReal.ofReal (M m)⁻¹ :=by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hP.le)]
    congr 1;field_simp [hP.ne',M_ne_zero m]
  have hB : ENNReal.ofReal (P/M m)*ENNReal.ofReal (M m)=ENNReal.ofReal P:=by
    rw [←ENNReal.ofReal_mul (div_nonneg hP.le (M_pos m).le)]
    congr 1;field_simp [M_ne_zero m]
  rw [mul_add,←mul_assoc,hA,hB]
  have hC : ENNReal.ofReal P⁻¹*(ENNReal.ofReal L*ENNReal.ofReal P)=ENNReal.ofReal L:=by
    rw [←ENNReal.ofReal_mul hL,←ENNReal.ofReal_mul (inv_nonneg.mpr hP.le)]
    congr 1;field_simp [hP.ne']
  rw [hC]

theorem small_shannon (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (h:shannon ρ≤ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+δ)):
    Integrable (logDensityTerm ρ) ν ∧
      (M m)⁻¹*(∫ z,logDensityTerm ρ z)≤Real.log (M m)+δ:=by
  rw [shannon_rescaled ρ hρ] at h
  have hM : 0<M m:=M_pos m
  have hfin : logDensityIntegral ρ≠⊤:=by
    intro he
    rw [he] at h
    have hne:ENNReal.ofReal (M m)⁻¹≠0:=ENNReal.ofReal_pos.mpr (inv_pos.mpr hM) |>.ne'
    simp [hne] at h
  have hi : Integrable (logDensityTerm ρ) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (logDensity_measurable ρ).aestronglyMeasurable
      (Eventually.of_forall (logDensity_nonneg ρ hρ))).mp hfin
  refine ⟨hi,?_⟩
  rw [logDensityIntegral,←ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (logDensity_nonneg ρ hρ))] at h
  have hn:0≤∫ z,logDensityTerm ρ z:=integral_nonneg (logDensity_nonneg ρ hρ)
  have hL:0≤(m:ℝ)*Real.log Real.pi:=mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  have hR:0≤(m:ℝ)*Real.log (2*Real.pi)+δ:=
    add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))) hδ
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hM.le),
    ←ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hM.le) hn) hL] at h
  have hr:=ENNReal.ofReal_le_ofReal_iff hR |>.mp h
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero] at hr
  have hlog:Real.log (M m)=(m:ℝ)*Real.log 2:=by rw [M,Real.log_pow]
  rw [hlog]
  linarith

def coeffC (ρ:DensitySpectrum m):ℝ:=purity ρ/M m
def coeffK (ρ:DensitySpectrum m):ℝ:=purity ρ/M m^2
def scaledB (ρ:DensitySpectrum m)(z:Phase m):ℝ:=B ρ z/coeffC ρ
def klProfile (ρ:DensitySpectrum m)(z:Phase m):ℝ:=coeffK ρ*klTerm (scaledB ρ z)

theorem c_pos (ρ:DensitySpectrum m):0<coeffC ρ:=div_pos (purity_pos ρ) (M_pos m)
theorem k_pos (ρ:DensitySpectrum m):0<coeffK ρ:=div_pos (purity_pos ρ) (pow_pos (M_pos m) _)
theorem scaledB_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(z:Phase m):
    0≤scaledB ρ z:=div_nonneg (B_nonneg ρ hρ z) (c_pos ρ).le
theorem klProfile_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(z:Phase m):
    0≤klProfile ρ z:=mul_nonneg (k_pos ρ).le (kl_nonneg (scaledB_nonneg ρ hρ z))

theorem kl_profile_identity (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(z:Phase m):
    klProfile ρ z=densityQ ρ z-densityP ρ z+
      (M m)⁻¹*logDensityTerm ρ z+Real.log (coeffC ρ)*densityP ρ z:=by
  have ht:=purity_pos ρ
  have hm:=M_pos m
  rcases eq_or_lt_of_le (B_nonneg ρ hρ z) with hz|hz
  · simp [klProfile,klTerm,scaledB,←hz,densityQ,densityP,logDensityTerm]
  · unfold klProfile klTerm scaledB
    rw [Real.log_div hz.ne' (c_pos ρ).ne']
    unfold densityQ densityP logDensityTerm coeffC coeffK
    field_simp [ht.ne',hm.ne']
    <;> ring

theorem kl_rounding_budget (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(δ:ℝ)(hδ:0≤δ)
    (h:shannon ρ≤ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+δ)):
    Integrable (klProfile ρ) ν ∧
      (∫ z,klProfile ρ z)≤δ ∧ 1-δ≤purity ρ:=by
  obtain ⟨hh,hhbound⟩:=small_shannon ρ hρ δ hδ h
  have hP:Integrable (densityP ρ) ν:=(B_integrable ρ hρ).div_const _
  have hQ:Integrable (densityQ ρ) ν:=by
    have h2:Integrable (fun z=>(B ρ z)^2) ν:=by
      simpa [Real.norm_eq_abs,sq_abs] using
        (memLp_two_iff_integrable_sq_norm (B_memLp ρ).aestronglyMeasurable).mp (B_memLp ρ)
    exact h2.div_const _
  have hu:Integrable (fun z=> (M m)⁻¹*logDensityTerm ρ z) ν:=hh.const_mul _
  have hv:Integrable (fun z=> Real.log (coeffC ρ)*densityP ρ z) ν:=hP.const_mul _
  let F(z:Phase m):ℝ:=densityQ ρ z-densityP ρ z+(M m)⁻¹*logDensityTerm ρ z+
      Real.log (coeffC ρ)*densityP ρ z
  have hF:klProfile ρ=F:=funext (kl_profile_identity ρ hρ)
  have hsub:Integrable (fun z=>densityQ ρ z-densityP ρ z) ν:=hQ.sub hP
  have hsum:Integrable (fun z=>densityQ ρ z-densityP ρ z+(M m)⁻¹*logDensityTerm ρ z) ν:=hsub.add hu
  have hkint:Integrable (klProfile ρ) ν:=by
    rw [hF]
    exact hsum.add hv
  have hlog:Real.log (coeffC ρ)=Real.log (purity ρ)-Real.log (M m):=
    Real.log_div (purity_pos ρ).ne' (M_ne_zero m)
  have he: (∫ z,klProfile ρ z)=
      (M m)⁻¹*(∫ z,logDensityTerm ρ z)+(Real.log (purity ρ)-Real.log (M m)):=by
    rw [hF]
    unfold F
    rw [integral_add hsum hv,integral_add hsub hu,integral_sub hQ hP,
      integral_const_mul,integral_const_mul,densityQ_mass,densityP_mass ρ hρ,sub_self,zero_add,mul_one,hlog]
  have hnn:0≤∫ z,klProfile ρ z:=integral_nonneg (klProfile_nonneg ρ hρ)
  rw [he] at hnn
  have hln:=Real.log_le_sub_one_of_pos (purity_pos ρ)
  have hnlog:=Real.log_nonpos (purity_pos ρ).le (purity_le_one ρ)
  refine ⟨hkint,?_,?_⟩
  · rw [he];linarith
  · linarith

end
end F16
