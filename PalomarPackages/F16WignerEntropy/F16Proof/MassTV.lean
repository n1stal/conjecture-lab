module
public import F16Proof.MixedSpectrum
@[expose] public section
/-! Actual probability normalization from outer interference and Tonelli.
No assumption of individual pure-Wigner L¹ integrability. -/
namespace F16
noncomputable section
open MeasureTheory Complex Filter Set
open scoped BigOperators ENNReal RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem phase_finrank (m:ℕ):Module.finrank ℝ (Phase m)=2*m := by
  rw [(WithLp.linearEquiv 2 ℝ (Pos m×Pos m)).finrank_eq,
    Module.finrank_prod,finrank_euclideanSpace_fin]
  omega

theorem M_pos (m:ℕ):0<M m:=by unfold M; positivity
theorem M_ne_zero (m:ℕ):M m≠0:=(M_pos m).ne'
theorem M_ge_two {m:ℕ}(hm:0<m):2≤M m:=by
  unfold M
  exact le_trans (by norm_num : (2:ℝ)≤2^1) (pow_le_pow_right₀ (by norm_num) hm)
theorem M_sq_finrank (m:ℕ):(2:ℝ)^Module.finrank ℝ (Phase m)=M m^2 := by
  rw [phase_finrank,Nat.mul_comm,pow_mul,M]

theorem lintegral_dilate_two (f:Phase m→ℝ≥0∞):
    (∫⁻ x, f ((2:ℝ) • x)) =
      ENNReal.ofReal ((M m^2)⁻¹) * ∫⁻ x, f x := by
  let e : Phase m ≃ᵐ Phase m := (Homeomorph.smul (Units.mk0 (2:ℝ) (by norm_num))).toMeasurableEquiv
  calc
    _ = ∫⁻ x,f x ∂Measure.map e ν := (lintegral_map_equiv f e).symm
    _ = _ := by
      change (∫⁻ x,f x ∂Measure.map (fun x:Phase m=>(2:ℝ) • x) ν)=_
      rw [Measure.map_addHaar_smul ν (by norm_num : (2:ℝ)≠0),lintegral_smul_measure,
        smul_eq_mul,M_sq_finrank,abs_of_nonneg (by positivity)]

theorem integral_dilate_two (f:Phase m→ℝ):
    (∫ x,f ((2:ℝ) • x))=(M m^2)⁻¹*(∫ x,f x) := by
  rw [Measure.integral_comp_smul_of_nonneg ν f 2 (hR:=by norm_num),M_sq_finrank,smul_eq_mul]

theorem cross_prob_mass (ρ:DensitySpectrum m)(i j:ℕ):
    ∫⁻ h,ENNReal.ofReal (‖amp (ρ.wave i) (ρ.wave j) h‖^2) =1 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (amp_measurable (ρ.wave_meas i) (ρ.wave_meas j)).aestronglyMeasurable).mp
      (amp_memLp (ρ.wave_meas i) (ρ.wave_meas j) (ρ.wave_mem i) (ρ.wave_mem j))
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>sq_nonneg _)]
  rw [amp_norm_sq (ρ.wave_meas i) (ρ.wave_meas j) (ρ.wave_mem i) (ρ.wave_mem j),
    ρ.wave_sq,ρ.wave_sq]
  norm_num

def pairWeight (ρ:DensitySpectrum m)(ij:ℕ×ℕ):ℝ:=ρ.weight ij.1*ρ.weight ij.2
def pairDensity (ρ:DensitySpectrum m)(ij:ℕ×ℕ)(h:Phase m):ℝ :=
  ‖amp (ρ.wave ij.1) (ρ.wave ij.2) h‖^2

theorem pairWeight_nonneg (ρ:DensitySpectrum m)(ij:ℕ×ℕ):0≤pairWeight ρ ij :=
  mul_nonneg (ρ.weight_nonneg _) (ρ.weight_nonneg _)

theorem pairWeight_summable (ρ:DensitySpectrum m):Summable (pairWeight ρ) := by
  exact ρ.weight_sum.summable.mul_of_nonneg ρ.weight_sum.summable
    ρ.weight_nonneg ρ.weight_nonneg

theorem pairWeight_total (ρ:DensitySpectrum m):∑' ij,pairWeight ρ ij=1 := by
  rw [(pairWeight_summable ρ).tsum_prod]
  simp_rw [pairWeight,tsum_mul_left,ρ.weight_sum.tsum_eq,mul_one]
  exact ρ.weight_sum.tsum_eq

theorem pairDensity_bound (ρ:DensitySpectrum m)(ij:ℕ×ℕ)(h:Phase m):
    pairDensity ρ ij h≤1 := by
  have hb := amp_bound (ρ.wave_mem ij.1) (ρ.wave_mem ij.2) h
  rw [ρ.wave_sq,ρ.wave_sq,Real.sqrt_one,one_mul] at hb
  unfold pairDensity
  nlinarith [norm_nonneg (amp (ρ.wave ij.1) (ρ.wave ij.2) h)]

theorem pairTerm_summable (ρ:DensitySpectrum m)(h:Phase m):
    Summable (fun ij=>pairWeight ρ ij*pairDensity ρ ij h) :=by
  refine Summable.of_nonneg_of_le ?_ ?_ (pairWeight_summable ρ)
  · intro ij
    exact mul_nonneg (pairWeight_nonneg ρ ij) (sq_nonneg _)
  · intro ij
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pairDensity_bound ρ ij h) (pairWeight_nonneg ρ ij)

theorem mixture_at_mean (ρ:DensitySpectrum m)(h:Phase m):
    convolution (B ρ) (B ρ) ((2:ℝ) • h)=∑' ij,pairWeight ρ ij*pairDensity ρ ij h := by
  rw [mixed_outer_density,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,
    (pairTerm_summable ρ h).tsum_prod]
  rfl

theorem mean_lmass (ρ:DensitySpectrum m):
    ∫⁻ h,ENNReal.ofReal (convolution (B ρ) (B ρ) ((2:ℝ) • h))=1 := by
  have he : (fun h=>ENNReal.ofReal (convolution (B ρ) (B ρ) ((2:ℝ) • h)))=
      fun h=>∑' ij,ENNReal.ofReal (pairWeight ρ ij*pairDensity ρ ij h):=by
    funext h
    rw [mixture_at_mean]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun ij=>show 0≤pairWeight ρ ij*pairDensity ρ ij h from
        mul_nonneg (pairWeight_nonneg ρ ij) (sq_nonneg _)) (pairTerm_summable ρ h)
  rw [he,lintegral_tsum]
  · simp_rw [ENNReal.ofReal_mul (pairWeight_nonneg ρ _)]
    have he (ij:ℕ×ℕ) : (∫⁻ h,ENNReal.ofReal (pairWeight ρ ij)*
          ENNReal.ofReal (pairDensity ρ ij h))=ENNReal.ofReal (pairWeight ρ ij) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold pairDensity
      rw [cross_prob_mass,mul_one]
    simp_rw [he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (pairWeight_nonneg ρ) (pairWeight_summable ρ),
      pairWeight_total,ENNReal.ofReal_one]
  · intro ij
    have hD:Measurable (pairDensity ρ ij):=
      (amp_measurable (ρ.wave_meas ij.1) (ρ.wave_meas ij.2)).norm.pow_const 2
    exact (measurable_const.mul hD).ennreal_ofReal.aemeasurable

theorem phase_add_sub_lintegral (f:Phase m→ℝ≥0∞)(a:Phase m):
    (∫⁻ s,f (s-a))=∫⁻ s,f s := by
  let e : Phase m ≃ᵐ Phase m := (Homeomorph.addRight (-a)).toMeasurableEquiv
  have he : MeasurePreserving e ν ν := measurePreserving_add_right ν (-a)
  simpa [e,sub_eq_add_neg] using (he.lintegral_map_equiv f e).symm

theorem convolution_nonneg {a b:Phase m→ℝ} (ha:∀z,0≤a z)(hb:∀z,0≤b z)(s:Phase m):
    0≤convolution a b s :=
  integral_nonneg fun z=>mul_nonneg (ha z) (hb _)

theorem convolution_measurable {a b:Phase m→ℝ}(ha:Measurable a)(hb:Measurable b):
    Measurable (convolution a b) := by
  have hm : Measurable (fun sz:Phase m×Phase m=>a sz.2*b (sz.1-sz.2)) :=
    (ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Tonelli for nonnegative convolution, even before either L¹ hypothesis. -/
theorem convolution_lmass {a b:Phase m→ℝ} (ha:Measurable a)(hb:Measurable b)
    (hapos:∀z,0≤a z)(hbpos:∀z,0≤b z)
    (ha2:MemLp a 2 ν)(hb2:MemLp b 2 ν):
    (∫⁻ s,ENNReal.ofReal (convolution a b s))=
      (∫⁻ z,ENNReal.ofReal (a z))*(∫⁻ z,ENNReal.ofReal (b z)) := by
  have he (s:Phase m):ENNReal.ofReal (convolution a b s)=
      ∫⁻ z,ENNReal.ofReal (a z)*ENNReal.ofReal (b (s-z)) := by
    unfold convolution
    have hi : Integrable (fun z=>a z*b (s-z)) ν :=
      ha2.integrable_mul (hb2.comp_measurePreserving (phase_reflect_preserving s))
    calc
      _ = ∫⁻ z,ENNReal.ofReal (a z*b (s-z)) :=
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z=>mul_nonneg (hapos z) (hbpos _))
      _ = _ :=by
        apply lintegral_congr_ae
        exact Eventually.of_forall fun z=>ENNReal.ofReal_mul (hapos z)
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · have he' (z:Phase m) :
        (∫⁻ s,ENNReal.ofReal (a z)*ENNReal.ofReal (b (s-z))) =
          ENNReal.ofReal (a z)*(∫⁻ s,ENNReal.ofReal (b s)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact phase_add_sub_lintegral (fun s=>ENNReal.ofReal (b s)) z
    simp_rw [he']
    rw [lintegral_mul_const _ ha.ennreal_ofReal]
  · exact (ha.comp measurable_snd).ennreal_ofReal.mul
      ((hb.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal) |>.aemeasurable

theorem B_lmass (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    (∫⁻ z,ENNReal.ofReal (B ρ z))=ENNReal.ofReal (M m) := by
  have h := (lintegral_dilate_two (fun s=>ENNReal.ofReal (convolution (B ρ) (B ρ) s))).symm.trans
    (mean_lmass ρ)
  rw [convolution_lmass (B_measurable ρ) (B_measurable ρ)
      (B_nonneg ρ hρ) (B_nonneg ρ hρ) (B_memLp ρ) (B_memLp ρ)] at h
  let a : ℝ≥0∞ := ∫⁻ z,ENNReal.ofReal (B ρ z)
  change ENNReal.ofReal ((M m^2)⁻¹)*(a*a)=1 at h
  have hM:0<M m:=M_pos m
  have ha:a≠⊤:=by
    intro he
    simp [he,ENNReal.ofReal_pos.mpr (by positivity : 0<(M m^2)⁻¹) |>.ne'] at h
  have hreal:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at hreal
  have he:a.toReal*a.toReal=M m^2 := by
    field_simp [M_ne_zero] at hreal
    linarith
  have ht:a.toReal=M m := by
    apply (sq_eq_sq₀ ENNReal.toReal_nonneg hM.le).mp
    simpa [pow_two] using he
  rw [←ht,ENNReal.ofReal_toReal ha]

theorem B_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    Integrable (B ρ) ν :=
  (lintegral_ofReal_ne_top_iff_integrable (B_measurable ρ).aestronglyMeasurable
    (Eventually.of_forall (B_nonneg ρ hρ))).mp (by rw [B_lmass ρ hρ];exact ENNReal.ofReal_ne_top)

theorem B_mass (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    ∫ z,B ρ z=M m := by
  have h:=B_lmass ρ hρ
  rw [←ofReal_integral_eq_lintegral_ofReal (B_integrable ρ hρ)
    (Eventually.of_forall (B_nonneg ρ hρ))] at h
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (B_nonneg ρ hρ))
    (M_pos m).le |>.mp h

def densityP (ρ:DensitySpectrum m)(z:Phase m):ℝ:=B ρ z/M m
def densityQ (ρ:DensitySpectrum m)(z:Phase m):ℝ:=(B ρ z)^2/purity ρ

theorem densityP_mass (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    ∫ z,densityP ρ z=1 := by
  unfold densityP
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,B_mass ρ hρ,mul_inv_cancel₀ (M_ne_zero m)]

theorem densityQ_mass (ρ:DensitySpectrum m):
    ∫ z,densityQ ρ z=1 := by
  unfold densityQ
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,B_normSq,mul_inv_cancel₀ (purity_pos ρ).ne']

theorem densityP_mean_identity (ρ:DensitySpectrum m)(h:Phase m):
    averageDensity (densityP ρ) h=∑' ij,pairWeight ρ ij*pairDensity ρ ij h := by
  rw [←mixture_at_mean]
  unfold averageDensity convolution densityP
  simp_rw [show ∀ z:Phase m, B ρ z/M m*(B ρ ((2:ℝ) • h-z)/M m)=
    (M m^2)⁻¹*(B ρ z*B ρ ((2:ℝ) • h-z)) by
      intro z;ring]
  rw [integral_const_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (M_ne_zero m)),one_mul]
end
end F16
