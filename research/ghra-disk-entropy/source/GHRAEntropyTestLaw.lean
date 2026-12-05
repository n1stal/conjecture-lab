module
public import GHRAEntropyTestIntegral
public import GHRAEntropyAmbient

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Complex Real
open scoped BigOperators Classical ENNReal Topology
variable {K : Set ℂ}

private theorem entropySigma_singleton_stereo {r β:ℝ} (hr:0<r) (hβ:0≤β)
    (hc:entropyCircle r⊆K)(y:K)(hy:‖(y:ℂ)‖=r)(t:ℝ) :
    entropySigma hc y hy β {entropyStereoInto hc y hy t}=0 := by
  unfold entropySigma
  rw [Measure.map_apply (entropyStereoInto_measurable hc y hy) (measurableSet_singleton _)]
  have he : (entropyStereoInto hc y hy) ⁻¹' {entropyStereoInto hc y hy t} = {t} := by
    ext s
    simp only [mem_preimage,mem_singleton_iff]
    exact ⟨fun hs=>entropyStereoInto_injective hr hc y hy hs,fun hs=>congrArg _ hs⟩
  rw [he,entropyRealMixture_singleton hβ]

private theorem entropySigma_log_formula {r β:ℝ} (hr:0<r) (hβ0:0≤β)(hβ1:β≤1)
    (hc:entropyCircle r⊆K)(y:K)(hy:‖(y:ℂ)‖=r)(t:ℝ) :
    Integrable (logKernel (entropyStereoInto hc y hy t)) (entropySigma hc y hy β) ∧
    (∫ z,logKernel (entropyStereoInto hc y hy t) z ∂entropySigma hc y hy β)=
      (1-β)*Real.log r+ ∫ u in Ioo β 1,entropyChordMean u t ∂volume := by
  let v:=entropyStereoInto hc y hy
  let μ:=entropyRealMixture β
  letI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [entropyRealMixture_mass hβ1]; exact ENNReal.ofReal_lt_top⟩
  have hAE : (fun s=> logKernel (v t) (v s))=ᵐ[μ]
      (fun s=>Real.log r+entropyStereoLog t s) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (entropyRealMixture_singleton hβ0 t)] with s hs
    have hne : t≠s := by simpa [eq_comm] using hs
    change Real.log (dist (v t) (v s))= _
    rw [entropyStereoInto_chord,←entropyStereo_chord,
      Real.log_mul hr.ne' (dist_ne_zero.mpr (fun he=>hne (entropyStereo_injective he)))]
    rfl
  have hchord : Integrable (entropyStereoLog t) μ :=
    (entropyCauchy_stereo_log_mean t).1.mono_measure (entropyRealMixture_le_zero hβ0)
  have hInt : Integrable (fun s=>logKernel (v t) (v s)) μ :=
    ((integrable_const (Real.log r)).add hchord).congr hAE.symm
  have hm : Measurable (logKernel (v t)) := Real.measurable_log.comp (continuous_const.dist continuous_id).measurable
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable (entropyStereoInto_measurable hc y hy).aemeasurable).2 hInt,?_⟩
  rw [entropySigma,integral_map (entropyStereoInto_measurable hc y hy).aemeasurable hm.aestronglyMeasurable]
  change (∫ s,logKernel (v t) (v s) ∂μ)=_
  rw [integral_congr_ae hAE,integral_add (integrable_const _) hchord,integral_const,
    measureReal_def,show μ univ=ENNReal.ofReal (1-β) from entropyRealMixture_mass hβ1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hβ1),smul_eq_mul]
  rw [show (∫ s,entropyStereoLog t s ∂μ)=_ from entropyChordMean_integral hβ0 t]

/-- True extended log potential on every non-pole boundary point equals its
finite scalar mixture formula. -/
theorem entropyTest_boundary_formula {r β:ℝ} (hK:IsCompact K)(hr:0<r)
    (hc:entropyCircle r⊆K)(y:K)(hy:‖(y:ℂ)‖=r)(hβ0:0<β)(hβ1:β<1)(t:ℝ) :
    extendedLogPotential (entropyTestMeasure hc y hy β) (entropyStereoInto hc y hy t)=
      ((Real.log r+(∫ u in Ioo β 1,entropyChordMean u t ∂volume)+
        β*(Real.log 2-(1/2:ℝ)*Real.log (1+t^2)) : ℝ):EReal) := by
  let v:=entropyStereoInto hc y hy
  let σ:=entropySigma hc y hy β
  let μ:=entropyTestMeasure hc y hy β
  have hμ : μ=σ+ENNReal.ofReal β • Measure.dirac y := rfl
  letI : IsProbabilityMeasure μ := entropyTestMeasure_probability hc y hy hβ0.le hβ1.le
  have hne : v t≠y := entropyStereoInto_ne hr hc y hy t
  have hzero : μ {v t}=0 := by
    rw [hμ,Measure.add_apply,entropySigma_singleton_stereo hr hβ0.le hc y hy t,
      Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hne,eq_comm]
  obtain ⟨hi,hformula⟩ := entropySigma_log_formula hr hβ0.le hβ1.le hc y hy t
  have hdir : Integrable (logKernel (v t)) (Measure.dirac y) := integrable_dirac (by finiteness)
  have hdir' : Integrable (logKernel (v t)) (ENNReal.ofReal β • Measure.dirac y) :=
    hdir.smul_measure ENNReal.ofReal_ne_top
  have hInt : Integrable (logKernel (v t)) μ := by rw [hμ,integrable_add_measure]; exact ⟨hi,hdir'⟩
  rw [extendedLogPotential_eq_logPotential hK ⟨y,y.property⟩ μ hzero hInt]
  unfold logPotential
  rw [hμ,integral_add_measure hi hdir',hformula,integral_smul_measure,
    ENNReal.toReal_ofReal hβ0.le,integral_dirac,smul_eq_mul]
  have hz : logKernel (v t) y = Real.log r+Real.log 2-(1/2:ℝ)*Real.log (1+t^2) := by
    unfold logKernel
    rw [entropyStereoInto_chord_y,Real.log_mul hr.ne' (div_ne_zero (by norm_num)
      (Real.sqrt_pos.2 (by positivity)).ne'),←entropyStereo_chord_one,entropyStereo_log_one]
    ring
  rw [hz]
  congr 1
  ring

private theorem entropyTest_pole_upper {r β:ℝ} (hK:IsCompact K)(hr:0<r)
    (hc:entropyCircle r⊆K)(y:K)(hy:‖(y:ℂ)‖=r)(hβ0:0<β)(hβ1:β<1)(M:ℝ) :
    extendedLogPotential (entropyTestMeasure hc y hy β) y ≤ (M:EReal) := by
  let σ:=entropySigma hc y hy β
  let μ:=entropyTestMeasure hc y hy β
  have hμ : μ=σ+ENNReal.ofReal β • Measure.dirac y := rfl
  letI : IsProbabilityMeasure μ := entropyTestMeasure_probability hc y hy hβ0.le hβ1.le
  have hσle : σ≤μ := by rw [hμ]; exact Measure.le_add_right le_rfl
  letI : IsFiniteMeasure σ := ⟨lt_of_le_of_lt (hσle _) (measure_lt_top μ _)⟩
  obtain ⟨B,hB,hlog,htrunc⟩:=exists_kernel_upper hK ⟨y,y.property⟩
  obtain ⟨R,hR⟩:=exists_nat_gt ((B-M)/β)
  have hR' := (div_lt_iff₀ hβ0).mp hR
  have hi := (integrable_truncKernel_row hK μ R y).mono_measure hσle
  have hdir : Integrable (truncKernel R y) (Measure.dirac y) := integrable_dirac (by finiteness)
  have hdir' := hdir.smul_measure (c:=ENNReal.ofReal β) ENNReal.ofReal_ne_top
  have ht : truncPotential μ R y≤M := by
    unfold truncPotential
    rw [hμ,integral_add_measure hi hdir',integral_smul_measure,ENNReal.toReal_ofReal hβ0.le,
      integral_dirac,smul_eq_mul,truncKernel_diag]
    have hb : (∫ z,truncKernel R y z ∂σ)≤∫ _z:K,B ∂σ :=
      integral_mono hi (integrable_const _) (fun z=>htrunc R y z)
    rw [integral_const,measureReal_def,show σ univ=ENNReal.ofReal (1-β) from
      entropySigma_mass hc y hy hβ1.le,ENNReal.toReal_ofReal (by linarith),smul_eq_mul] at hb
    nlinarith
  exact (extendedLogPotential_le_trunc μ R y).trans (EReal.coe_le_coe_iff.mpr ht)

/-- Removed-mixture comparison: the boundary potential is at most its center
value, and equal there throughout the supported stereo interval. -/
theorem entropyChordMean_boundary_compare {β:ℝ} (hβ0:0<β)(hβ1:β<1)(t:ℝ) :
    (∫ u in Ioo β 1,entropyChordMean u t ∂volume) + β*(Real.log 2-(1/2:ℝ)*Real.log (1+t^2))
      ≤ entropyConstant β ∧
    (|t|≤entropyArcSize β →
      (∫ u in Ioo β 1,entropyChordMean u t ∂volume) + β*(Real.log 2-(1/2:ℝ)*Real.log (1+t^2))
      = entropyConstant β) := by
  let q : ℝ := (1/2:ℝ)*Real.log (1+t^2)
  have hzero := entropyChordMean_split hβ0 hβ1 (0:ℝ)
  have ht := entropyChordMean_split hβ0 hβ1 t
  have hcenter : (∫ u in Ioo β 1,entropyChordMean u 0 ∂volume)+β*Real.log 2=entropyConstant β := by
    have hAE : (fun u=>entropyChordMean u 0)=ᵐ[volume.restrict (Ioo β 1)]
        (fun u=>Real.log 2+(Real.log (1-u)-Real.log (1+u))/2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact entropyChordMean_center (hβ0.trans hu.1) hu.2
    have hInt := entropyChordMean_integrable hβ0.le (0:ℝ)
    have hdiff : Integrable (fun u=>(Real.log (1-u)-Real.log (1+u))/2) (volume.restrict (Ioo β 1)) := by
      have h := hInt.congr hAE
      have hh := h.sub (integrable_const (Real.log 2))
      apply hh.congr
      filter_upwards with u
      simp only [Pi.sub_apply]; ring
    rw [integral_congr_ae hAE,integral_add (integrable_const _) hdiff,setIntegral_const,
      measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    linarith only [entropyConstant_eq_integral hβ0 hβ1]
  have hi0 : IntegrableOn (fun u=>entropyChordMean u 0) (Ioo 0 β) volume :=
    (entropyChordMean_integrable (by norm_num : (0:ℝ)≤0) 0).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hβ1.le) le_rfl)
  have hit : IntegrableOn (fun u=>entropyChordMean u t) (Ioo 0 β) volume :=
    (entropyChordMean_integrable (by norm_num : (0:ℝ)≤0) t).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hβ1.le) le_rfl)
  have hlo : (∫ u in Ioo 0 β,entropyChordMean u 0-q ∂volume) ≤
      ∫ u in Ioo 0 β,entropyChordMean u t ∂volume := by
    apply integral_mono_ae (hi0.sub (integrable_const q)) hit
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1:=hu.2.trans hβ1
    have he := entropyChordMean_diff hu.1 hu1 t
    change entropyChordMean u 0-q ≤ entropyChordMean u t
    dsimp [q]
    linarith [entropyArcMean_ge_center (entropyArcSize_pos hu.1 hu1) t]
  rw [integral_sub hi0 (integrable_const q),setIntegral_const,measureReal_def,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hβ0.le,smul_eq_mul] at hlo
  constructor
  · change (∫ u in Ioo β 1,entropyChordMean u t ∂volume)+β*(Real.log 2-q)≤entropyConstant β
    linarith only [hcenter,hzero,ht,hlo]
  · intro hs
    have he : (∫ u in Ioo 0 β,entropyChordMean u 0-q ∂volume)=
        ∫ u in Ioo 0 β,entropyChordMean u t ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu1 := hu.2.trans hβ1
      have hle := entropyArcSize_antitone hu.1 hu.2.le hβ1
      have hEq := entropyArcMean_eq_center (entropyArcSize_pos hu.1 hu1) (hs.trans hle)
      have hd := entropyChordMean_diff hu.1 hu1 t
      rw [hEq] at hd
      dsimp [q]
      linarith
    rw [integral_sub hi0 (integrable_const q),setIntegral_const,measureReal_def,
      Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hβ0.le,smul_eq_mul] at he
    change (∫ u in Ioo β 1,entropyChordMean u t ∂volume)+β*(Real.log 2-q)=entropyConstant β
    linarith only [hcenter,hzero,ht,he]

private theorem entropyRealMixture_on_arc {β:ℝ} (hβ0:0<β)(hβ1:β<1) :
    ∀ᵐ t ∂entropyRealMixture β, |t|≤entropyArcSize β := by
  have hmabs : Measurable (fun t:ℝ=>|t|) := by fun_prop
  rw [entropyRealMixture,ae_map_iff entropyMixMap_measurable.aemeasurable
    (measurableSet_le hmabs measurable_const)]
  change ∀ᵐ p ∂(volume.restrict (Ioo β 1)).prod angleMeasure,
    |entropyArcSize p.1*Real.cos p.2|≤entropyArcSize β
  have hmmap : Measurable (fun p:ℝ×ℝ=>|entropyArcSize p.1*Real.cos p.2|) := hmabs.comp entropyMixMap_measurable
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ×ℝ => |entropyArcSize p.1*Real.cos p.2|≤entropyArcSize β)
    (measurableSet_le hmmap measurable_const)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact Eventually.of_forall fun θ=>by
    have ha:=entropyArcSize_pos (hβ0.trans hu.1) hu.2
    rw [abs_mul,abs_of_pos ha]
    calc
      entropyArcSize u*|Real.cos θ|≤entropyArcSize u := by
        simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one θ) ha.le
      _≤entropyArcSize β := entropyArcSize_antitone hβ0 hu.1.le hu.2

/-- The exact beta-dependent positive test law on any compact containing its
whole radius-r boundary and contained in the radius-r disk. The underlying
weighted arcsine density is classical (Dubickas--Pritsker); the proof uses
its self-contained mixture and the true extended logarithmic potential. -/
theorem entropy_test_law (hK:IsCompact K) {r β:ℝ}(hr:0<r)
    (hc:entropyCircle r⊆K)(hd:K⊆entropyDisk r)(hβ0:0<β)(hβ1:β<1)
    (y:K)(hy:‖(y:ℂ)‖=r) : ∃ (σ:Measure K)(μ:ProbabilityMeasure K),
      σ Set.univ=ENNReal.ofReal (1-β) ∧
      (μ:Measure K)=σ+ENNReal.ofReal β • Measure.dirac y ∧
      (∀x:K, extendedLogPotential μ x≤((Real.log r+entropyConstant β:ℝ):EReal)) ∧
      ∀ᵐ x ∂σ,extendedLogPotential μ x=((Real.log r+entropyConstant β:ℝ):EReal) := by
  let σ:=entropySigma hc y hy β
  let ν:=entropyTestMeasure hc y hy β
  letI : IsProbabilityMeasure ν := entropyTestMeasure_probability hc y hy hβ0.le hβ1.le
  let μ:ProbabilityMeasure K := ⟨ν,inferInstance⟩
  refine ⟨σ,μ,entropySigma_mass hc y hy hβ1.le,rfl,?_,?_⟩
  have hboundary (x:K) (hx:‖(x:ℂ)‖=r) : extendedLogPotential ν x≤
      ((Real.log r+entropyConstant β:ℝ):EReal) := by
    by_cases hxy:x=y
    · subst x
      exact entropyTest_pole_upper hK hr hc y hy hβ0 hβ1 _
    · obtain ⟨t,ht⟩ := entropyStereoInto_surj hr hc y hy x hx hxy
      rw [←ht,entropyTest_boundary_formula hK hr hc y hy hβ0 hβ1 t]
      apply EReal.coe_le_coe_iff.mpr
      linarith only [(entropyChordMean_boundary_compare hβ0 hβ1 t).1]
  · intro x
    obtain ⟨z,hz,hmax⟩ := ambientExtendedPotential_boundary_max hK ν hr
    let w:K:=⟨z,hc ((mem_entropyCircle_iff).mpr hz)⟩
    change extendedLogPotential ν x≤_
    calc
      _ = ambientExtendedPotential ν (x:ℂ) := rfl
      _ ≤ ambientExtendedPotential ν z := hmax _ ((mem_entropyDisk_iff).mp (hd x.property))
      _ = extendedLogPotential ν w := rfl
      _ ≤ _ := hboundary w hz
  · change ∀ᵐ x ∂Measure.map (entropyStereoInto hc y hy) (entropyRealMixture β),
      extendedLogPotential ν x=((Real.log r+entropyConstant β:ℝ):EReal)
    rw [ae_map_iff (entropyStereoInto_measurable hc y hy).aemeasurable
      (measurableSet_eq_fun (extendedLogPotential_measurable ν) measurable_const)]
    filter_upwards [entropyRealMixture_on_arc hβ0 hβ1] with t ht
    rw [entropyTest_boundary_formula hK hr hc y hy hβ0 hβ1,
      add_assoc,(entropyChordMean_boundary_compare hβ0 hβ1 t).2 ht]

#print axioms entropy_test_law
end GHRAOne
