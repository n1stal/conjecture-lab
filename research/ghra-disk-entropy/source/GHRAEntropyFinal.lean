module
public import GHRAEntropyEquilibrium
public import GHRAEntropyFrostman
public import GHRAEntropyTestLaw
public import GHRAAllFinal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace GHRAOne
variable {K : Set ℂ}

/-- Restriction to the actual closed nonnegative-potential set,
normalized by its positive mass. The original law can be atomic and
have infinite negative energy. The restricted law has finite energy. -/
private theorem normalized_good_law (hK : IsCompact K) (hne : K.Nonempty)
    (μ : ProbabilityMeasure K)
    (ha : 0 < (μ:Measure K).real (nonnegativeSet μ)) :
    ∃ lam : ProbabilityMeasure K,
      (lam:Measure K) (nonnegativeSet μ) = 1 ∧
      NullSingletonClass (lam:Measure K) ∧
      Integrable (fun xy:K×K => logKernel xy.1 xy.2)
        ((lam:Measure K).prod (lam:Measure K)) ∧
      (μ:Measure K).restrict (nonnegativeSet μ) =
        ENNReal.ofReal ((μ:Measure K).real (nonnegativeSet μ)) • (lam:Measure K) := by
  let m : Measure K := μ
  let G : Set K := nonnegativeSet m
  have hG : MeasurableSet G := nonnegativeSet_measurable m
  have hGne : m G ≠ 0 := by
    intro h
    have hh : m.real G=0 := by simp [measureReal_def,h]
    change 0<m.real G at ha
    linarith
  let lamm : Measure K := (m G)⁻¹ • m.restrict G
  have hp : IsProbabilityMeasure lamm := by
    constructor
    unfold lamm
    rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hGne (measure_ne_top _ _)
  letI : IsProbabilityMeasure lamm := hp
  let lam : ProbabilityMeasure K := ⟨lamm,hp⟩
  have hlamG : lamm G=1 := by
    unfold lamm
    rw [Measure.smul_apply,Measure.restrict_apply_self,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hGne (measure_ne_top _ _)
  have hlamae : ∀ᵐ x ∂lamm,x∈G := (mem_ae_iff_prob_eq_one hG).mpr hlamG
  have hlamnull : NullSingletonClass lamm := by
    constructor
    intro x
    unfold lamm
    rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx:x∈G
    · have h := (nonnegative_extended_row hK hne m hx).1
      have he : ({x}:Set K) ∩ G = {x} := by
        ext y
        simp only [Set.mem_inter_iff,Set.mem_singleton_iff]
        exact ⟨fun t=>t.1,fun t=>⟨t,t.symm ▸ hx⟩⟩
      rw [he,h,smul_zero]
    · have he : ({x}:Set K) ∩ G = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro y hy
        have hyx : y=x := hy.1
        exact hx (hyx ▸ hy.2)
      rw [he,measure_empty,smul_zero]
  obtain ⟨B,hB,hlog,_⟩ := exists_kernel_upper hK hne
  have hrows : ∀ᵐ x∂lamm, Integrable (logKernel x) lamm ∧
      (∫ y, |logKernel x y| ∂lamm) ≤ (m.real G)⁻¹*(2*B) := by
    filter_upwards [hlamae] with x hx
    obtain ⟨_,hi,_⟩:=nonnegative_extended_row hK hne m hx
    refine ⟨?_,?_⟩
    · unfold lamm
      exact hi.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hGne)
    · simp only [lamm,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,← measureReal_def]
      have h0 := integral_mono_measure (μ:=m.restrict G) (ν:=m)
        Measure.restrict_le_self (Eventually.of_forall fun y=>abs_nonneg (logKernel x y)) hi.abs
      have h1 := nonnegative_extended_row_abs_le hK hne m hx hB hlog
      exact mul_le_mul_of_nonneg_left (h0.trans h1) (inv_nonneg.mpr measureReal_nonneg)
  have hlamint := mixed_integrable_of_rows lamm lamm hrows
  have hscale : m.restrict G = ENNReal.ofReal (m.real G) • lamm := by
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top m G)]
    dsimp only [lamm]
    rw [smul_smul,ENNReal.mul_inv_cancel hGne (measure_ne_top _ _),one_smul]
  exact ⟨lam,hlamG,hlamnull,hlamint,hscale⟩

private theorem log_product_swap (μ ν : Measure K) [SFinite μ] [SFinite ν]
    (hi : Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (μ.prod ν)) :
    Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod μ) := by
  apply hi.swap.congr
  exact Eventually.of_forall (fun xy => by simp [Function.comp_def,logKernel_comm xy.2 xy.1])

/-- The main upper comparison. If the cutoff β₀ has log r+C(β₀)≤0,
then every genuine root law has at most 1−β₀ good mass. Choosing an
intermediate β' handles a law of all-good mass as well, without any
assumption that its bad conditional probability exists. -/
theorem entropy_good_mass_upper (hK : IsCompact K) (hne : K.Nonempty)
    {r β₀ : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hc : entropyCircle r⊆K) (hd : K⊆entropyDisk r)
    (hβ₀ : 0<β₀) (hβ₁ : β₀≤1) (hcut : Real.log r+entropyConstant β₀≤0)
    (μ : ProbabilityMeasure K) :
    (μ:Measure K).real (nonnegativeSet μ) ≤ 1-β₀ := by
  classical
  let m : Measure K := μ
  let G : Set K := nonnegativeSet m
  let α : ℝ := m.real G
  let β : ℝ := 1-α
  change α≤1-β₀
  by_contra! hbad
  have ha : 0<α := by linarith
  have ha1 : α≤1 := measureReal_le_one
  have hb0 : 0≤β := by dsimp only [β]; linarith
  have hbcut : β<β₀ := by dsimp only [β]; linarith
  let b : ℝ := (β+β₀)/2
  have hbb : β<b := by dsimp only [b]; linarith
  have hb0' : 0<b := hb0.trans_lt hbb
  have hb1' : b<1 := by dsimp only [b]; linarith
  have hbc : b<β₀ := by dsimp only [b]; linarith
  have hneg : Real.log r+entropyConstant b<0 := by
    have h := entropyConstant_strictMono (show b ∈ Icc 0 1 from ⟨hb0'.le,hb1'.le⟩)
      (show β₀ ∈ Icc 0 1 from ⟨hβ₀.le,hβ₁⟩) hbc
    linarith
  obtain ⟨lam,hlamG,hlamnull,hlamint,hlamscale⟩ := normalized_good_law hK hne μ ha
  letI : NullSingletonClass (lam:Measure K) := hlamnull
  have hGclosed : IsClosed G := nonnegativeSet_closed hK m
  obtain ⟨ω,I,hωG,hωnull,hωint,hIeq,hωEq,hvariation⟩ :=
    exists_closed_equilibrium hK hne G hGclosed lam hlamG hlamnull hlamint
  let ν : Measure K := ω
  letI : IsProbabilityMeasure ν := inferInstance
  letI : NullSingletonClass ν := hωnull
  have hKd (x:K) : ‖(x:ℂ)‖≤1 := (mem_entropyDisk_iff.mp (hd x.property)).trans hr₁
  have hI : I≤Real.log 2 := by
    rw [hIeq]
    exact logEnergy_le_log_two ν hKd hωint
  have hglob := equilibrium_potential_global_lower hK hne hKd ν I hI hωEq
  have hlow (x:K) : (I:EReal)≤extendedLogPotential ν x := by
    rw [← ambientExtendedPotential_coe]
    exact hglob (x:ℂ) (hKd x)
  have hfinite (x:K) := finite_extended_row hK hne ν (hlow x)
  have hlowReal (x:K) : I≤logPotential ν x := by
    have h:=hlow x
    rw [(hfinite x).2.2] at h
    exact EReal.coe_le_coe_iff.mp h
  obtain ⟨y,hy,hmax⟩ := ambientExtendedPotential_boundary_max hK ν hr
  let yK : K := ⟨y,hc (mem_entropyCircle_iff.mpr hy)⟩
  let M : ℝ := logPotential ν yK
  have hIM : I≤M := hlowReal yK
  have hmaxReal (x:K) : logPotential ν x≤M := by
    have h:=hmax (x:ℂ) (mem_entropyDisk_iff.mp (hd x.property))
    change ambientExtendedPotential ν (x:ℂ) ≤ ambientExtendedPotential ν (yK:ℂ) at h
    rw [ambientExtendedPotential_coe,ambientExtendedPotential_coe,
      (hfinite x).2.2,(hfinite yK).2.2] at h
    exact EReal.coe_le_coe_iff.mp h
  have hων : ∀ᵐ x∂ν, x∈G :=
    (mem_ae_iff_prob_eq_one hGclosed.measurableSet).mpr hωG
  have hcross1 : Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod m) :=
    mixed_integrable_of_potential_lower hK hne m ν
      (L:=0) (hων.mono (fun x hx => by
        change (0:EReal)≤extendedLogPotential m x at hx
        simpa only [EReal.coe_zero] using hx))
  have hcross2 : Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (m.prod ν) :=
    mixed_integrable_of_potential_lower hK hne ν m (L:=I) (Eventually.of_forall hlow)
  have hmean : 0≤(∫ x,logPotential m x ∂ν) := by
    apply integral_nonneg_of_ae
    filter_upwards [hων] with x hx
    have h : (0:EReal)≤extendedLogPotential m x := hx
    rw [(nonnegative_extended_row hK hne m hx).2.2,← EReal.coe_zero] at h
    exact EReal.coe_le_coe_iff.mp h
  have hswap : (∫ x,logPotential m x ∂ν)=(∫ x,logPotential ν x ∂m) := calc
    _ = mixedLogEnergy ν m := (mixedLogEnergy_eq_integral m ν hcross1).symm
    _ = mixedLogEnergy m ν := mixedLogEnergy_comm _ _
    _ = _ := mixedLogEnergy_eq_integral ν m hcross2
  have hmean' : 0≤∫ x,logPotential ν x ∂m := hswap ▸ hmean
  have hlamν : Integrable (fun xy:K×K=>logKernel xy.1 xy.2)
      ((lam:Measure K).prod ν) :=
    mixed_integrable_of_potential_lower hK hne ν (lam:Measure K)
      (L:=I) (Eventually.of_forall hlow)
  have hvar : (∫ x,logPotential ν x ∂(lam:Measure K))≤I := by
    have h:=hvariation lam hlamG hlamnull hlamint (log_product_swap _ _ hlamν)
    rw [mixedLogEnergy_comm, mixedLogEnergy_eq_integral ν (lam:Measure K) hlamν] at h
    exact h
  have hVint : Integrable (logPotential ν) m := hcross2.integral_prod_left
  have hsplit : (∫ x,logPotential ν x ∂m) =
      α*(∫ x,logPotential ν x ∂(lam:Measure K))+
        ∫ x,logPotential ν x ∂(m.restrict Gᶜ) := by
    calc
      _ = (∫ x,logPotential ν x ∂(m.restrict G)) +
          ∫ x,logPotential ν x ∂(m.restrict Gᶜ) := by
        rw [← integral_add_measure hVint.integrableOn hVint.integrableOn,
          Measure.restrict_add_restrict_compl hGclosed.measurableSet]
      _ = _ := by
        rw [hlamscale,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal ha.le]
  have hrest : (∫ x,logPotential ν x ∂(m.restrict Gᶜ)) ≤ β*M := by
    calc
      _ ≤ ∫ _ : K,M ∂(m.restrict Gᶜ) :=
        integral_mono hVint.integrableOn (integrable_const _) hmaxReal
      _ = β*M := by
        rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,
          measureReal_compl hGclosed.measurableSet,probReal_univ]
  have hupper : (∫ x,logPotential ν x ∂m) ≤ α*I+β*M := by
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left hvar ha.le) hrest
  have hfirst : α*I+β*M≤(1-b)*I+b*M := by
    have h := mul_nonneg (sub_nonneg.mpr hbb.le) (sub_nonneg.mpr hIM)
    dsimp only [β] at h ⊢
    nlinarith only [h]
  -- Compare with the explicit circle-and-outlier probability.
  obtain ⟨σ,π,hσmass,hπ,hπmax,hπeq⟩ :=
    entropy_test_law hK hr hc hd hb0' hb1' yK hy
  let p : Measure K := π
  let q : Measure K := ENNReal.ofReal b • Measure.dirac yK
  have hdecomp : p=σ+q := hπ
  have htestCross : Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (p.prod ν) :=
    mixed_integrable_of_potential_lower hK hne ν p (L:=I) (Eventually.of_forall hlow)
  have htestCross' := log_product_swap p ν htestCross
  have hVtest : Integrable (logPotential ν) p := htestCross.integral_prod_left
  have hσle : σ≤p := by
    rw [hdecomp]
    exact Measure.le_add_right le_rfl
  have hqle : q≤p := by
    rw [hdecomp]
    exact Measure.le_add_left le_rfl
  have hVσ : Integrable (logPotential ν) σ := hVtest.mono_measure hσle
  have hVq : Integrable (logPotential ν) q := hVtest.mono_measure hqle
  letI : IsFiniteMeasure σ := ⟨by rw [hσmass]; exact ENNReal.ofReal_lt_top⟩
  have hσlower : (1-b)*I≤∫ x,logPotential ν x ∂σ := by
    calc
      (1-b)*I = ∫ _ : K,I ∂σ := by
        rw [integral_const,smul_eq_mul,measureReal_def,hσmass,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hb1'.le)]
      _ ≤ _ := integral_mono (integrable_const _) hVσ hlowReal
  have htestLower : (1-b)*I+b*M≤∫ x,logPotential ν x ∂p := by
    rw [hdecomp,integral_add_measure hVσ hVq]
    have hq : (∫ x,logPotential ν x ∂q)=b*M := by
      simp only [q,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hb0'.le,
        integral_dirac,M]
    rw [hq]
    exact add_le_add hσlower le_rfl
  -- No ordinary potential at a positive atom is substituted into an
  -- extended singular value: the equilibrium has no atoms, so the
  -- mixed diagonal is null. Thus the real row identity holds ν-a.e.
  have hdiag : ∀ᵐ x∂ν, ∀ᵐ z∂p,x≠z := by
    apply (Measure.ae_ae_comm (p:=fun x z:K=>x≠z)
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
    exact Eventually.of_forall (fun z=>ν.ae_ne z)
  have htestUpperRows : ∀ᵐ x∂ν,logPotential p x≤Real.log r+entropyConstant b := by
    filter_upwards [hdiag,htestCross'.prod_right_ae] with x hx hi
    have hnull : p {x}=0 := by simpa [eq_comm] using (ae_iff.mp hx)
    have h := hπmax x
    change extendedLogPotential p x≤_ at h
    rw [extendedLogPotential_eq_logPotential hK hne p hnull hi] at h
    exact EReal.coe_le_coe_iff.mp h
  have htestUpper : (∫ x,logPotential p x ∂ν)≤Real.log r+entropyConstant b := by
    have h:=integral_mono_ae htestCross'.integral_prod_left
      (integrable_const (Real.log r+entropyConstant b)) htestUpperRows
    rw [integral_const,probReal_univ,one_smul] at h
    exact h
  have htestSwap : (∫ x,logPotential ν x ∂p)=(∫ x,logPotential p x ∂ν) := calc
    _ = mixedLogEnergy p ν := (mixedLogEnergy_eq_integral ν p htestCross).symm
    _ = mixedLogEnergy ν p := mixedLogEnergy_comm _ _
    _ = _ := mixedLogEnergy_eq_integral p ν htestCross'
  linarith only [hmean',hupper,hfirst,htestLower,htestUpper,htestSwap,hneg]

/-- The explicit probability gives at least its continuous arc mass as
actual nonnegative-potential mass, for every r>0 and every positive
interior pinned charge b whose total potential constant is nonnegative. -/
theorem entropy_test_good_mass (hK : IsCompact K)
    {r b : ℝ} (hr : 0<r)
    (hc : entropyCircle r⊆K) (hd : K⊆entropyDisk r)
    (hb0 : 0<b) (hb1 : b<1) (hgood : 0≤Real.log r+entropyConstant b) :
    ∃ μ : ProbabilityMeasure K, 1-b≤(μ:Measure K).real (nonnegativeSet μ) := by
  obtain ⟨y,hy⟩:=entropyCircle_nonempty hr.le
  let yK : K := ⟨y,hc hy⟩
  obtain ⟨σ,μ,hσ,hμ,_,hEq⟩ :=
    entropy_test_law hK hr hc hd hb0 hb1 yK (mem_entropyCircle_iff.mp hy)
  let G := nonnegativeSet (μ:Measure K)
  have hGae : ∀ᵐ x∂σ,x∈G := by
    filter_upwards [hEq] with x hx
    change 0≤extendedLogPotential (μ:Measure K) x
    rw [hx,← EReal.coe_zero]
    exact EReal.coe_le_coe_iff.mpr hgood
  have hcompl : σ Gᶜ=0 := ae_iff.mp hGae
  have hσG : σ G=σ univ := by
    have h := measure_add_measure_compl (μ:=σ) (nonnegativeSet_measurable (μ:Measure K))
    change σ G+σ Gᶜ=σ univ at h
    rw [hcompl,add_zero] at h
    exact h
  have hle : ENNReal.ofReal (1-b)≤(μ:Measure K) G := by
    rw [← hσ,← hσG,hμ]
    exact (Measure.le_add_right (μ:=σ) le_rfl) G
  refine ⟨μ,?_⟩
  have h := ENNReal.toReal_mono (measure_ne_top (μ:Measure K) G) hle
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hb1.le)] at h
  exact h

private theorem zero_radius_good_mass (hd:K⊆entropyDisk 0)
    (μ : ProbabilityMeasure K) : (μ:Measure K).real (nonnegativeSet μ)=0 := by
  have hsame (x y:K) : x=y := by
    apply Subtype.ext
    exact (subsingleton_closedBall (0:ℂ) (by norm_num : (0:ℝ)≤0))
      (hd x.property) (hd y.property)
  have hG : nonnegativeSet (μ:Measure K)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    have hR : truncPotential (μ:Measure K) 1 x = -1 := by
      unfold truncPotential
      have h := integral_congr_ae (μ:=(μ:Measure K))
        (Eventually.of_forall (fun y => show truncKernel 1 x y = (-1:ℝ) by
          rw [hsame x y,truncKernel_diag]
          norm_num))
      rw [h,integral_const,probReal_univ,one_smul]
    have hn := (show (0:EReal)≤extendedLogPotential (μ:Measure K) x from hx).trans
      (extendedLogPotential_le_trunc (μ:Measure K) 1 x)
    rw [hR,← EReal.coe_zero] at hn
    have hh := EReal.coe_le_coe_iff.mp hn
    norm_num at hh
  simp [hG]

/-- Exact all-degree entropy limit on every nonempty compact set
containing a circle and contained in its closed disk.  This covers all
nonnegative radii, including the singleton disk and both transition
radii, and in particular the original deterministic thesis Q2. -/
theorem entropy_sandwich_component_ratio (hK : IsCompact K) (hne : K.Nonempty)
    {r:ℝ} (hr:0≤r) (hc:entropyCircle r⊆K) (hd:K⊆entropyDisk r) :
    Tendsto (fun n:ℕ => (maxComponentCount K n:ℝ)/(n:ℝ)) atTop
      (𝓝 (diskEntropyFraction r)) := by
  obtain ⟨μ,hlim,_,hmax⟩ := all_compact_component_variational hK hne
  let v : ℝ := (μ:Measure K).real (nonnegativeSet μ)
  have hv0 : 0≤v := measureReal_nonneg
  have hv1 : v≤1 := measureReal_le_one
  have hv : v=diskEntropyFraction r := by
    by_cases h0:r=0
    · subst r
      rw [diskEntropyFraction_small (by norm_num : (0:ℝ)≤1/2)]
      exact zero_radius_good_mass hd μ
    have hr0 : 0<r := lt_of_le_of_ne hr (Ne.symm h0)
    by_cases hs:r≤1/2
    · rw [diskEntropyFraction_small hs]
      have hlog : Real.log r≤ -Real.log 2 := by
        have h:=Real.log_le_log hr0 hs
        rwa [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),
          Real.log_one,zero_sub] at h
      have hcut : Real.log r+entropyConstant 1≤0 := by rw [entropyConstant_one]; linarith
      have hu := entropy_good_mass_upper hK hne hr0 (by linarith) hc hd
        (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤1) hcut μ
      change v≤1-1 at hu
      linarith
    by_cases hl:1≤r
    · rw [diskEntropyFraction_large hl]
      apply le_antisymm hv1
      by_contra! hh
      let b:ℝ := (1-v)/2
      have hb0:0<b := by dsimp [b]; linarith
      have hb1:b<1 := by dsimp [b]; linarith
      have hp := entropyConstant_pos hb0 hb1.le
      obtain ⟨π,hπ⟩ := entropy_test_good_mass hK hr0 hc hd hb0 hb1
        (by linarith [Real.log_nonneg hl])
      have h := hπ.trans (hmax π)
      change 1-b≤v at h
      dsimp only [b] at h
      linarith
    · obtain ⟨b,hb0,hb1,heq,hfrac⟩ :=
        diskEntropyFraction_interior (lt_of_not_ge hs) (lt_of_not_ge hl)
      rw [hfrac]
      apply le_antisymm
      · exact entropy_good_mass_upper hK hne hr0 (le_of_not_ge hl) hc hd hb0 hb1.le heq.le μ
      · obtain ⟨π,hπ⟩ := entropy_test_good_mass hK hr0 hc hd hb0 hb1 heq.ge
        exact hπ.trans (hmax π)
  change Tendsto _ atTop (𝓝 v) at hlim
  rw [← hv]
  exact hlim

theorem disk_entropy_component_ratio {r:ℝ} (hr:0≤r) :
    Tendsto (fun n:ℕ=>(maxComponentCount (entropyDisk r) n:ℝ)/(n:ℝ)) atTop
      (𝓝 (diskEntropyFraction r)) :=
  entropy_sandwich_component_ratio (entropyDisk_compact r) (entropyDisk_nonempty hr)
    hr (entropyCircle_subset_disk r) (Subset.rfl)

/-- Exact entropy equation on every radius in the original open
interval, with unique interior solution ensured by strict monotonicity. -/
theorem disk_entropy_interior {r:ℝ} (hr0:1/2<r) (hr1:r<1) :
    ∃! b:ℝ, 0<b ∧ b<1 ∧ Real.log r+entropyConstant b=0 ∧
      Tendsto (fun n:ℕ=>(maxComponentCount (entropyDisk r) n:ℝ)/(n:ℝ)) atTop
        (𝓝 (1-b)) := by
  obtain ⟨b,hb0,hb1,heq,hfrac⟩ := diskEntropyFraction_interior hr0 hr1
  refine ⟨b,⟨hb0,hb1,heq,?_⟩,?_⟩
  · simpa only [hfrac] using disk_entropy_component_ratio (by linarith : 0≤r)
  · intro b' h
    have hC : entropyConstant b'=entropyConstant b := by linarith [h.2.2.1,heq]
    exact entropyConstant_strictMono.injOn ⟨h.1.le,h.2.1.le⟩ ⟨hb0.le,hb1.le⟩ hC

/-- A genuine thick annulus of inner radius r/2, not just the circle. -/
def entropyAnnulus (r:ℝ) : Set ℂ := {z:ℂ | r/2≤‖z‖} ∩ entropyDisk r

theorem entropy_annulus_compact (r:ℝ) : IsCompact (entropyAnnulus r) :=
  (entropyDisk_compact r).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter Metric.isClosed_closedBall) inter_subset_right

theorem entropy_circle_subset_annulus {r:ℝ} (hr:0≤r) :
    entropyCircle r⊆entropyAnnulus r := by
  intro z hz
  have h:=mem_entropyCircle_iff.mp hz
  exact ⟨show r/2≤‖z‖ by linarith,entropyCircle_subset_disk r hz⟩

/-- Thesis Q3 has a negative answer even at a strictly intermediate
component fraction, not at the trivial saturation values zero and one. -/
theorem entropy_annulus_disk_proper_equal {r:ℝ} (hr0:1/2<r) (hr1:r<1) :
    IsCompact (entropyAnnulus r) ∧ (entropyAnnulus r).Nonempty ∧
      IsCompact (entropyDisk r) ∧ (entropyDisk r).Nonempty ∧
      entropyAnnulus r ⊂ entropyDisk r ∧
      0<diskEntropyFraction r ∧ diskEntropyFraction r<1 ∧
      Tendsto (fun n:ℕ=>(maxComponentCount (entropyAnnulus r) n:ℝ)/(n:ℝ)) atTop
        (𝓝 (diskEntropyFraction r)) ∧
      Tendsto (fun n:ℕ=>(maxComponentCount (entropyDisk r) n:ℝ)/(n:ℝ)) atTop
        (𝓝 (diskEntropyFraction r)) := by
  have hr:0<r := by linarith
  have hsub : entropyAnnulus r⊆entropyDisk r := inter_subset_right
  have hcircle := entropy_circle_subset_annulus hr.le
  have hne := (entropyCircle_nonempty hr.le).mono hcircle
  have hproper : entropyAnnulus r ⊂ entropyDisk r := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro heq
    have h0 : (0:ℂ)∈entropyDisk r := mem_entropyDisk_iff.mpr (by simpa using hr.le)
    have h1 : (0:ℂ)∈entropyAnnulus r := heq.symm ▸ h0
    have hh : r/2≤‖(0:ℂ)‖ := h1.1
    simp only [norm_zero] at hh
    linarith
  obtain ⟨b,hb0,hb1,_,hfrac⟩ := diskEntropyFraction_interior hr0 hr1
  have hfrac0 : 0<diskEntropyFraction r := by rw [hfrac]; linarith
  have hfrac1 : diskEntropyFraction r<1 := by rw [hfrac]; linarith
  exact ⟨entropy_annulus_compact r,hne,entropyDisk_compact r,entropyDisk_nonempty hr.le,
    hproper,hfrac0,hfrac1,
    entropy_sandwich_component_ratio (entropy_annulus_compact r) hne hr.le hcircle hsub,
    disk_entropy_component_ratio hr.le⟩

#print axioms entropy_good_mass_upper
#print axioms entropy_sandwich_component_ratio
#print axioms disk_entropy_component_ratio
#print axioms disk_entropy_interior
#print axioms entropy_annulus_disk_proper_equal
end GHRAOne
