module
public import GHRAAllPotential
public import GHRAAllBumpRange
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology
variable {K : Set ℂ}

private theorem nonnegative_mass_eq (μ : Measure K) [IsProbabilityMeasure μ] :
    μ.real (nonnegativeSet μ) = μ.real (positiveSet μ) + μ.real (zeroSet μ) := by
  rw [nonnegativeSet_eq_union]
  exact measureReal_union (positiveSet_disjoint_zeroSet μ) (zeroSet_measurable μ)

/-- Preserve a measurable part of the original strict set on which ordinary
logarithmic potential has one positive uniform lower bound. -/
private theorem strict_threshold_mass (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {e : ℝ} (he : 0<e) :
    ∃ a : ℝ, 0<a ∧ ∃ P : Set K, MeasurableSet P ∧ P ⊆ positiveSet μ ∧
      μ.real (positiveSet μ)-e < μ.real P ∧ ∀ x∈P, a ≤ logPotential μ x := by
  let P : ℕ → Set K := fun n => positiveSet μ ∩ {x | (1:ℝ)/((n:ℝ)+1) ≤ logPotential μ x}
  have hP (n : ℕ) : MeasurableSet (P n) := (positiveSet_measurable μ).inter
    (measurableSet_le measurable_const (measurable_logPotential μ))
  have hmono : Monotone P := by
    intro i j hij x hx
    refine ⟨hx.1,?_⟩
    exact (one_div_le_one_div_of_le (by positivity : (0:ℝ)<(i:ℝ)+1)
      (by exact_mod_cast Nat.succ_le_succ hij)).trans hx.2
  have hUnion : (⋃ n,P n)=positiveSet μ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩:=Set.mem_iUnion.1 hx
      exact hn.1
    · intro hx
      obtain ⟨_,_,heq⟩ := nonnegative_extended_row hK hne μ (positiveSet_subset_nonnegativeSet μ hx)
      have hpos : 0<logPotential μ x := by
        have h : (0:EReal)<extendedLogPotential μ x := hx
        rw [heq,←EReal.coe_zero] at h
        exact EReal.coe_lt_coe_iff.mp h
      obtain ⟨n,hn⟩ := exists_nat_gt (1/logPotential μ x)
      apply Set.mem_iUnion.2
      refine ⟨n,hx,?_⟩
      apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
      have H := (div_lt_iff₀ hpos).1 hn
      nlinarith
  have H := tendsto_measure_iUnion_atTop (μ:=μ) hmono
  rw [hUnion] at H
  have hreal : Tendsto (fun n => μ.real (P n)) atTop (𝓝 (μ.real (positiveSet μ))) := by
    simpa only [measureReal_def,Function.comp_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top μ (positiveSet μ))).tendsto.comp H
  have hev := hreal.eventually_const_lt (show μ.real (positiveSet μ)-e < μ.real (positiveSet μ) by linarith)
  obtain ⟨n,hn⟩ := eventually_atTop.1 hev
  refine ⟨1/((n:ℝ)+1),by positivity,P n,hP n,fun _ hx=>hx.1,hn n le_rfl,?_⟩
  exact fun _ hx=>hx.2

/-- Actual normalized restriction to the extended zero-potential set. -/
def normalizedZeroLaw (μ : Measure K) : Measure K :=
  (μ (zeroSet μ))⁻¹ • μ.restrict (zeroSet μ)

private theorem normalizedZeroLaw_probability (μ : Measure K) [IsProbabilityMeasure μ]
    (hs : 0<μ.real (zeroSet μ)) : IsProbabilityMeasure (normalizedZeroLaw μ) := by
  have hne : μ (zeroSet μ) ≠ 0 := by
    intro h
    have : μ.real (zeroSet μ)=0 := by simp [measureReal_def,h]
    linarith
  constructor
  unfold normalizedZeroLaw
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne (measure_ne_top _ _)

private theorem normalizedZeroLaw_mem (μ : Measure K) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂normalizedZeroLaw μ, x∈zeroSet μ := by
  rw [ae_iff]
  change normalizedZeroLaw μ (zeroSet μ)ᶜ=0
  unfold normalizedZeroLaw
  rw [Measure.smul_apply,Measure.restrict_apply (zeroSet_measurable μ).compl,
    Set.compl_inter_self,measure_empty,smul_zero]

private theorem normalizedZeroLaw_nullSingleton (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] : NullSingletonClass (normalizedZeroLaw μ) := by
  constructor
  intro x
  unfold normalizedZeroLaw
  rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx:x∈zeroSet μ
  · have h := (nonnegative_extended_row hK hne μ (zeroSet_subset_nonnegativeSet μ hx)).1
    have he : ({x}:Set K) ∩ zeroSet μ = {x} := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_singleton_iff]
      exact ⟨fun t=>t.1,fun t=>⟨t,t.symm ▸ hx⟩⟩
    rw [he,h,smul_zero]
  · have he : ({x}:Set K) ∩ zeroSet μ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro y hy
      have hyx : y=x := hy.1
      exact hx (hyx ▸ hy.2)
    rw [he,measure_empty,smul_zero]

private theorem normalizedZeroLaw_integral (μ : Measure K) [IsProbabilityMeasure μ]
    (f : K → ℝ) : (∫ y,f y ∂normalizedZeroLaw μ) =
      (μ.real (zeroSet μ))⁻¹*(∫ y in zeroSet μ,f y ∂μ) := by
  unfold normalizedZeroLaw
  simp only [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,measureReal_def]

private theorem normalizedZeroLaw_real (μ : Measure K) [IsProbabilityMeasure μ]
    {A : Set K} (hA : MeasurableSet A) : (normalizedZeroLaw μ).real A =
    (μ.real (zeroSet μ))⁻¹ * μ.real (A∩zeroSet μ) := by
  unfold normalizedZeroLaw
  simp only [measureReal_def,Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv]

/-- The restriction is pointwise finite on its support and has uniform
absolute log rows. No global finite-energy hypothesis on μ is imposed. -/
private theorem normalizedZeroLaw_rows (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] (hs : 0<μ.real (zeroSet μ)) :
    LogRows (normalizedZeroLaw μ) := by
  obtain ⟨B,hB,hlog,_⟩:=exists_kernel_upper hK hne
  have hne0 : μ (zeroSet μ) ≠ 0 := by
    intro h
    have : μ.real (zeroSet μ)=0 := by simp [measureReal_def,h]
    linarith
  refine ⟨(μ.real (zeroSet μ))⁻¹*(2*B),by positivity,?_⟩
  filter_upwards [normalizedZeroLaw_mem μ] with x hx
  obtain ⟨_,hint,_⟩:=nonnegative_extended_row hK hne μ (zeroSet_subset_nonnegativeSet μ hx)
  constructor
  · unfold normalizedZeroLaw
    exact hint.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hne0)
  · rw [normalizedZeroLaw_integral]
    have h0 := integral_mono_measure (μ:=μ.restrict (zeroSet μ)) (ν:=μ)
      (Measure.restrict_le_self) (Eventually.of_forall fun y=>abs_nonneg (logKernel x y)) hint.abs
    have h1 := nonnegative_extended_row_abs_le hK hne μ (zeroSet_subset_nonnegativeSet μ hx) hB hlog
    exact mul_le_mul_of_nonneg_left (h0.trans h1) (inv_nonneg.mpr measureReal_nonneg)

/-- Perturbing by a bounded density on the zero set realizes the normalized
restriction's signed potential (with the exact mass scaling). -/
private theorem zero_indicator_potential (μ : Measure K) [IsProbabilityMeasure μ]
    (hs : 0<μ.real (zeroSet μ)) (f : K→ℝ) (x : K) :
    densityPotential μ ((zeroSet μ).indicator f) x =
      μ.real (zeroSet μ)*densityPotential (normalizedZeroLaw μ) f x := by
  unfold densityPotential
  rw [normalizedZeroLaw_integral]
  have he : (fun y : K => logKernel x y*(zeroSet μ).indicator f y) =
      (zeroSet μ).indicator (fun y=>logKernel x y*f y) := by
    funext y
    by_cases hy:y∈zeroSet μ <;> simp [hy]
  rw [he,integral_indicator (zeroSet_measurable μ)]
  field_simp [hs.ne'] <;> ring

private theorem densityPotential_point_bound {μ : Measure K} {f:K→ℝ} {B C:ℝ}
    (hf : Measurable f) (hC:0≤C) (hb:∀ y,|f y|≤C)
    {x:K} (hi:Integrable (logKernel x) μ) (ha:(∫ y,|logKernel x y| ∂μ)≤B) :
    |densityPotential μ f x|≤B*C := by
  have hInt := densityPotential_row_integrable (μ:=μ) ⟨hf,C,hC,hb⟩ hi
  calc
    _ ≤ ∫ y,|logKernel x y*f y| ∂μ := by
      simpa [densityPotential,Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=μ) (fun y=>logKernel x y*f y))
    _ ≤ ∫ y, |logKernel x y| * C ∂μ := by
      apply integral_mono_ae hInt.abs (hi.abs.mul_const C)
      exact Eventually.of_forall fun y=>by
        dsimp
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
    _ ≤ B*C := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right ha hC

/-- For every compact, a law with strictly positive potential on nearly
all the old nonnegative-potential mass. The old law may have atoms and
infinite negative total energy. Only normalized restriction to its zero set
is used for signed-energy bump approximation. -/
theorem weak_to_strict_mass (hK : IsCompact K) (hne : K.Nonempty)
    (μ : ProbabilityMeasure K) {e : ℝ} (he : 0<e) :
    ∃ σ : ProbabilityMeasure K,
      (μ:Measure K).real (nonnegativeSet μ)-e < (σ:Measure K).real (positiveSet σ) := by
  let m : Measure K := μ
  letI : IsProbabilityMeasure m := inferInstance
  have hdecomp := nonnegative_mass_eq m
  let s : ℝ := m.real (zeroSet m)
  by_cases hs0 : s=0
  · refine ⟨μ,?_⟩
    change m.real (nonnegativeSet m)-e < m.real (positiveSet m)
    change m.real (nonnegativeSet m)=m.real (positiveSet m)+s at hdecomp
    linarith
  have hs : 0<s := lt_of_le_of_ne measureReal_nonneg (fun h=>hs0 h.symm)
  have hs1 : s≤1 := measureReal_le_one
  let e0 := (min e 1)/16
  have he0 : 0<e0 := div_pos (lt_min he (by norm_num)) (by norm_num)
  have he0small : e0≤1/16 := by dsimp [e0]; linarith [min_le_right e (1:ℝ)]
  have he0err : e0≤e/16 := by dsimp [e0]; linarith [min_le_left e (1:ℝ)]
  obtain ⟨a,ha,P,hP,hPP,hPm,hPpot⟩:=strict_threshold_mass hK hne m he0
  let ν := normalizedZeroLaw m
  letI : IsProbabilityMeasure ν := normalizedZeroLaw_probability m hs
  letI : NullSingletonClass ν := normalizedZeroLaw_nullSingleton hK hne m
  have hr : LogRows ν := normalizedZeroLaw_rows hK hne m hs
  obtain ⟨f,hf,hfm,G,hG,hGm,hGpot⟩:=general_density_bump hK hr e0 he0
  obtain ⟨hfmbl,C,hC,hfb⟩:=hf
  let g := (zeroSet m).indicator f
  have hgmbl : Measurable g := hfmbl.indicator (zeroSet_measurable m)
  have hgb (x : K) : |g x|≤C := by
    by_cases hx:x∈zeroSet m
    · simpa [g,hx] using hfb x
    · simpa [g,hx] using hC
  have hgbd : BoundedDens g := ⟨hgmbl,C,hC,hgb⟩
  have hgm : (∫ y,g y ∂m)=0 := by
    change (∫ y,f y ∂normalizedZeroLaw m)=0 at hfm
    rw [normalizedZeroLaw_integral] at hfm
    have ht : (∫ y in zeroSet m,f y ∂m)=0 :=
      (mul_eq_zero.mp hfm).resolve_left (inv_ne_zero hs.ne')
    change (∫ y,(zeroSet m).indicator f y ∂m)=0
    rw [integral_indicator (zeroSet_measurable m),ht]
  obtain ⟨B,hB,hlog,_⟩:=exists_kernel_upper hK hne
  let t := min (a/(2*(2*B*C+1))) (e0/(C+1))
  have ht : 0<t := lt_min (div_pos ha (by positivity)) (div_pos he0 (by positivity))
  have htC : t*C≤e0 := by
    have h := (le_div_iff₀ (by positivity : 0<C+1)).1
      (show t≤e0/(C+1) from min_le_right _ _)
    nlinarith [ht.le]
  have htB : t*(2*B*C)≤a/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(2*B*C+1))).1
      (show t≤a/(2*(2*B*C+1)) from min_le_left _ _)
    nlinarith [ht.le]
  have htg (x:K) : |t*g x|≤e0 := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (hgb x) ht.le).trans htC
  let w : K→ℝ := fun x=>1+t*g x
  have hwlow (x:K) : 1-e0≤w x := by
    have h := (abs_le.1 (htg x)).1
    dsimp [w]; linarith
  have hwup (x:K) : w x≤1+e0 := by
    have h := (abs_le.1 (htg x)).2
    dsimp [w]; linarith
  have hwpos (x:K) : 0≤w x := by linarith [hwlow x]
  have hwm : Measurable w := measurable_const.add (measurable_const.mul hgmbl)
  have hgi : Integrable g m := (boundedDens_memLp (μ:=m) hgbd).integrable (by norm_num)
  have hwi : Integrable w m := (integrable_const (1:ℝ)).add (hgi.const_mul t)
  have hwmean : (∫ x,w x ∂m)=1 := by
    dsimp [w]
    rw [integral_add (integrable_const _) (hgi.const_mul _),integral_const_mul,hgm,mul_zero,add_zero]
    simp
  let d := fun x:K=>ENNReal.ofReal (w x)
  let σ := m.withDensity d
  have hd : Measurable d := hwm.ennreal_ofReal
  have hdtop : ∀ᵐ x ∂m,d x<∞ := Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  have hdt (x:K) : (d x).toReal=w x := ENNReal.toReal_ofReal (hwpos x)
  have hσprob : IsProbabilityMeasure σ := by
    constructor
    dsimp [σ]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ x,ENNReal.ofReal (w x) ∂m)=1
    rw [←ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hwpos),hwmean,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure σ := hσprob
  let σp : ProbabilityMeasure K := ⟨σ,hσprob⟩
  have hac : σ ≪ m := withDensity_absolutelyContinuous _ _
  have hpot (x:K) (hx:x∈nonnegativeSet m) :
      extendedLogPotential σ x=((logPotential m x+t*densityPotential m g x:ℝ):EReal) := by
    obtain ⟨hnull,hi,_⟩ := nonnegative_extended_row hK hne m hx
    have hσnull : σ {x}=0 := hac hnull
    have hσi : Integrable (logKernel x) σ := by
      apply (integrable_withDensity_iff hd hdtop).2
      have hInt : Integrable (fun y=>logKernel x y*w y) m :=
        hi.mul_bdd (c:=1+e0) hwm.aestronglyMeasurable
          (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hwpos y)]; exact hwup y)
      simpa only [hdt] using hInt
    rw [extendedLogPotential_eq_logPotential hK hne σ hσnull hσi]
    congr 1
    unfold logPotential
    change (∫ y,logKernel x y ∂m.withDensity d) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
    have hInt:=densityPotential_row_integrable (μ:=m) hgbd hi
    have hEq : (fun y=>(d y).toReal • logKernel x y) =
      fun y=>logKernel x y+t*(logKernel x y*g y) := by
      funext y
      rw [hdt,smul_eq_mul]
      dsimp [w]
      ring
    rw [hEq,integral_add hi (hInt.const_mul t),integral_const_mul] <;> rfl
  have hPP' : P ⊆ positiveSet σ := by
    intro x hx
    have hx0:=positiveSet_subset_nonnegativeSet m (hPP hx)
    have hi:=(nonnegative_extended_row hK hne m hx0).2.1
    have hrow := nonnegative_extended_row_abs_le hK hne m hx0 hB hlog
    have hb := densityPotential_point_bound hgmbl hC hgb hi hrow
    have hb' := (abs_le.1 hb).1
    have htl := mul_le_mul_of_nonneg_left hb' ht.le
    have hU : 0<logPotential m x+t*densityPotential m g x := by
      nlinarith [hPpot x hx,htB]
    change (0:EReal)<extendedLogPotential σ x
    rw [hpot x hx0,←EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr hU
  have hGZ : G ∩ zeroSet m ⊆ positiveSet σ := by
    intro x hx
    have hx0:=zeroSet_subset_nonnegativeSet m hx.2
    have heq := (nonnegative_extended_row hK hne m hx0).2.2
    have hz : extendedLogPotential m x=0 := hx.2
    have h0 : logPotential m x=0 := by
      rw [heq,←EReal.coe_zero] at hz
      exact EReal.coe_injective hz
    have hD : densityPotential m g x=s*densityPotential ν f x :=
      zero_indicator_potential m hs f x
    have hpos : 0<densityPotential m g x := by
      rw [hD]
      exact mul_pos hs ((by norm_num : (0:ℝ)<1/2).trans_le (hGpot x hx.1))
    have hU : 0<logPotential m x+t*densityPotential m g x := by
      rw [h0,zero_add];exact mul_pos ht hpos
    change (0:EReal)<extendedLogPotential σ x
    rw [hpot x hx0,←EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr hU
  let H := P ∪ (G∩zeroSet m)
  have hH : MeasurableSet H := hP.union (hG.inter (zeroSet_measurable m))
  have hHpos : H⊆positiveSet σ := union_subset hPP' hGZ
  have hgzm : m.real (G∩zeroSet m)=s*ν.real G := by
    change m.real (G∩zeroSet m)=s*(normalizedZeroLaw m).real G
    rw [normalizedZeroLaw_real m hG]
    dsimp [s]
    field_simp [show m.real (zeroSet m) ≠ 0 from hs.ne'] <;> ring
  have hgzm' : s-2*e0<m.real (G∩zeroSet m) := by
    have hstrict:=mul_lt_mul_of_pos_left hGm hs
    rw [hgzm]
    nlinarith [mul_nonneg he0.le (sub_nonneg.mpr hs1)]
  have hdj : Disjoint P (G∩zeroSet m) :=
    (positiveSet_disjoint_zeroSet m).mono hPP inter_subset_right
  have hHm : m.real H=m.real P+m.real (G∩zeroSet m) :=
    measureReal_union hdj (hG.inter (zeroSet_measurable m))
  have hHr : σ.real H=∫ x in H,w x ∂m := by
    change (m.withDensity d).real H=_
    rw [withDensity_real_apply_eq_integral hd.aemeasurable (hdtop.mono fun _ hx _=>hx)
      hH.nullMeasurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall hdt
  have hHlower : (1-e0)*m.real H≤σ.real H := by
    rw [hHr]
    calc
      _ = ∫ _x in H,(1-e0) ∂m := by simp [mul_comm]
      _ ≤ _ := integral_mono (integrable_const _) hwi.integrableOn hwlow
  have hHm1 : m.real H≤1 := measureReal_le_one
  have hmass : m.real (nonnegativeSet m)-e < σ.real H := by
    change m.real (nonnegativeSet m)=m.real (positiveSet m)+s at hdecomp
    nlinarith [mul_nonneg he0.le (sub_nonneg.mpr hHm1)]
  refine ⟨σp,?_⟩
  change m.real (nonnegativeSet m)-e < σ.real (positiveSet σ)
  exact hmass.trans_le (measureReal_mono hHpos)

/-- The strict variational supremum dominates every individual nonnegative
potential mass, with no restriction on its original probability law. -/
theorem nonnegative_mass_le_iSup_positive (hK : IsCompact K) (hne : K.Nonempty)
    (μ : ProbabilityMeasure K) :
    (μ:Measure K).real (nonnegativeSet μ) ≤
      ⨆ ν : ProbabilityMeasure K, (ν:Measure K).real (positiveSet ν) := by
  let F : ProbabilityMeasure K → ℝ := fun ν => (ν:Measure K).real (positiveSet ν)
  have hb : BddAbove (Set.range F) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨ν,rfl⟩
    exact measureReal_le_one
  change (μ:Measure K).real (nonnegativeSet μ) ≤ ⨆ ν, F ν
  by_contra! h
  let d := ((μ:Measure K).real (nonnegativeSet μ) - (⨆ ν, F ν))/2
  have hd : 0<d := by dsimp [d]; linarith
  obtain ⟨σ,hσ⟩ := weak_to_strict_mass hK hne μ hd
  have hupper : F σ ≤ ⨆ ν, F ν := le_ciSup hb σ
  change (μ:Measure K).real (nonnegativeSet μ)-d < F σ at hσ
  dsimp [d] at hσ
  linarith

#print axioms weak_to_strict_mass
#print axioms nonnegative_mass_le_iSup_positive
end GHRAOne
