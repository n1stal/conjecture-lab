module
public import GHRAAllPotential
public import GHRAOneIsolation
public import GHRAOneComponents
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset Polynomial
open scoped Topology BigOperators Classical ENNReal

variable {K : Set ℂ}

/-- Only the good anchors require a null singleton and a finite logarithmic
row.  All other samples remain distributed according to the original μ,
which may have atoms or infinite negative energy. The verified prefix
event is reused without changing its literal finite-product geometry. -/
private def localSectionGood (μ : Measure K) (γ : ℝ) (n : ℕ) (x : K) : Set (Fin n→K) :=
  Prod.mk x ⁻¹' prefixGood μ γ n

private theorem localSectionGood_measurable (μ : Measure K) [SFinite μ] (γ : ℝ) (n : ℕ) (x : K) :
    MeasurableSet (localSectionGood μ γ n x) :=
  (prefixGood_measurable μ γ n).preimage (measurable_const.prodMk measurable_id)

private def localSectionProb (μ : Measure K) (γ : ℝ) (n : ℕ) (x : K) : ℝ :=
  (finiteIID μ n).real (localSectionGood μ γ n x)

private theorem localSectionProb_measurable (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) : Measurable (localSectionProb μ γ n) := by
  exact (measurable_measure_prodMk_left (ν := finiteIID μ n)
    (prefixGood_measurable μ γ n)).ennreal_toReal

private theorem local_collision_null (μ : Measure K) [IsProbabilityMeasure μ]
    (x : K) (hxnull : μ {x}=0) (n : ℕ) :
    (finiteIID μ n).real {z : Fin n→K | ∃ j, z j=x}=0 := by
  have hxne : ∀ᵐ y ∂μ, y≠x := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.setOf_eq_eq_singleton] using hxnull
  have h : ∀ᵐ z ∂finiteIID μ n, ∀ j : Fin n, z j≠x := by
    apply ae_all_iff.mpr
    intro j
    exact (finite_eval μ j).quasiMeasurePreserving.ae hxne
  have h' : (finiteIID μ n) {z : Fin n→K | ∃ j, z j=x}=0 := by
    rw [ae_iff] at h
    simpa only [not_forall,not_ne_iff] using h
  rw [measureReal_def,h',ENNReal.toReal_zero]

/-- Conditional empirical success from a finite weak law and a
finite-product union-tail bound. No infinite product or strong law. -/
private theorem localSectionProb_tendsto_one (μ : Measure K) [IsProbabilityMeasure μ]
    (x : K) (hxnull : μ {x}=0) (hint : Integrable (logKernel x) μ)
    {γ : ℝ} (hγ : 0<γ) (hx : x∈goodAnchors μ γ) :
    Tendsto (fun n => localSectionProb μ γ n x) atTop (𝓝 1) := by
  let f := logKernel x
  have hf : Measurable f := measurable_logKernel.comp (measurable_const.prodMk measurable_id)
  let W := fun n : ℕ => {z : Fin n→K |
    γ/2 ≤ |(∑ i:Fin n, f (z i))/(n:ℝ) - ∫ y,f y ∂μ|}
  let T := fun n : ℕ => {z : Fin n→K |
    ∃ i : Fin n, (γ/16)*((n:ℝ)+1) ≤ |f (z i)|}
  let D := fun n : ℕ => {z : Fin n→K | ∃ i : Fin n, z i=x}
  have hw : Tendsto (fun n => (finiteIID μ n).real (W n)) atTop (𝓝 0) :=
    finite_weak_law μ f hf hint (show 0<γ/2 by positivity)
  have ht : Tendsto (fun n => (finiteIID μ n).real (T n)) atTop (𝓝 0) :=
    finite_max_sublinear μ f hf hint (show 0<γ/16 by positivity)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (finiteIID μ n).real (localSectionGood μ γ n x)ᶜ ≤
        (finiteIID μ n).real (W n)+(finiteIID μ n).real (T n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hsub : (localSectionGood μ γ n x)ᶜ ⊆ W n ∪ T n ∪ D n := by
      intro z hz
      by_contra hbad
      have hW : z∉W n := fun h=>hbad (Or.inl (Or.inl h))
      have hT : z∉T n := fun h=>hbad (Or.inl (Or.inr h))
      have hD : z∉D n := fun h=>hbad (Or.inr h)
      apply hz
      change x∈goodAnchors μ γ ∧ γ*(n:ℝ)/2≤∑ j:Fin n, logKernel x (z j) ∧
        ∀ j:Fin n, Real.exp (-(γ/16)*((n:ℝ)+1)) < dist x (z j)
      refine ⟨hx,?_,?_⟩
      · have hW' : |(∑ i:Fin n,f (z i))/(n:ℝ) - ∫ y,f y ∂μ|<γ/2 :=
          lt_of_not_ge hW
        have hlow := (abs_lt.mp hW').1
        have hpot : γ ≤ ∫ y,f y ∂μ := hx
        have hmean : γ/2 < (∑ i:Fin n,f (z i))/(n:ℝ) := by linarith
        have hnR : 0<(n:ℝ) := by exact_mod_cast hn
        have hsum := (lt_div_iff₀ hnR).mp hmean
        change γ*(n:ℝ)/2≤ ∑ j:Fin n,f (z j)
        linarith
      · intro j
        have hj : z j ≠ x := fun he=>hD ⟨j,he⟩
        have hd : 0<dist x (z j) := dist_pos.mpr hj.symm
        have hb : |f (z j)|<(γ/16)*((n:ℝ)+1) :=
          lt_of_not_ge (fun he=>hT ⟨j,he⟩)
        have hlow := (abs_lt.mp hb).1
        apply (Real.lt_log_iff_exp_lt hd).mp
        change -(γ/16)*((n:ℝ)+1) < f (z j)
        linarith
    calc
      _ ≤ (finiteIID μ n).real (W n ∪ T n ∪ D n) := measureReal_mono hsub
      _ ≤ (finiteIID μ n).real (W n ∪ T n)+(finiteIID μ n).real (D n) :=
        measureReal_union_le _ _
      _ ≤ _ := by
        rw [show (finiteIID μ n).real (D n)=0 from local_collision_null μ x hxnull n,add_zero]
        exact measureReal_union_le _ _
  have hc : Tendsto (fun n => (finiteIID μ n).real (localSectionGood μ γ n x)ᶜ)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound
      (by simpa using hw.add ht)
  have he : (fun n => localSectionProb μ γ n x) =
      fun n => 1-(finiteIID μ n).real (localSectionGood μ γ n x)ᶜ := by
    funext n
    have h := measureReal_add_measureReal_compl (μ:=finiteIID μ n)
      (localSectionGood_measurable μ γ n x)
    rw [probReal_univ] at h
    unfold localSectionProb
    linarith
  rw [he]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hc


private theorem localSectionProb_nonneg (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) (x : K) : 0 ≤ localSectionProb μ γ n x :=
  measureReal_nonneg

private theorem localSectionProb_le_one (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) (x : K) : localSectionProb μ γ n x ≤ 1 :=
  measureReal_le_one

private theorem localSectionProb_integrable (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) : Integrable (localSectionProb μ γ n) μ := by
  apply (integrable_const (1:ℝ)).mono'
    (localSectionProb_measurable μ γ n).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (localSectionProb_nonneg μ γ n x)]
  exact localSectionProb_le_one μ γ n x

private theorem localSectionProb_prod (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) : (∫ x,localSectionProb μ γ n x ∂μ) =
      (μ.prod (finiteIID μ n)).real (prefixGood μ γ n) := by
  unfold localSectionProb localSectionGood
  simp only [measureReal_def]
  rw [Measure.prod_apply (prefixGood_measurable μ γ n),
    integral_toReal (measurable_measure_prodMk_left (prefixGood_measurable μ γ n)).aemeasurable
      (Eventually.of_forall fun _=> measure_lt_top _ _)]

/-- The probability of a literal good prefix is eventually larger than
any fixed c below the mass of a measurable set of qualifying anchors.
Dominated convergence is on the restriction μ|G, NOT on an atomless
replacement law. The sampled other roots still follow the whole μ. -/
theorem localGood_eventually_mass (μ : Measure K) [IsProbabilityMeasure μ]
    {G : Set K} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0<γ)
    (hrows : ∀ x∈G, μ {x}=0 ∧ Integrable (logKernel x) μ ∧ γ≤logPotential μ x)
    {c : ℝ} (hc : c<μ.real G) :
    ∀ᶠ n : ℕ in atTop, c < (μ.prod (finiteIID μ n)).real (prefixGood μ γ n) := by
  have hlim : ∀ᵐ x ∂μ.restrict G,
      Tendsto (fun n=>localSectionProb μ γ n x) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem hG] with x hx
    obtain ⟨hatom,hint,hpot⟩ := hrows x hx
    exact localSectionProb_tendsto_one μ x hatom hint hγ hpot
  have hconv := tendsto_integral_of_dominated_convergence (μ:=μ.restrict G)
    (fun _ : K => (1:ℝ))
    (fun n=>(localSectionProb_measurable μ γ n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n=>Eventually.of_forall fun x=>by
      change ‖localSectionProb μ γ n x‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (localSectionProb_nonneg μ γ n x)]
      exact localSectionProb_le_one μ γ n x)
    hlim
  have hconv' : Tendsto (fun n=>∫ x,localSectionProb μ γ n x∂(μ.restrict G))
      atTop (𝓝 (μ.real G)) := by
    simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] using hconv
  filter_upwards [hconv'.eventually_const_lt hc] with n hn
  have hmono : (∫ x,localSectionProb μ γ n x ∂(μ.restrict G)) ≤
      ∫ x,localSectionProb μ γ n x ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (localSectionProb_nonneg μ γ n))
      (localSectionProb_integrable μ γ n)
  exact hn.trans_le (hmono.trans_eq (localSectionProb_prod μ γ n))

private theorem local_isolation_radius {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(γ/16)*(n:ℝ)) < min (1/2:ℝ) (1-Real.exp (-γ/8)) := by
  have hmin : 0 < min (1/2:ℝ) (1-Real.exp (-γ/8)) := by
    refine lt_min (by norm_num) ?_
    have h : Real.exp (-γ/8) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have ha : Tendsto (fun n : ℕ => -(γ/16)*(n:ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (show -(γ/16)<0 by linarith)).2
      tendsto_natCast_atTop_atTop
  exact (Real.tendsto_exp_atBot.comp ha).eventually_lt_const hmin

/-- Local qualifying anchors of mass above c produce actual monic
polynomials with at least c*n actual components in EVERY large degree.
No nonatomicity, absolute energy, or finite row hypothesis on μ outside G. -/
theorem local_positive_mass_component_lower (μ : Measure K) [IsProbabilityMeasure μ]
    {G : Set K} (hG : MeasurableSet G) {γ : ℝ} (hγ : 0<γ)
    (hrows : ∀ x∈G, μ {x}=0 ∧ Integrable (logKernel x) μ ∧ γ≤logPotential μ x)
    {c : ℝ} (hc : c<μ.real G) :
    ∀ᶠ n : ℕ in atTop, ∃ p : Polynomial ℂ, admissible K n p ∧
      c*(n:ℝ) ≤ (componentCount p:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (localGood_eventually_mass μ hG hγ hrows hc)
  filter_upwards [eventually_ge_atTop (N+1),local_isolation_radius hγ,
    eventually_ge_atTop (2:ℕ)] with n hn hq hn2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨x,good,hsize,h⟩ := exists_many_coordinates μ γ c m (hN m (by omega))
  have hgap : ∀ i∈good,∀ j:Fin (m+1),j≠i →
      Real.exp (-(γ/16)*((m+1:ℕ):ℝ)) < dist (x i) (x j) := by
    intro i hi j hj
    simpa using (coordinateGood_bounds μ γ m i x (h i hi)).1 j hj
  have hlog : ∀ i∈good,γ*((m+1-1:ℕ):ℝ)/2 ≤
      ∑ j∈Finset.univ.erase i,logKernel (x i) (x j) := by
    intro i hi
    simpa using (coordinateGood_bounds μ γ m i x (h i hi)).2
  obtain ⟨r,hr,hrgap,hrcircle⟩ := empirical_circle hn2 x γ hγ hq good hgap hlog
  have hcount := isolated_roots_component_lower x good r hr hrgap hrcircle
  refine ⟨rootPolynomial x,rootPolynomial_admissible x,?_⟩
  exact (by simpa using hsize : c*((m+1:ℕ):ℝ)≤(good.card:ℝ)).trans
    (by exact_mod_cast hcount)

/-- The strictly positive extended-potential mass for any probability
law yields the eventual lower ratio. This includes atoms away from the
qualifying anchors and infinite negative total logarithmic energy. -/
theorem strict_mass_eventually_lower (hK : IsCompact K) (hne : K.Nonempty)
    (μ : ProbabilityMeasure K) {c : ℝ} (hc : c<(μ:Measure K).real (positiveSet μ)) :
    ∀ᶠ n : ℕ in atTop, c ≤ (maxComponentCount K n:ℝ)/(n:ℝ) := by
  let ν : Measure K := μ
  letI : IsProbabilityMeasure ν := inferInstance
  let G := fun n : ℕ => positiveSet ν ∩ {x : K |
    (1:ℝ)/((n:ℝ)+1)≤logPotential ν x}
  have hG (n:ℕ) : MeasurableSet (G n) :=
    (positiveSet_measurable ν).inter (measurableSet_le measurable_const (measurable_logPotential ν))
  have hmono : Monotone G := by
    intro n m hnm x hx
    refine ⟨hx.1,?_⟩
    have hc : (n:ℝ)≤(m:ℝ) := by exact_mod_cast hnm
    exact (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)+1)
      (by linarith : (n:ℝ)+1≤(m:ℝ)+1)).trans hx.2
  have hUnion : (⋃ n,G n)=positiveSet ν := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩:=Set.mem_iUnion.mp hx
      exact hn.1
    · intro hx
      have hnonneg : x∈nonnegativeSet ν := by
        change 0≤extendedLogPotential ν x
        exact (show 0<extendedLogPotential ν x from hx).le
      obtain ⟨_,_,hpot⟩:=nonnegative_extended_row hK hne ν hnonneg
      have hpos : 0<logPotential ν x := by
        have hh : 0<extendedLogPotential ν x := hx
        rw [hpot,←EReal.coe_zero] at hh
        exact EReal.coe_lt_coe_iff.1 hh
      have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n,hn⟩:=(ht.eventually_lt_const hpos).exists
      exact Set.mem_iUnion.mpr ⟨n,hx,hn.le⟩
  have ht : Tendsto (fun n:ℕ=>ν.real (G n)) atTop (𝓝 (ν.real (positiveSet ν))) := by
    have h:=tendsto_measure_iUnion_atTop (μ:=ν) hmono
    rw [hUnion] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top ν (positiveSet ν))).comp h
  obtain ⟨N,hN⟩ := (ht.eventually_const_lt (show c<ν.real (positiveSet ν) from hc)).exists
  let γ : ℝ := 1/((N:ℝ)+1)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hlocal (x:K) (hx:x∈G N) :
      ν {x}=0 ∧ Integrable (logKernel x) ν ∧ γ≤logPotential ν x := by
    have hnonneg : x∈nonnegativeSet ν :=
      (show 0<extendedLogPotential ν x from hx.1).le
    obtain ⟨ha,hi,he⟩:=nonnegative_extended_row hK hne ν hnonneg
    exact ⟨ha,hi,hx.2⟩
  filter_upwards [local_positive_mass_component_lower ν (hG N) hγ hlocal hN,
    eventually_gt_atTop (0:ℕ)] with n hn hnp
  obtain ⟨p,hp,hcount⟩:=hn
  have hmax : (componentCount p:ℝ)≤(maxComponentCount K n:ℝ) := by
    exact_mod_cast componentCount_le_max hp
  exact (le_div_iff₀ (by exact_mod_cast hnp : 0<(n:ℝ))).2 (hcount.trans hmax)

#print axioms strict_mass_eventually_lower
end GHRAOne
