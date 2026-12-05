module
public import GHRAAllPotential
public import GHRAAllSampling
public import GHRAAllPerturb
public import GHRAAllRootCover
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped BigOperators Classical ENNReal Topology

namespace GHRAOne
variable {K : Set ℂ}

private theorem negative_point_margin (μ : Measure K) (a : K)
    (ha : a ∉ nonnegativeSet μ) :
    ∃ R : ℕ, ∃ η : ℝ, 0 < η ∧ truncPotential μ R a < -η := by
  change ¬ 0 ≤ extendedLogPotential μ a at ha
  have hneg : extendedLogPotential μ a < 0 := lt_of_not_ge ha
  rw [extendedLogPotential, iInf_lt_iff] at hneg
  obtain ⟨R,hR⟩ := hneg
  have hr : truncPotential μ R a < 0 :=
    EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_zero] using hR)
  exact ⟨R,-truncPotential μ R a/2,by linarith,by linarith⟩

/-- Weak convergence of actual probability measures supplies a real mass
lower estimate on any fixed relatively open set. -/
private theorem real_open_mass_eventually_lower
    {μ : ProbabilityMeasure K} {e : ℕ → ProbabilityMeasure K}
    (hlim : Tendsto e atTop (𝓝 μ)) {O : Set K} (hO : IsOpen O)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (μ:Measure K).real O-ε ≤ (e j:Measure K).real O := by
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hO
  by_cases ha : 0 ≤ (μ:Measure K).real O-ε
  · have ht : ENNReal.ofReal ((μ:Measure K).real O-ε) < (μ:Measure K) O :=
      (ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top _ _)).mpr
        (by change (μ:Measure K).real O-ε < (μ:Measure K).real O; linarith)
    filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le hp)] with j hj
    exact ((ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top _ _)).mp hj).le
  · exact Eventually.of_forall (fun j =>
      (le_of_not_ge ha).trans measureReal_nonneg)

/-- In any weakly convergent subsequence of empirical laws of actual
root tuples, essentially all of the negative-potential mass is grouped
inside finitely many sublevel disks. Each disk charges at most one
component; all other components charge literal root labels outside
the disks. This proves the full upper variational estimate along
every diverging sequence of degrees, allowing arbitrary repeated roots. -/
theorem weakLimit_component_upper (hK : IsCompact K)
    (x : (n : ℕ) → Fin (n+2) → K)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
    (μ : ProbabilityMeasure K)
    (hlim : Tendsto (fun j => empirical (v j) (x (v j))) atTop (𝓝 μ))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (componentCount (rootPolynomial (x (v j))) : ℝ)/((v j:ℝ)+2) ≤
        (μ:Measure K).real (nonnegativeSet μ)+ε := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompleteSpace K := hK.isClosed.isComplete.completeSpace_coe
  let ν : Measure K := μ
  letI : IsProbabilityMeasure ν := inferInstance
  let N : Set K := (nonnegativeSet ν)ᶜ
  have hNo : IsOpen N := (nonnegativeSet_closed hK ν).isOpen_compl
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨L,hLN,hLc,hLmass⟩ := hNo.measurableSet.exists_isCompact_lt_add
    (μ:=ν) (measure_ne_top ν N)
    (ε:=ENNReal.ofReal (ε/4)) (ENNReal.ofReal_ne_zero_iff.mpr he4)
  have hLreal : ν.real N < ν.real L+ε/4 := by
    have hn : ν L+ENNReal.ofReal (ε/4) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hn).mpr hLmass
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he4.le] at h
  have hmargin : ∀ a : N, ∃ R : ℕ, ∃ η : ℝ,
      0 < η ∧ truncPotential ν R (a:K) < -η := by
    intro a
    exact negative_point_margin ν a a.property
  choose R η hη hneg using hmargin
  let r0 : N → ℝ := fun a => Real.exp (-(R a:ℝ))*η a/2
  have hr0 (a : N) : 0 < r0 a := by
    dsimp only [r0]
    exact div_pos (mul_pos (Real.exp_pos _) (hη a)) (by norm_num)
  obtain ⟨T,hT⟩ := hLc.elim_finite_subcover
    (fun a : N => Metric.ball (a:K) (r0 a))
    (fun _ => Metric.isOpen_ball)
    (by
      intro z hz
      let a : N := ⟨z,hLN hz⟩
      exact mem_iUnion.mpr ⟨a,Metric.mem_ball_self (hr0 a)⟩)
  let b : Fin T.card → N := fun i => (T.equivFin.symm i : T)
  let a : Fin T.card → K := fun i => (b i:K)
  let r : Fin T.card → ℝ := fun i => r0 (b i)
  let O : Set K := ⋃ i, Metric.ball (a i) (r i)
  have hLO : L ⊆ O := by
    intro z hz
    have hh := hT hz
    simp only [mem_iUnion] at hh
    obtain ⟨u,hu,hzball⟩ := hh
    let i : Fin T.card := T.equivFin ⟨u,hu⟩
    have hb : b i = u := by simp [b,i]
    exact mem_iUnion.mpr ⟨i,by simpa only [a,r,hb] using hzball⟩
  have hOo : IsOpen O := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hOreal : ν.real N < ν.real O+ε/4 := by
    have h := measureReal_mono (μ:=ν) hLO
    linarith
  have hballs : ∀ᶠ j : ℕ in atTop, ∀ i : Fin T.card,
      Metric.ball (a i:ℂ) (r i) ⊆ lemniscate (rootPolynomial (x (v j))) := by
    apply eventually_all.mpr
    intro i
    have hc := (continuous_truncPotential_measure hK (R (b i)) (a i)).continuousAt.tendsto.comp hlim
    have hc' : ∀ᶠ j in atTop,
        truncPotential (empirical (v j) (x (v j)) : Measure K) (R (b i)) (a i) < -η (b i) :=
      hc.eventually_lt_const (hneg (b i))
    filter_upwards [hc'] with j hj
    exact negative_trunc_disk (x (v j)) (a i) (R (b i)) (hη (b i)) hj
  have hmass := real_open_mass_eventually_lower hlim hOo he4
  have hcompl : ν.real N = 1-ν.real (nonnegativeSet ν) := by
    change ν.real (nonnegativeSet ν)ᶜ = _
    rw [measureReal_compl (nonnegativeSet_measurable ν),probReal_univ]
  obtain ⟨B,hB⟩ := exists_nat_gt ((T.card:ℝ)/(ε/2))
  have he2 : 0 < ε/2 := by positivity
  have hB' := (div_lt_iff₀ he2).mp hB
  have htiny : ∀ᶠ j in atTop, (T.card:ℝ) ≤ (ε/2)*((v j:ℝ)+2) := by
    filter_upwards [hv.eventually (eventually_ge_atTop B)] with j hj
    have hj' : (B:ℝ) ≤ (v j:ℝ) := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right hj' he2.le
    nlinarith only [hh,hB',he2]
  filter_upwards [hballs,hmass,htiny] with j hjball hjmass hjtiny
  have hc := componentCount_cover_le (x (v j)) a r hjball
  have hn : 0 < (v j:ℝ)+2 := by positivity
  have hm : 1-(empirical (v j) (x (v j)):Measure K).real O ≤
      ν.real (nonnegativeSet ν)+ε/2 := by
    change ν.real O-ε/4 ≤ _ at hjmass
    linarith
  have hm' := mul_le_mul_of_nonneg_left hm hn.le
  apply (div_le_iff₀ hn).mpr
  change (componentCount (rootPolynomial (x (v j))) : ℝ) ≤
    (ν.real (nonnegativeSet ν)+ε)*((v j:ℝ)+2)
  change (componentCount (rootPolynomial (x (v j))) : ℝ) ≤
    (T.card:ℝ)+((v j:ℝ)+2)*(1-(empirical (v j) (x (v j)):Measure K).real O) at hc
  nlinarith only [hc,hjtiny,hm']

/-- The exact component-density limit for every nonempty compact set.
The attained weak variational maximum equals the supremum of strict
positive-potential masses over ALL probability measures, with extended
logarithmic potential including the singular diagonal. -/
theorem all_compact_component_variational
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure K,
      Tendsto (fun n : ℕ => (maxComponentCount K n:ℝ)/(n:ℝ)) atTop
        (𝓝 ((μ:Measure K).real (nonnegativeSet μ))) ∧
      (μ:Measure K).real (nonnegativeSet μ) =
        (⨆ ν : ProbabilityMeasure K, (ν:Measure K).real (positiveSet ν)) ∧
      ∀ ν : ProbabilityMeasure K, (ν:Measure K).real (nonnegativeSet ν) ≤
        (μ:Measure K).real (nonnegativeSet μ) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨z,hz⟩ := hne
  have hne : K.Nonempty := ⟨z,hz⟩
  letI : Nonempty K := ⟨⟨z,hz⟩⟩
  letI : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac ⟨z,hz⟩,Measure.dirac.isProbabilityMeasure⟩⟩
  let F : ℕ → ℝ := fun n => (maxComponentCount K n:ℝ)/(n:ℝ)
  let S : ℝ := ⨆ ν : ProbabilityMeasure K, (ν:Measure K).real (positiveSet ν)
  have hb : BddAbove (Set.range (fun ν : ProbabilityMeasure K =>
      (ν:Measure K).real (positiveSet ν))) := by
    refine ⟨1,?_⟩
    rintro r ⟨ν,rfl⟩
    exact measureReal_le_one
  have hstrict_le (ν : ProbabilityMeasure K) :
      (ν:Measure K).real (positiveSet ν) ≤ S := le_ciSup hb ν
  have hweak_le (ν : ProbabilityMeasure K) :
      (ν:Measure K).real (nonnegativeSet ν) ≤ S := by
    by_contra! h
    let ε := ((ν:Measure K).real (nonnegativeSet ν)-S)/2
    have he : 0<ε := by dsimp only [ε]; linarith
    obtain ⟨σ,hσ⟩ := weak_to_strict_mass hK hne ν he
    have hh := hstrict_le σ
    dsimp only [ε] at hσ
    linarith
  have hlow (ε : ℝ) (he : 0<ε) : ∀ᶠ n : ℕ in atTop, S-ε ≤ F n := by
    obtain ⟨ν,hν⟩ := (lt_ciSup_iff hb).mp (show S-ε < S by linarith)
    exact strict_mass_eventually_lower hK hne ν hν
  have htuples : ∀ n : ℕ, ∃ x : Fin (n+2) → K,
      componentCount (rootPolynomial x) = maxComponentCount K (n+2) := by
    intro n
    obtain ⟨p,hp,hpc⟩ := maxComponentCount_attained hne (n+2)
    obtain ⟨x,hx⟩ := admissible_rootTuple hp
    exact ⟨x,by rw [hx,hpc]⟩
  choose x hx using htuples
  let E : ℕ → ProbabilityMeasure K := fun n => empirical n (x n)
  have hupper_along (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
      (ν : ProbabilityMeasure K)
      (hlim : Tendsto (E ∘ v) atTop (𝓝 ν)) (ε : ℝ) (he : 0<ε) :
      ∀ᶠ j : ℕ in atTop, F (v j+2) ≤ (ν:Measure K).real (nonnegativeSet ν)+ε := by
    have hu := weakLimit_component_upper hK x v hv ν hlim he
    filter_upwards [hu] with j hj
    simpa only [F,hx,Nat.cast_add,Nat.cast_ofNat] using hj
  -- Any convergent empirical subsequence attains the weak maximum.
  obtain ⟨μ,φ,hφ,hφlim⟩ := CompactSpace.tendsto_subseq E
  have hφshift : Tendsto (fun j => φ j+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop
  have hμS : (μ:Measure K).real (nonnegativeSet μ) = S := by
    apply le_antisymm (hweak_le μ)
    by_contra! h
    let ε := (S-(μ:Measure K).real (nonnegativeSet μ))/3
    have he : 0<ε := by dsimp only [ε]; linarith
    have hl := hφshift.eventually (hlow ε he)
    have hu := hupper_along φ hφ.tendsto_atTop μ hφlim ε he
    obtain ⟨j,hj⟩ := (hl.and hu).exists
    dsimp only [ε] at hj
    linarith [hj.1,hj.2]
  -- If the full sequence exceeded S+ε infinitely often, extract a
  -- violating empirical subsequence and apply the same upper estimate.
  have hupper (ε : ℝ) (he : 0<ε) :
      ∀ᶠ n : ℕ in atTop, F (n+2) ≤ S+ε := by
    by_contra h
    have hfreq : ∃ᶠ n : ℕ in atTop, S+ε < F (n+2) :=
      (not_eventually.mp h).mono (fun _ hh => lt_of_not_ge hh)
    obtain ⟨α,hα,hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ν,β,hβ,hβlim⟩ := CompactSpace.tendsto_subseq (E ∘ α)
    let v := α ∘ β
    have hv : Tendsto v atTop atTop := hα.tendsto_atTop.comp hβ.tendsto_atTop
    have hvlim : Tendsto (E ∘ v) atTop (𝓝 ν) := by
      simpa only [v,Function.comp_assoc] using hβlim
    have hu := hupper_along v hv ν hvlim (ε/2) (by positivity)
    obtain ⟨j,hj⟩ := hu.exists
    have hh := hbad (β j)
    change F (α (β j)+2) ≤ (ν:Measure K).real (nonnegativeSet ν)+ε/2 at hj
    linarith [hweak_le ν]
  have hshift : Tendsto (fun n : ℕ => F (n+2)) atTop (𝓝 S) := by
    apply Metric.tendsto_atTop.2
    intro ε he
    have hl := (tendsto_add_atTop_nat 2).eventually (hlow (ε/2) (by positivity))
    have hu := hupper (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and hu)
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := hN n hn
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hF : Tendsto F atTop (𝓝 S) := (tendsto_add_atTop_iff_nat 2).mp hshift
  refine ⟨μ,?_,hμS,?_⟩
  · rw [hμS]
    exact hF
  · intro ν
    rw [hμS]
    exact hweak_le ν

#print axioms weakLimit_component_upper
#print axioms all_compact_component_variational
end GHRAOne
