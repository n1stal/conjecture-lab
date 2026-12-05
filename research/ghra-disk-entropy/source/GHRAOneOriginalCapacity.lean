module
public import GHRAOneEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped BigOperators Classical ENNReal Topology

namespace GHRAOne
variable {K : Set ℂ}

/-- Actual extended logarithmic energy of a probability on K. The true
logarithmic singularity is implemented by decreasing truncations, with
the diagonal value exactly -R at truncation R. On a compact K the log
kernel is bounded above, so this infimum is the extended integral of
log |x-y|, including the value -∞, by monotone convergence. -/
def extendedLogEnergy (μ : Measure K) : EReal :=
  ⨅ R : ℕ, (truncEnergy μ R : EReal)

/-- Supremum over ALL Borel probability measures on the compact K.
This is log c(K) in Ghosh–Ramachandran, Definition 1.1. -/
def maxLogEnergy (K : Set ℂ) : EReal :=
  ⨆ μ : ProbabilityMeasure K, extendedLogEnergy (μ : Measure K)

/-- The actual original logarithmic capacity, exp of the supremal
logarithmic energy, with exp(-∞)=0. -/
def logarithmicCapacity (K : Set ℂ) : ℝ≥0∞ :=
  EReal.exp (maxLogEnergy K)

theorem maxLogEnergy_eq_zero_of_capacityOne (hcap : logarithmicCapacity K = 1) :
    maxLogEnergy K = 0 := by
  apply EReal.exp_strictMono.injective
  rw [EReal.exp_zero]
  exact hcap

theorem extendedLogEnergy_le_trunc (μ : Measure K) (R : ℕ) :
    extendedLogEnergy μ ≤ (truncEnergy μ R : EReal) :=
  iInf_le _ R

theorem extendedLogEnergy_le_max (μ : ProbabilityMeasure K) :
    extendedLogEnergy (μ : Measure K) ≤ maxLogEnergy K := by
  unfold maxLogEnergy
  exact le_iSup (fun ν : ProbabilityMeasure K => extendedLogEnergy (ν : Measure K)) μ

theorem truncEnergy_antitone (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ] :
    Antitone (truncEnergy μ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hi (R : ℕ) :
      Integrable (fun xy : K×K => truncKernel R xy.1 xy.2) (μ.prod μ) :=
    (continuous_truncKernel R).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro R S hRS
  unfold truncEnergy
  exact integral_mono (hi S) (hi R) (fun xy => truncKernel_antitone xy.1 xy.2 hRS)

/-- If a law is point-null and has integrable ordinary logarithmic
kernel, its genuine extended singular energy equals the finite real
energy. Thus no diagonal convention can inflate the capacity. -/
theorem extendedLogEnergy_eq_logEnergy (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ)) :
    extendedLogEnergy μ = (logEnergy μ : EReal) := by
  obtain ⟨B,hB,hupper,htrunc⟩ := exists_kernel_upper hK hne
  have hdiag : ∀ᵐ xy ∂(μ.prod μ), xy.1 ≠ xy.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
    exact Eventually.of_forall (fun x => (μ.ae_ne x).mono fun y hy => Ne.symm hy)
  have hlim : Tendsto (truncEnergy μ) atTop (𝓝 (logEnergy μ)) := by
    unfold truncEnergy logEnergy
    apply tendsto_integral_of_dominated_convergence
      (fun xy : K×K => B+|logKernel xy.1 xy.2|)
    · exact fun R => (continuous_truncKernel R).aestronglyMeasurable
    · exact (integrable_const B).add hint.abs
    · intro R
      filter_upwards [hdiag] with xy hxy
      rw [Real.norm_eq_abs, abs_le]
      have hl := logKernel_le_truncKernel R hxy
      have hu := htrunc R xy.1 xy.2
      constructor
      · linarith [neg_abs_le (logKernel xy.1 xy.2)]
      · linarith [abs_nonneg (logKernel xy.1 xy.2)]
    · filter_upwards [hdiag] with xy hxy
      exact tendsto_const_nhds.congr' ((truncKernel_eventually_eq _ _ hxy).mono (fun _ h => h.symm))
  apply iInf_eq_of_tendsto
  · intro R S hRS
    exact EReal.coe_le_coe_iff.mpr (truncEnergy_antitone hK μ hRS)
  · simpa only [Function.comp_def] using continuous_coe_real_ereal.continuousAt.tendsto.comp hlim

/-- At original capacity one, the genuine supremum is attained by an
actual probability measure and every truncation energy of that law
is nonnegative. This uses compactness and weak continuous energies,
not an external potential-theory theorem. -/
theorem original_capacityOne_maximizer_trunc (hK : IsCompact K)
    (hcap : logarithmicCapacity K = 1) :
    ∃ μ : ProbabilityMeasure K, ∀ R : ℕ, 0 ≤ truncEnergy (μ : Measure K) R := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm : maxLogEnergy K = 0 := maxLogEnergy_eq_zero_of_capacityOne hcap
  have happrox (n : ℕ) :
      ∃ μ : ProbabilityMeasure K,
      ((-(1/((n:ℝ)+1)) : ℝ) : EReal) < extendedLogEnergy (μ : Measure K) := by
    apply lt_iSup_iff.mp
    change ((-(1/((n:ℝ)+1)) : ℝ) : EReal) < maxLogEnergy K
    rw [hm, ← EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))
  choose π hπ using happrox
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq π
  refine ⟨μ,fun R => ?_⟩
  have hlower : Tendsto (fun n : ℕ => -(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
  apply le_of_tendsto_of_tendsto (hlower.comp hφ.tendsto_atTop)
    ((continuous_truncEnergy hK R).continuousAt.tendsto.comp hlim)
  apply Eventually.of_forall
  intro n
  exact (EReal.coe_lt_coe_iff.mp ((hπ (φ n)).trans_le
    (extendedLogEnergy_le_trunc (π (φ n) : Measure K) R))).le

/-- At original capacity one, there is a point-null finite-energy
Borel probability attaining the original extended-energy maximum zero. -/
theorem original_capacityOne_maximizer (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : logarithmicCapacity K = 1) :
    ∃ μ : ProbabilityMeasure K,
      NullSingletonClass (μ : Measure K) ∧
      Integrable (fun xy : K×K => logKernel xy.1 xy.2)
        ((μ : Measure K).prod (μ : Measure K)) ∧
      logEnergy (μ : Measure K) = 0 ∧
      extendedLogEnergy (μ : Measure K) = maxLogEnergy K := by
  obtain ⟨μ,hμ⟩ := original_capacityOne_maximizer_trunc hK hcap
  let ν : Measure K := μ
  letI : IsProbabilityMeasure ν := inferInstance
  obtain ⟨hna,hi,hge⟩ := finite_log_of_trunc_nonneg hK hne ν hμ
  letI : NullSingletonClass ν := hna
  have heq := extendedLogEnergy_eq_logEnergy hK hne ν hi
  have hm := maxLogEnergy_eq_zero_of_capacityOne hcap
  have hm1 : extendedLogEnergy ν ≤ maxLogEnergy K := extendedLogEnergy_le_max μ
  rw [heq, hm, ←EReal.coe_zero] at hm1
  have hz : logEnergy ν = 0 := le_antisymm (EReal.coe_le_coe_iff.mp hm1) hge
  exact ⟨μ,hna,hi,hz,by rw [heq,hz,EReal.coe_zero,hm]⟩

/-- Uniform finite truncation bound at original capacity one.
If no truncation provides the bound, take weak limits of measures
violating successive truncations. The limit violates the original
supremal energy bound on every truncation. -/
theorem original_capacityOne_uniform_trunc (hK : IsCompact K)
    (hcap : logarithmicCapacity K = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ μ : ProbabilityMeasure K,
      truncEnergy (μ : Measure K) R < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm : maxLogEnergy K = 0 := maxLogEnergy_eq_zero_of_capacityOne hcap
  by_contra! hbad
  choose π hπ using hbad
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq π
  have hall (R : ℕ) : ε ≤ truncEnergy (μ : Measure K) R := by
    apply ge_of_tendsto ((continuous_truncEnergy hK R).continuousAt.tendsto.comp hlim)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop R)] with n hn
    exact (hπ (φ n)).trans (truncEnergy_antitone hK (π (φ n) : Measure K) hn)
  have hl : (ε : EReal) ≤ extendedLogEnergy (μ : Measure K) :=
    le_iInf (fun R => EReal.coe_le_coe_iff.mpr (hall R))
  have H := hl.trans (extendedLogEnergy_le_max μ)
  rw [hm,← EReal.coe_zero] at H
  exact (not_le_of_gt hε) (EReal.coe_le_coe_iff.mp H)

/-- The actual original energy capacity one implies the genuine
transfinite-diameter capacity one. The lower bound follows from
finite-energy iid configurations; the upper bound follows from
Fekete empirical measures and the uniform truncation bound. -/
theorem original_capacity_to_transfinite (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : logarithmicCapacity K = 1) : CapacityOne K := by
  obtain ⟨μ,hna,hint,hzero,_⟩ := original_capacityOne_maximizer hK hne hcap
  letI : NullSingletonClass (μ : Measure K) := hna
  have hbound := finiteLogEnergy_le_transfiniteDiameter hK hne (μ : Measure K) hint
  have hp (n : ℕ) : 0 < transfiniteDiameter K n := (hbound n).1
  have hlog0 (n : ℕ) : 0 ≤ Real.log (transfiniteDiameter K n) :=
    hzero ▸ (hbound n).2
  have hloglim : Tendsto (fun n : ℕ => Real.log (transfiniteDiameter K n)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro l hl
      exact Eventually.of_forall (fun n => hl.trans_le (hlog0 n))
    · intro u hu
      obtain ⟨R,hR⟩ := original_capacityOne_uniform_trunc hK hcap (u/4) (by positivity)
      have hrecip : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
        have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
        convert H using 1
        ext n
        norm_num [Function.comp_def,Nat.cast_add]
        <;> ring_nf
      have hRlim : Tendsto (fun n : ℕ => (R:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hrecip.const_mul (R:ℝ)
      filter_upwards [hRlim.eventually_lt_const (show 0 < u/4 by positivity)] with n hn
      obtain ⟨x,hx,_⟩ := exists_fekete hK hne n
      have hF := truncEnergy_fekete_lower hK n R x hx (hp n)
      have ht := hR (empirical n x)
      have hratio : (1:ℝ)/2 ≤ ((n:ℝ)+1)/((n:ℝ)+2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hm := mul_le_mul_of_nonneg_right hratio (hlog0 n)
      linarith [hF,ht,hn]
  unfold CapacityOne
  apply (Real.tendsto_exp_nhds_zero_nhds_one.comp hloglim).congr
  intro n
  exact Real.exp_log (hp n)

/-- Conversely the transfinite-diameter formulation implies the actual
original energy-capacity formulation. This also certifies equivalence of
the two literal hypotheses at the critical capacity. -/
theorem transfinite_to_original_capacity (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) : logarithmicCapacity K = 1 := by
  obtain ⟨μ,hμ⟩ := capacityOne_trunc_equilibrium hK hne hcap
  have hl : (0:EReal) ≤ maxLogEnergy K := by
    apply le_trans _ (extendedLogEnergy_le_max μ)
    apply le_iInf
    intro R
    rw [←EReal.coe_zero]
    exact EReal.coe_le_coe_iff.mpr (hμ R)
  have hu : maxLogEnergy K ≤ 0 := by
    apply iSup_le
    intro ν
    by_contra! hpos
    have hn : ∀ R : ℕ, 0 ≤ truncEnergy (ν : Measure K) R := by
      intro R
      have H := hpos.trans_le (extendedLogEnergy_le_trunc (ν : Measure K) R)
      rw [←EReal.coe_zero] at H
      exact (EReal.coe_lt_coe_iff.mp H).le
    obtain ⟨hna,hi,hge⟩ := finite_log_of_trunc_nonneg hK hne (ν : Measure K) hn
    letI : NullSingletonClass (ν : Measure K) := hna
    have he := extendedLogEnergy_eq_logEnergy hK hne (ν : Measure K) hi
    rw [he, ←EReal.coe_zero] at hpos
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mp hpos))
      (logEnergy_nonpos_of_capacityOne hK hne hcap (ν : Measure K) hi)
  rw [logarithmicCapacity, le_antisymm hu hl, EReal.exp_zero]

theorem original_capacity_iff_transfinite (hK : IsCompact K) (hne : K.Nonempty) :
    logarithmicCapacity K = 1 ↔ CapacityOne K :=
  ⟨original_capacity_to_transfinite hK hne,
    transfinite_to_original_capacity hK hne⟩

end GHRAOne
