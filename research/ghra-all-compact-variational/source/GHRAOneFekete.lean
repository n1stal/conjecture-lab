module
public import GHRAOneBase
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import GHRAOneFiniteIID
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Finset
open scoped BigOperators Classical ENNReal Topology

namespace GHRAOne
variable {K : Set ℂ}

theorem diameterProduct_nonneg (n : ℕ) (x : Fin (n+2) → K) :
    0 ≤ diameterProduct n x := by
  unfold diameterProduct
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split <;> positivity

theorem diameterProduct_pos_iff (n : ℕ) (x : Fin (n+2) → K) :
    0 < diameterProduct n x ↔ Function.Injective x := by
  constructor
  · intro hp i j hij
    by_contra hne
    have h : diameterProduct n x = 0 := by
      unfold diameterProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hne,hij]
    linarith
  · intro hinj
    unfold diameterProduct
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, dist_pos.mpr (fun heq => hij (hinj heq))]

theorem continuous_diameterProduct (n : ℕ) :
    Continuous (diameterProduct (K := K) n) := by
  unfold diameterProduct
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  by_cases hij : i = j
  · simp only [hij, if_true]
    exact continuous_const
  · simp only [hij, if_false]
    exact (continuous_apply i).dist (continuous_apply j)

theorem exists_fekete (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ x : Fin (n+2) → K,
      diameterProduct n x = sSup (Set.range (diameterProduct (K := K) n)) ∧
      ∀ y : Fin (n+2) → K, diameterProduct n y ≤ diameterProduct n x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨z,hz⟩ := hne
  letI : Nonempty K := ⟨⟨z,hz⟩⟩
  have H : Nonempty (Fin (n+2) → K) := inferInstance
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_diameterProduct (K:=K) n).continuousOn
  have hm : ∀ y : Fin (n+2) → K, diameterProduct n y ≤ diameterProduct n x :=
    fun y => hx (Set.mem_univ y)
  refine ⟨x, ?_, hm⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,rfl⟩, by rintro _ ⟨y,rfl⟩; exact hm y⟩

def pairLogSum (n : ℕ) (x : Fin (n+2) → K) : ℝ :=
  ∑ i : Fin (n+2), ∑ j : Fin (n+2),
    if i = j then 0 else logKernel (x i) (x j)

theorem log_diameterProduct (n : ℕ) (x : Fin (n+2) → K)
    (hx : Function.Injective x) :
    Real.log (diameterProduct n x) = pairLogSum n x := by
  have hterm (i j : Fin (n+2)) :
      (if i = j then 1 else dist (x i) (x j)) ≠ 0 := by
    by_cases h : i = j
    · simp [h]
    · simp [h, dist_ne_zero.mpr (fun heq => h (hx heq))]
  unfold diameterProduct pairLogSum
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hterm i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (fun j _ => hterm i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h, logKernel]

theorem fekete_log_eq (n : ℕ) (x : Fin (n+2) → K)
    (hx : diameterProduct n x = sSup (Set.range (diameterProduct (K:=K) n)))
    (hi : Function.Injective x) :
    Real.log (transfiniteDiameter K n) =
      pairLogSum n x / (((n:ℝ)+2)*((n:ℝ)+1)) := by
  unfold transfiniteDiameter
  rw [← hx, Real.log_rpow ((diameterProduct_pos_iff n x).mpr hi), log_diameterProduct n x hi]
  ring

theorem fekete_injective_of_pos (n : ℕ) (x : Fin (n+2) → K)
    (hx : diameterProduct n x = sSup (Set.range (diameterProduct (K:=K) n)))
    (hp : 0 < transfiniteDiameter K n) :
    Function.Injective x := by
  apply (diameterProduct_pos_iff n x).mp
  by_contra! h
  have hz : diameterProduct n x = 0 := le_antisymm h (diameterProduct_nonneg n x)
  have he : (1 / (((n:ℝ)+2)*((n:ℝ)+1))) ≠ 0 := by positivity
  rw [transfiniteDiameter, ← hx, hz, Real.zero_rpow he] at hp
  exact (lt_irrefl 0 hp)

/-- Empirical probability with equal weights and possibly repeated support. -/
def empiricalMeasure (n : ℕ) (x : Fin (n+2) → K) : Measure K :=
  Measure.sum (fun i : Fin (n+2) => ((n+2 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i))

theorem empiricalMeasure_univ (n : ℕ) (x : Fin (n+2) → K) :
    empiricalMeasure n x Set.univ = 1 := by
  unfold empiricalMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (a := ((n+2 : ℕ) : ℝ≥0∞)) (by positivity) (by simp)

def empirical (n : ℕ) (x : Fin (n+2) → K) : ProbabilityMeasure K :=
  ⟨empiricalMeasure n x, ⟨empiricalMeasure_univ n x⟩⟩

theorem empirical_integral (n : ℕ) (x : Fin (n+2) → K) (f : K → ℝ) :
    (∫ y, f y ∂(empirical n x : Measure K)) =
      (1 / ((n:ℝ)+2)) * ∑ i : Fin (n+2), f (x i) := by
  change (∫ y, f y ∂empiricalMeasure n x) = _
  unfold empiricalMeasure
  rw [integral_sum_dirac (fun _ => by simp), tsum_fintype, Finset.mul_sum]
  simp [ENNReal.toReal_inv, ENNReal.toReal_add (a := (n:ℝ≥0∞)) (b := 2)
    (by simp) (by simp), ENNReal.toReal_natCast, one_div, smul_eq_mul]

theorem truncEnergy_empirical (hK : IsCompact K) (n R : ℕ) (x : Fin (n+2) → K) :
    truncEnergy (empirical n x : Measure K) R =
      (∑ i : Fin (n+2), ∑ j : Fin (n+2), truncKernel R (x i) (x j)) /
      (((n:ℝ)+2)^2) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : Measure K := (empirical n x : Measure K)
  have h : Integrable (fun xy : K×K => truncKernel R xy.1 xy.2) (μ.prod μ) :=
    (continuous_truncKernel R).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [truncEnergy, integral_prod _ h]
  change (∫ y, (∫ z, truncKernel R y z ∂(empirical n x : Measure K)) ∂(empirical n x : Measure K)) = _
  rw [empirical_integral n x (fun y => ∫ z, truncKernel R y z ∂(empirical n x : Measure K))]
  simp_rw [empirical_integral]
  rw [← Finset.mul_sum]
  field_simp <;> ring

theorem truncSum_ge (n R : ℕ) (x : Fin (n+2) → K) (hi : Function.Injective x) :
    pairLogSum n x - ((n:ℝ)+2)*(R:ℝ) ≤
      ∑ i : Fin (n+2), ∑ j : Fin (n+2), truncKernel R (x i) (x j) := by
  have h (i j : Fin (n+2)) :
      (if i = j then 0 else logKernel (x i) (x j)) +
      (if i = j then -(R:ℝ) else 0) ≤ truncKernel R (x i) (x j) := by
    by_cases hij : i = j
    · subst j
      simp [truncKernel_diag]
    · simp only [hij, if_false, add_zero]
      exact logKernel_le_truncKernel R (fun heq => hij (hi heq))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h i j))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_ofNat] at hsum
  change pairLogSum n x + (((n:ℝ)+2) * (-(R:ℝ))) ≤ _ at hsum
  linarith

theorem truncEnergy_fekete_lower (hK : IsCompact K) (n R : ℕ) (x : Fin (n+2) → K)
    (hx : diameterProduct n x = sSup (Set.range (diameterProduct (K:=K) n)))
    (hp : 0 < transfiniteDiameter K n) :
    ((n:ℝ)+1)/((n:ℝ)+2)*Real.log (transfiniteDiameter K n) -
      (R:ℝ)/((n:ℝ)+2) ≤ truncEnergy (empirical n x : Measure K) R := by
  have hi := fekete_injective_of_pos n x hx hp
  rw [truncEnergy_empirical hK, fekete_log_eq n x hx hi]
  have hs := truncSum_ge n R x hi
  rw [le_div_iff₀ (by positivity)]
  convert hs using 1 <;> field_simp <;> ring

theorem continuous_truncEnergy (hK : IsCompact K) (R : ℕ) :
    Continuous (fun μ : ProbabilityMeasure K => truncEnergy (μ : Measure K) R) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K×K, ℝ) := ⟨_, continuous_truncKernel R⟩
  have h : Continuous (fun μ : ProbabilityMeasure K => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_continuousMap f).comp h

/-- Compactness of actual probability measures on K and the finite
Fekete tuples produce a probability for which ALL true truncated
energies are nonnegative. -/
theorem capacityOne_trunc_equilibrium (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) :
    ∃ μ : ProbabilityMeasure K, ∀ R : ℕ, 0 ≤ truncEnergy (μ : Measure K) R := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  choose x hx hmax using exists_fekete hK hne
  let e : ℕ → ProbabilityMeasure K := fun n => empirical n (x n)
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq e
  refine ⟨μ, fun R => ?_⟩
  have hlog : Tendsto (fun n => Real.log (transfiniteDiameter K n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hcap
  have hp : ∀ᶠ n in atTop, 0 < transfiniteDiameter K n :=
    hcap.eventually_const_lt (by norm_num)
  have hrecip : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1
    ext n
    norm_num [Function.comp_def, Nat.cast_add]
    <;> ring_nf
  have hratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h using 1
    ext n
    norm_num [Function.comp_def, Nat.cast_add]
    <;> ring_nf
  have hR : Tendsto (fun n : ℕ => (R:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hrecip.const_mul (R:ℝ)
  have hb : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)*Real.log (transfiniteDiameter K n) -
      (R:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by simpa using (hratio.mul hlog).sub hR
  apply le_of_tendsto_of_tendsto (hb.comp hφ.tendsto_atTop)
    ((continuous_truncEnergy hK R).continuousAt.tendsto.comp hlim)
  filter_upwards [hφ.tendsto_atTop.eventually hp] with n hn
  exact truncEnergy_fekete_lower hK (φ n) R (x (φ n)) (hx (φ n)) hn

/-- Finite-energy atomless probabilities cannot exceed log(capacity).
The iid finite tuple bound is an expectation of genuine logarithms
off the null collision diagonal. -/
theorem finiteLogEnergy_le_transfiniteDiameter (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ)) :
    ∀ n : ℕ, 0 < transfiniteDiameter K n ∧ logEnergy μ ≤ Real.log (transfiniteDiameter K n) := by
  intro n
  let P : Measure (Fin (n+2) → K) := finiteIID μ (n+2)
  letI : IsProbabilityMeasure P := by unfold P; infer_instance
  have hdiag : ∀ᵐ xy ∂(μ.prod μ), xy.1 ≠ xy.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((isOpen_ne_fun continuous_fst continuous_snd).measurableSet)).mpr
    exact Eventually.of_forall (fun x => (μ.ae_ne x).mono fun y hy => Ne.symm hy)
  have hfinite : ∀ᵐ z ∂P, Function.Injective z := by
    have h : ∀ᵐ z ∂P, ∀ i j : Fin (n+2), i ≠ j → z i ≠ z j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      by_cases hij : i=j
      · simp [hij]
      · filter_upwards [(finite_pair_eval μ i j hij).quasiMeasurePreserving.ae hdiag] with z hz _
        exact hz
    filter_upwards [h] with z hz i j heq
    by_contra hij
    exact hz i j hij heq
  have hI (i j : Fin (n+2)) :
      Integrable (fun z : Fin (n+2)→K => if i=j then 0 else logKernel (z i) (z j)) P := by
    by_cases h : i=j
    · simp [h]
    · simpa [h, Function.comp_def, P] using (finite_pair_eval μ i j h).integrable_comp_of_integrable hint
  have hmean (i j : Fin (n+2)) :
      (∫ z : Fin (n+2)→K, (if i=j then 0 else logKernel (z i) (z j)) ∂P) =
        if i=j then 0 else logEnergy μ := by
    by_cases h : i=j
    · simp [h]
    · simp only [h, if_false]
      change (∫ z : Fin (n+2)→K, (fun xy : K×K => logKernel xy.1 xy.2) (z i,z j) ∂P) =
        (∫ xy : K×K, logKernel xy.1 xy.2 ∂(μ.prod μ))
      exact finite_pair_integral μ i j h _ measurable_logKernel
  have hIall : Integrable (pairLogSum n) P := by
    unfold pairLogSum
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))
  have hsum :
      (∫ z : Fin (n+2)→K, pairLogSum n z ∂P) =
        (((n:ℝ)+2)*((n:ℝ)+1))*logEnergy μ := by
    unfold pairLogSum
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hI _ j), hmean]
    have hh (i : Fin (n+2)) :
        (∑ j : Fin (n+2), if i=j then (0:ℝ) else logEnergy μ) =
          ((n:ℝ)+1)*logEnergy μ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [if_true, add_zero]
      rw [Finset.sum_congr rfl (fun j hj => if_neg (Ne.symm (Finset.ne_of_mem_erase hj)))]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]
    simp_rw [hh]
    simp [nsmul_eq_mul]
    ring
  obtain ⟨x,hx,hmax⟩ := exists_fekete hK hne n
  obtain ⟨z,hz⟩ := hfinite.exists
  have hp0 : 0 < diameterProduct n x :=
    ((diameterProduct_pos_iff n z).mpr hz).trans_le (hmax _)
  have hp : 0 < transfiniteDiameter K n := by
    rw [transfiniteDiameter, ←hx]
    exact Real.rpow_pos_of_pos hp0 _
  refine ⟨hp,?_⟩
  have hxinj := (diameterProduct_pos_iff n x).mp hp0
  have ha : ∀ᵐ z ∂P, pairLogSum n z ≤ pairLogSum n x := by
    filter_upwards [hfinite] with z hz
    rw [← log_diameterProduct n _ hz, ← log_diameterProduct n x hxinj]
    exact Real.log_le_log ((diameterProduct_pos_iff n _).mpr hz) (hmax _)
  have hin := integral_mono_ae hIall (integrable_const _) ha
  rw [hsum, integral_const, probReal_univ, one_smul] at hin
  rw [fekete_log_eq n x hx hxinj, le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using hin

theorem logEnergy_nonpos_of_capacityOne (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ)) :
    logEnergy μ ≤ 0 := by
  have hupper := finiteLogEnergy_le_transfiniteDiameter hK hne μ hint
  have hlog : Tendsto (fun n => Real.log (transfiniteDiameter K n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hcap
  apply ge_of_tendsto hlog
  exact Eventually.of_forall (fun n => (hupper n).2)

end GHRAOne
