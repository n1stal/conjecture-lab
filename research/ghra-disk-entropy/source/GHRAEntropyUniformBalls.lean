module
public import GHRAOneBase
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Metric
open scoped Topology Classical ENNReal
variable {K : Set ℂ}

/-- A point-null finite probability on a compact set has uniformly small
masses of balls of a sufficiently small fixed radius, regardless of center.
The proof uses compact sequential convergence and continuity from above. -/
theorem atomless_uniform_small_balls (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (η : ℝ) (hη : 0<η) :
    ∃ a : ℝ, 0<a ∧ ∀ x:K, μ.real (Metric.ball x a)<η := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_contra! hbad
  choose x hx using fun n : ℕ => hbad (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x₀,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq x
  let U : ℕ → Set K := fun k=>Metric.ball x₀ (1/((k:ℝ)+1))
  have hU (k : ℕ) : MeasurableSet (U k) := Metric.isOpen_ball.measurableSet
  have hrad : Tendsto (fun n : ℕ => 1/(((φ n:ℕ):ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop
  have hmass (k : ℕ) : η≤μ.real (U k) := by
    let b : ℝ := 1/((k:ℝ)+1)
    have hb : 0<b := by positivity
    have hcenter : ∀ᶠ n in atTop, x (φ n)∈Metric.ball x₀ (b/2) :=
      hlim.eventually (Metric.ball_mem_nhds _ (by positivity))
    have hs : ∀ᶠ n in atTop, 1/(((φ n:ℕ):ℝ)+1)<b/2 :=
      hrad.eventually_lt_const (by positivity)
    obtain ⟨n,hnc,hns⟩ := (hcenter.and hs).exists
    have hin : Metric.ball (x (φ n)) (1/(((φ n:ℕ):ℝ)+1)) ⊆ U k := by
      intro y hy
      have hdc : dist (x (φ n)) x₀ < b/2 := Metric.mem_ball.mp hnc
      have hdy : dist y (x (φ n)) < 1/(((φ n:ℕ):ℝ)+1) := Metric.mem_ball.mp hy
      change dist y x₀ < b
      linarith [dist_triangle y (x (φ n)) x₀]
    exact (hx (φ n)).trans (measureReal_mono hin)
  have hUA : Antitone U := by
    intro i j hij
    apply Metric.ball_subset_ball
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hInter : (⋂ k,U k)={x₀} := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hd : 0<dist y x₀ := dist_pos.mpr hne
      obtain ⟨k,hk⟩:=exists_nat_gt (1/dist y x₀)
      have hy' := Metric.mem_ball.mp (Set.mem_iInter.mp hy k)
      change dist y x₀ < 1/((k:ℝ)+1) at hy'
      have h1 := (lt_div_iff₀ (show 0<(k:ℝ)+1 by positivity)).mp hy'
      have h2 := (div_lt_iff₀ hd).mp hk
      nlinarith
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact Set.mem_iInter.mpr fun k=>Metric.mem_ball_self (by positivity)
  have hInf : (⨅ k,μ (U k))=0 := by
    rw [←hUA.measure_iInter (fun k=>(hU k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
      hInter,measure_singleton]
  have hl : ENNReal.ofReal η ≤ ⨅ k,μ (U k) := by
    apply le_iInf
    intro k
    have H := ENNReal.ofReal_le_ofReal (hmass k)
    change ENNReal.ofReal η ≤ ENNReal.ofReal (μ (U k)).toReal at H
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at H
  rw [hInf] at hl
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hη)) hl

end GHRAOne
