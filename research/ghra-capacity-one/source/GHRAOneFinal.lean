module
public import GHRAOneComponents
public import GHRAOneEquilibrium
public import GHRAOneOriginalCapacity
public import GHRAOneBump
public import GHRAOneIsolation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology

variable {K : Set ℂ}

/-- For every compact of capacity one, for every positive defect tolerance,
every sufficiently large degree has a genuine actual monic polynomial,
with all roots in the compact, whose literal component count meets the
prescribed fraction of its degree. -/
theorem capacityOne_many_components (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ p : Polynomial ℂ, admissible K n p ∧
      (1-ε)*(n : ℝ) ≤ (componentCount p : ℝ) := by
  obtain ⟨μ,hμ⟩ := capacityOne_equilibrium hK hne hcap
  let δ : ℝ := min (ε/4) (1/4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1/2 := (show δ ≤ (1:ℝ)/4 from min_le_right _ _).trans_lt (by norm_num)
  have hδ2 : 1-ε ≤ 1-2*δ := by
    have h := (show δ ≤ ε/4 from min_le_left _ _)
    linarith
  obtain ⟨σ,hσ⟩ := equilibrium_positiveLaw hK hμ hδ
  filter_upwards [positiveLaw_many_isolated hK hσ hδ hδ1] with n hn
  obtain ⟨x,good,r,hr,hgood,hsep,hcircle⟩ := hn
  refine ⟨rootPolynomial x,rootPolynomial_admissible x,?_⟩
  have hc : (good.card : ℝ) ≤ (componentCount (rootPolynomial x) : ℝ) := by
    exact_mod_cast isolated_roots_component_lower x good r hr hsep hcircle
  exact (mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg n)).trans (hgood.trans hc)

/-- The actual extremal connected-component ratio converges to one,
rather than merely having limsup one. Capacity is the literal limit of
the transfinite-diameter sequence, and the denominator is the degree. -/
theorem capacityOne_component_ratio (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) :
    Tendsto (fun n : ℕ => (maxComponentCount K n : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hev := capacityOne_many_components hK hne hcap (ε/2) (by positivity)
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hev.and hpos)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨⟨p,hp,hcount⟩,hn1⟩ := hN n hn
  have hnpos : 0 < n := Nat.succ_le_iff.mp hn1
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hmax : (componentCount p : ℝ) ≤ (maxComponentCount K n : ℝ) := by
    exact_mod_cast componentCount_le_max hp
  have hupper : (maxComponentCount K n : ℝ)/(n : ℝ) ≤ 1 :=
    (div_le_iff₀ hnR).mpr (by simpa only [one_mul] using
      (show (maxComponentCount K n : ℝ) ≤ n from by
        exact_mod_cast maxComponentCount_le hne n))
  have hlower : 1-ε/2 ≤ (maxComponentCount K n : ℝ)/(n : ℝ) :=
    (le_div_iff₀ hnR).mpr (hcount.trans hmax)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

/-- Original logarithmic-energy capacity normalization as used in
the Ghosh–Ramachandran problem. The bridge is established from the
literal extended truncated log-energy maximum, rather than assumed. -/
theorem original_capacityOne_component_ratio (hK : IsCompact K)
    (hne : K.Nonempty) (hcap : logarithmicCapacity K = 1) :
    Tendsto (fun n : ℕ => (maxComponentCount K n : ℝ)/(n : ℝ)) atTop (𝓝 1) :=
  capacityOne_component_ratio hK hne (original_capacity_to_transfinite hK hne hcap)

#print axioms capacityOne_many_components
#print axioms capacityOne_component_ratio
#print axioms original_capacityOne_component_ratio
end GHRAOne
