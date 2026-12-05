module
public import EHPUniformComponents
public import EHPUniformOutlierCapacity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace GHRAOne
open Set Filter Polynomial
open scoped Topology Classical

/-- Two points in the compact are more than two units apart, so
the compact cannot lie in any closed unit disk. -/
theorem circleOutlier_not_subset_unitDisk {c D : ℝ} (hc : 0 < c)
    (hD : 2 < D+c) : ∀ a : ℂ, ¬ circleOutlierSet c D ⊆ Metric.closedBall a 1 := by
  intro a hsub
  have hminus : -(c:ℂ) ∈ circleOutlierSet c D :=
    Or.inl (by change ‖-(c:ℂ)‖=c; rw [norm_neg,Complex.norm_of_nonneg hc.le])
  have hplus : (D:ℂ) ∈ circleOutlierSet c D := Or.inr rfl
  have hmin : dist (-(c:ℂ)) a ≤ 1 := hsub hminus
  have hmax : dist (D:ℂ) a ≤ 1 := hsub hplus
  have ht := dist_triangle (D:ℂ) a (-(c:ℂ))
  rw [dist_comm a (-(c:ℂ))] at ht
  have hd : dist (D:ℂ) (-(c:ℂ)) = D+c := by
    rw [dist_eq_norm,sub_neg_eq_add,←Complex.ofReal_add,
      Complex.norm_of_nonneg (by linarith : 0 ≤ D+c)]
  linarith

/-- Stronger form valid even when the optional first-part restriction
of not lying in any closed unit disk is retained. -/
theorem fixed_capacity_many_components_outside_unit_disk {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (t : ℝ) (ht : t < 1) :
    ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧
      Tendsto (transfiniteDiameter K) atTop (𝓝 c) ∧
      (∀ a : ℂ, ¬ K ⊆ Metric.closedBall a 1) ∧
      ∀ᶠ n : ℕ in atTop, ∃ p : Polynomial ℂ, admissible K n p ∧
        t*(n:ℝ) < (componentCount p:ℝ) := by
  obtain ⟨D,hD,hfar,hp⟩ := circleOutlier_many_components hc hc1 t ht
  refine ⟨circleOutlierSet c D,circleOutlier_compact c D,
    circleOutlier_nonempty c D, ?_,circleOutlier_not_subset_unitDisk hc hfar,hp⟩
  exact circleOutlier_transfinite hc (by linarith)

/-- Every fixed positive subunit transfinite diameter admits compact sets
with eventual component fraction exceeding any prescribed t<1. The
compact set is fixed before the degree tends to infinity, and actual
monic polynomials and actual topological components appear. -/
theorem fixed_capacity_many_components {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) (ht : t < 1) :
    ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧
      Tendsto (transfiniteDiameter K) atTop (𝓝 c) ∧
      ∀ᶠ n : ℕ in atTop, ∃ p : Polynomial ℂ, admissible K n p ∧
        t*(n:ℝ) < (componentCount p:ℝ) := by
  obtain ⟨K,hK,hne,hcap,_,hp⟩ :=
    fixed_capacity_many_components_outside_unit_disk hc hc1 t ht
  exact ⟨K,hK,hne,hcap,hp⟩

/-- Negative answer to the transfinite-diameter-only alternative in
Erdős–Herzog–Piranian (1958), p.139 Problem 6. Even at any one fixed
positive capacity below 1, there is no positive relative component-count
gap valid for all compact sets of that capacity. The eventual degree
threshold may depend arbitrarily on K; the counterexample still works
in every sufficiently large degree. -/
theorem no_capacity_only_uniform_gap {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set ℂ, IsCompact K → K.Nonempty →
      Tendsto (transfiniteDiameter K) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop, ∀ p : Polynomial ℂ, admissible K n p →
        (componentCount p : ℝ) ≤ (1-δ)*(n:ℝ) := by
  rintro ⟨δ,hδ,hgap⟩
  obtain ⟨K,hK,hne,hcap,hlarge⟩ :=
    fixed_capacity_many_components hc hc1 (1-δ) (by linarith)
  obtain ⟨n,hn⟩ := (hlarge.and (hgap K hK hne hcap)).exists
  obtain ⟨p,hp,hpcount⟩ := hn.1
  exact (not_le.mpr hpcount) (hn.2 p hp)

/-- The same negative conclusion with the additional disk restriction. -/
theorem no_capacity_only_uniform_gap_outside_unit_disk {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set ℂ, IsCompact K → K.Nonempty →
      Tendsto (transfiniteDiameter K) atTop (𝓝 c) →
      (∀ a : ℂ, ¬ K ⊆ Metric.closedBall a 1) →
      ∀ᶠ n : ℕ in atTop, ∀ p : Polynomial ℂ, admissible K n p →
        (componentCount p : ℝ) ≤ (1-δ)*(n:ℝ) := by
  rintro ⟨δ,hδ,hgap⟩
  obtain ⟨K,hK,hne,hcap,hfar,hlarge⟩ :=
    fixed_capacity_many_components_outside_unit_disk hc hc1 (1-δ) (by linarith)
  obtain ⟨n,hn⟩ := (hlarge.and (hgap K hK hne hcap hfar)).exists
  obtain ⟨p,hp,hpcount⟩ := hn.1
  exact (not_le.mpr hpcount) (hn.2 p hp)

#print axioms fixed_capacity_many_components_outside_unit_disk
#print axioms no_capacity_only_uniform_gap_outside_unit_disk
#print axioms fixed_capacity_many_components
#print axioms no_capacity_only_uniform_gap
end GHRAOne
