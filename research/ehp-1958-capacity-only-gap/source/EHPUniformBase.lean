module
public import GHRAOneBase
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace GHRAOne
open Set Filter
open scoped Topology Classical BigOperators

/-- The literal circle of radius c about the origin. -/
def circleSet (c : ℝ) : Set ℂ := {z | ‖z‖ = c}

def unitCircleSet : Set ℂ := circleSet 1

/-- A circle and a single far real point, as one fixed compact. -/
def circleOutlierSet (c D : ℝ) : Set ℂ :=
  circleSet c ∪ {(D : ℂ)}

theorem circleSet_compact (c : ℝ) : IsCompact (circleSet c) := by
  simpa [circleSet, Metric.sphere, dist_zero_right] using
    (isCompact_sphere (0 : ℂ) c)

theorem circleSet_nonempty {c : ℝ} (hc : 0 ≤ c) : (circleSet c).Nonempty := by
  refine ⟨(c : ℂ), ?_⟩
  simp [circleSet, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

theorem unitCircle_compact : IsCompact unitCircleSet := circleSet_compact 1

theorem unitCircle_nonempty : unitCircleSet.Nonempty := circleSet_nonempty zero_le_one

theorem circleOutlier_compact (c D : ℝ) : IsCompact (circleOutlierSet c D) :=
  (circleSet_compact c).union isCompact_singleton

theorem circleOutlier_nonempty (c D : ℝ) : (circleOutlierSet c D).Nonempty :=
  ⟨(D : ℂ), Or.inr (Set.mem_singleton _)⟩

/-- Ordered pair gap product for arbitrary finite complex tuples.
This is exactly the product underlying the verified transfinite
diameter definition, without the subtype restriction. -/
def orderedGapProduct {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else dist (x i) (x j)

theorem orderedGapProduct_eq_diameterProduct {K : Set ℂ}
    (n : ℕ) (x : Fin (n+2) → K) :
    orderedGapProduct (fun i => (x i : ℂ)) = diameterProduct n x := rfl

theorem orderedGapProduct_nonneg {n : ℕ} (x : Fin n → ℂ) :
    0 ≤ orderedGapProduct x := by
  unfold orderedGapProduct
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split <;> positivity

end GHRAOne
