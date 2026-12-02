module
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section

namespace UniquePathLabel

open scoped BigOperators

/-- List of labels encountered by a walk, in its direction of traversal. -/
def walkLabels {V : Type*} {G : SimpleGraph V} {A : Type*} (ell : V → V → A) :
    {u v : V} → G.Walk u v → List A
  | _, _, .nil => []
  | u, _, .cons (v := w) _ p => ell u w :: walkLabels ell p

/-- Source definition: real labels on undirected edges; at most one nondecreasing
simple path between any ordered pair of vertices. -/
def GoodLabel {V : Type*} (G : SimpleGraph V) (ell : V → V → ℝ) : Prop :=
  (∀ u v, G.Adj u v → ell u v = ell v u) ∧
  ∀ u v (p q : G.Walk u v), p.IsPath → q.IsPath →
    (walkLabels ell p).Pairwise (· ≤ ·) →
    (walkLabels ell q).Pairwise (· ≤ ·) → p = q

/-- The sum of numbers of 1's in the binary expansions of 0,...,n-1. -/
def binaryWeight (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (Nat.digits 2 i).count 1

/-- The conjectured upper bound from the concluding remarks of
Mehrabian--Mitsche--Prałat, arXiv:1211.2641v1. -/
def PopcountUpper : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ell : V → V → ℝ),
    GoodLabel G ell → Nat.card G.edgeSet ≤ binaryWeight (Fintype.card V)

end UniquePathLabel

namespace UniquePathLabel

abbrev GV (m : ℕ) := ZMod m × Bool

theorem not_popcount_upper : ¬PopcountUpper := by
  sorry

theorem cyclic_unbounded_gap (j : ℕ) (hj : 3 ≤ j) :
    ∃ (G : SimpleGraph (GV (2^j+1))) (ell : GV (2^j+1) → GV (2^j+1) → ℝ),
      GoodLabel G ell ∧
      binaryWeight (Fintype.card (GV (2^j+1)))+(j-2) ≤ Nat.card G.edgeSet := by
  sorry

end UniquePathLabel

namespace UniquePathLabel

theorem cyclic_linear_gap (t : ℕ) :
    ∃ (G : SimpleGraph (GV (9*2^t))) (ell : GV (9*2^t) → GV (9*2^t) → ℝ),
      GoodLabel G ell ∧
      binaryWeight (Fintype.card (GV (9*2^t)))+2^t ≤ Nat.card G.edgeSet := by
  sorry

end UniquePathLabel
