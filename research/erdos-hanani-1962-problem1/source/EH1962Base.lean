module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Signs at the positive indices, as in Erdős–Hanani (1962). -/
def Signed (ε : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → ε n = -1 ∨ ε n = 1

/-- The actual n-th signed partial sum (index zero is unused). -/
def partialSum (a ε : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, ε k * a k

/-- Their (C₁)-mean, the arithmetic mean of the first n signed partial sums. -/
def cesaro (a ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, partialSum a ε k) / (n : ℝ)

/-- Their full set of finite real C₁-attainable points. -/
def attainable (a : ℕ → ℝ) : Set ℝ :=
  {L | ∃ ε : ℕ → ℝ, Signed ε ∧ Tendsto (cesaro a ε) atTop (𝓝 L)}

/-- The strict positive-index two-sided neighborhood 0 < |k-n| < r.
The ceiling bound merely makes the finite sum explicit. -/
def nearSum (a : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 (n + ⌈r⌉₊)).filter
    (fun k => k ≠ n ∧ |(k : ℝ) - (n : ℝ)| < r), |a k|

/-- The actual sufficient condition (25) in Theorem 3, printed p.7. -/
def IsolatedDominance (a : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 1 ≤ f n ∧ f n ≤ n) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      |a n| - nearSum a n (f n) > η * (n : ℝ) / f n

/-- The actual sufficient condition (35) in Corollary 4, printed p.9,
interpreting the sum over valid positive indices. -/
def RelativeDominance (a : ℕ → ℝ) : Prop :=
  ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ 0 < η₂ ∧ ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n ∧ 1 ≤ n ∧ |a n| > (1 + η₁) * nearSum a n (η₂ * (n : ℝ) / |a n|)

end ErdosHanani1962
