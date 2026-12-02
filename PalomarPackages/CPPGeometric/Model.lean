module
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
open Finset Set
namespace CPPGeometric

/-- The unit cube with its all-ones corner removed by the hyperplane of sum d-1. -/
def Q (d:ℕ) : Set (Fin d→ℝ) :=
  {x | (∀ i, 0≤x i ∧ x i≤1) ∧ ∑ i, x i ≤ (d:ℝ)-1}

/-- The integer vertices of the proposed polytope. -/
def V (d:ℕ) : Set (Fin d→ℝ) :=
  {x | (∀ i, x i=0 ∨ x i=1) ∧ ∑ i, x i ≤ (d:ℝ)-1}

/-- Coordinatewise downward closure inside the nonnegative orthant. -/
def Antiblocking (d:ℕ) (P:Set (Fin d→ℝ)) : Prop :=
  (∀ x∈P, ∀ i, 0≤x i) ∧
  ∀ x∈P, ∀ y:Fin d→ℝ, (∀ i, 0≤y i ∧ y i≤x i)→y∈P

/-- Literal integer lattice points in the m-fold dilation of Q. -/
def Lattice (d m:ℕ) :=
  {z : Fin d→ℤ // ∃ x∈Q d, ∀ i, (z i:ℝ)=(m:ℝ)*x i}

noncomputable def Ehr (d m:ℕ) : ℕ := Nat.card (Lattice d m)

/-- The exact shifted normalization in Chan–Pak–Panova (9.1). -/
noncomputable def normalized (d t:ℕ) : ℚ := (Ehr d (t-1):ℚ)/(t:ℚ)^d

end CPPGeometric
