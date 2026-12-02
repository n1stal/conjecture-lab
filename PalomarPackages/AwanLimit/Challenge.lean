module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Finset
namespace Awan
abbrev Config := Finset ℕ × Multiset ℕ
def base (q : ℕ) := Icc 1 q
def tri (a b c : ℕ) : Multiset ℕ := {a} + {b} + {c}
def triples (q : ℕ) : Finset (Multiset ℕ) :=
  ((base q) ×ˢ (base q) ×ˢ (base q)).image fun v => tri v.1 v.2.1 v.2.2

def configs (q : ℕ) : Finset Config :=
  (((base q).powersetCard 3) ×ˢ triples q).filter fun p => p.2.toFinset ⊆ p.1 ∧ p.2.sum=q

def nu (q : ℕ) := (configs q).card

noncomputable def scaled (q:ℕ) : ℝ := (nu q:ℝ)/(q:ℝ)^2

abbrev Weight (A : Finset ℕ) := (a : ↥A) → Fin 4

def sourceWeights (A : Finset ℕ) : Finset (Weight A) :=
  univ.filter fun w => (∑ a, (w a : ℕ))=3

def source (q:ℕ) : Finset (Σ A : Finset ℕ, Weight A) :=
  ((base q).powersetCard 3).sigma fun A =>
    (sourceWeights A).filter fun w => (∑ a, (w a : ℕ) * (a : ℕ)) = q


end Awan

open scoped Topology
namespace Awan
theorem question4_no_limit :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun q : ℕ => ((source q).card : ℝ) / (q : ℝ)^2)
      Filter.atTop (𝓝 L) := by
  sorry
end Awan
