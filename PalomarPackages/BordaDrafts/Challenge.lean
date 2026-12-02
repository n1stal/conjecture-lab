module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Borda
open Finset
/-- Each good is identified with the zero-based time of its allocation.
The bundles are the fibres of an arbitrary word of length m on n letters. -/
structure Draft (n m : Nat) where
  bundle : Fin n → Finset Nat
  disjoint : ∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)
  cover : univ.biUnion bundle = range m

namespace Draft
variable {n m : Nat} (D : Draft n m)

/-- A positive-Borda profile gives each agent every integer score 1,...,m
exactly once on the goods. Labelling each good by its actual pick time,
the second condition states exactly that every pick maximizes that agent's
score over the remaining goods. -/
def Sincere (v : Fin n → Nat → Nat) : Prop :=
  (∀ i, Set.BijOn (v i) (range m : Finset Nat) (Icc 1 m : Finset Nat)) ∧
  ∀ i p, p ∈ D.bundle i → ∀ t < m, p < t → v i t < v i p

/-- Fair under every simultaneous profile of genuine positive Borda
bijections which induces the draft (goods named by their pick times). -/
def ProfilesUniversal : Prop :=
  ∀ v, D.Sincere v → ∀ i j : Fin n, i ≠ j → ∀ x ∈ D.bundle j,
    ∑ t ∈ (D.bundle j).erase x, v i t ≤ ∑ t ∈ D.bundle i, v i t

/-- Two permutations. If the second occurrence is at q, the first must
be no later than m-q (zero-based positions). -/
def EvenShape : Prop :=
  ∀ i, ∃ p q : Nat, D.bundle i = {p,q} ∧ p < n ∧ n ≤ q ∧ p+q ≤ m

/-- A singleton starts; the other agents appear once in the rest of the
first round, then in exactly the reverse order. -/
def OddShape : Prop :=
  (∃ i, D.bundle i = {0}) ∧ ∀ i, D.bundle i = {0} ∨
    ∃ p q : Nat, D.bundle i = {p,q} ∧ 0 < p ∧ p < n ∧ n ≤ q ∧ p+q = m

/-- The two clauses together, for every number of agents and every draft. -/
theorem conjecture_4_4 (hn : 3 ≤ n) :
    (m = 2*n → (D.ProfilesUniversal ↔ D.EvenShape)) ∧
    (m+1 = 2*n → (D.ProfilesUniversal ↔ D.OddShape))  := by
  sorry

/-- Exact number of labelled universal fixed-order drafts for each maximal length,
with universality quantified over sincere Borda profiles. -/
theorem conjecture_4_4_counts {n : Nat} (hn : 3 ≤ n) :
    Nat.card {D : Borda.Draft n (2*n) // D.ProfilesUniversal} = n.factorial * 2^(n-1) ∧
    Nat.card {D : Borda.Draft n (2*n-1) // D.ProfilesUniversal} = n.factorial := by
  sorry

end Draft
end Borda
