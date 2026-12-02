module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false
namespace D5.S3.Combinatorics.Permutation.Verkama62Local

def inversions {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ π j < π i then 1 else 0

def valueGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (((u.val : ℤ) + 1) - ((v.val : ℤ) + 1)) *
    ((((π.symm u).val : ℤ) + 1) - (((π.symm v).val : ℤ) + 1)) < 0
  symm := ⟨by
    intro u v h
    have heq : (((v.val : ℤ) + 1) - ((u.val : ℤ) + 1)) *
        ((((π.symm v).val : ℤ) + 1) - (((π.symm u).val : ℤ) + 1)) =
        (((u.val : ℤ) + 1) - ((v.val : ℤ) + 1)) *
        ((((π.symm u).val : ℤ) + 1) - (((π.symm v).val : ℤ) + 1)) := by ring
    rwa [heq]⟩
  loopless := ⟨by intro u; simp⟩

def standardLadderAdj (i j : ℕ) (b c : Bool) : Prop :=
  (i = j ∧ b ≠ c) ∨ ((i+1 = j ∨ j+1 = i) ∧ b = c)

def HasCartesianLadder {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin r × Bool ↪ Fin n, ∀ a b,
    (valueGraph π).Adj (f a) (f b) ↔ standardLadderAdj a.1.val b.1.val a.2 b.2

end D5.S3.Combinatorics.Permutation.Verkama62Local

set_option autoImplicit false
namespace VerkamaGeneral
open D5.S3.Combinatorics.Permutation.Verkama62Local

/-- For r=k+2≥3, forbidding the induced Cartesian ladder P_r □ K₂ in
a vertex-2-connected permutation inversion graph forces the coefficient
(3r−2)/(2r−2), with additive constant 3. -/
theorem result {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (havoid : ¬ HasCartesianLadder π (k+2))
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (3*k+4)*n ≤ (2*k+2)*inversions π Finset.univ + 6*k+6 := by
  sorry

/-- Arbitrarily large exact equality examples for every forbidden rung length. -/
theorem sharpness (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ π : Equiv.Perm (Fin (2*((k+1)*t))),
      ¬ HasCartesianLadder π (k+2) ∧
      (valueGraph π).Connected ∧
      (∀ v, ((valueGraph π).induce {v}ᶜ).Connected) ∧
      inversions π Finset.univ + 3 = (3*k+4)*t := by
  sorry

end VerkamaGeneral
