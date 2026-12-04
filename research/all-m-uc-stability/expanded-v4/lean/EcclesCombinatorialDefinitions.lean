import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual finite-family definitions and exact colex weight. -/

namespace EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

abbrev Family (α : Type*) := Finset (Finset α)

def weight (B : Family α) : ℕ := ∑ A ∈ B, A.card

/-- Root-specific families use the *whole* rooted interval, not just
membership of the root element. -/
def RootAt (B : Family α) (A : Finset α) (i : α) : Prop :=
  i∈A ∧ ∀ X : Finset α, X⊆A → i∈X → X∈B

def rootFamily (B : Family α) (i : α) : Family α :=
  by
    classical
    exact B.filter (fun A => RootAt B A i)

def SimplyRooted (B : Family α) : Prop :=
  ∀ A∈B, A.Nonempty → ∃ i : α, RootAt B A i

def IsLower (D : Family α) : Prop :=
  ∀ A∈D, ∀ X⊆A, X∈D

def FullShadow (B : Family α) (A : Finset α) : Prop :=
  ∀ i∈A, A.erase i ∈ B

def fullShadowRows (B : Family α) : Family α :=
  by
    classical
    exact B.filter (FullShadow B)

/-- Total weight of the first m binary integers, i.e. the first m sets
in colex order on an adequate ground set. All displayed bit indices
beyond Nat.log2 m are zero for these integers. -/
def colexWeight (m : ℕ) : ℕ :=
  ∑ j ∈ range m, ( (range (Nat.log2 m + 1)).filter
      (fun i => Nat.testBit j i = true)).card

/-- A genuine Boolean subcube with every element of fixedOne present,
the free coordinates arbitrary, and all other coordinates absent. -/
def cube (fixedOne free : Finset α) : Family α :=
  free.powerset.image (fun A => fixedOne ∪ A)

end
end EcclesDimensionFree
