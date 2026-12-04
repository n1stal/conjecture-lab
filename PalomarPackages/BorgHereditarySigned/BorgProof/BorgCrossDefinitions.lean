module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Actual finite hereditary set families and cross-intersection (Borg, JCTA 2012).
No weighted or compressed stand-in is used. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators

namespace BorgCross

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def Hereditary (D : Family α) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ D → B ⊆ A → B ∈ D

def Cross (A B : Family α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty

def star (D : Family α) (x : α) : Family α :=
  D.filter (fun A => x ∈ A)

variable [Fintype α]

def M (D : Family α) : ℕ :=
  Finset.univ.sup fun x : α => (star D x).card

lemma star_card_le (D : Family α) (x : α) : (star D x).card ≤ M D := by
  exact Finset.le_sup (f := fun y : α => (star D y).card) (Finset.mem_univ x)

lemma star_subset (D : Family α) (x : α) : star D x ⊆ D :=
  Finset.filter_subset _ _

lemma cross_star (D : Family α) (x : α) : Cross (star D x) (star D x) := by
  intro A hA B hB
  exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2,
    (Finset.mem_filter.mp hB).2⟩⟩

end BorgCross
