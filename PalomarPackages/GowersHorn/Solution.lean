module
public import HornSingleMain

@[expose] public section
namespace HornSingle
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem palomar_main_result (B : α→Finset α)
    (hn : ∃ A, Valid B A ∧ A.Nonempty) :
    ∃ x : α, (∃ A∈family B,x∈A) ∧
      (family B).card≤2*(withBit (family B) x).card :=
  gowers_one_disjunction B hn

theorem palomar_core_balance (B : α→Finset α) (C : Finset α)
    (hC : Valid B C) (hc : C.Nonempty)
    (hmin : ∀ A, Valid B A → A.Nonempty → A⊆C → A=C) :
    C.card*(family B).card≤2*(∑ x∈C,(withBit (family B) x).card) :=
  minimal_core_balance B C hC hc hmin
#print axioms palomar_main_result
#print axioms palomar_core_balance
end HornSingle
