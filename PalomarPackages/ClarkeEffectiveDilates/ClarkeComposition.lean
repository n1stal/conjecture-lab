module
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def Comp (d n:ℕ) := {a:Fin d→ℕ // ∑i,a i=n}

theorem card_comp (d n:ℕ) : Nat.card (Comp d n) = (d+n-1).choose n := by
  let e : Sym (Fin d) n ≃ Comp d n := Sym.equivNatSumOfFintype (Fin d) n
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]

theorem card_comp_shift (d k s:ℕ) :
    Nat.card {a:Fin d→ℕ // (∑i,a i)+s=k} =
      if s≤k then (d+(k-s)-1).choose (k-s) else 0 := by
  split_ifs with h
  · let e : {a:Fin d→ℕ // (∑i,a i)+s=k} ≃ Comp d (k-s) :=
      Equiv.subtypeEquivRight fun a=>by omega
    rw [Nat.card_congr e,card_comp]
  · have hE : IsEmpty {a:Fin d→ℕ // (∑i,a i)+s=k} :=
      ⟨fun a=>by have := a.property; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hE)

end
end ClarkeDilates
