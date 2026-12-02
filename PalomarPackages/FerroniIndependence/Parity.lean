module
public import LatticeCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
@[expose] public section
open Finset
namespace FerroniIndependence

noncomputable def Bits (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) :=
    {s : Finset α // s.card = k}

noncomputable instance bitsFintype (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) : Fintype (Bits α k) :=
  inferInstanceAs (Fintype {s : Finset α // s.card=k})

theorem bits_card (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) :
    Nat.card (Bits α k) = (Fintype.card α).choose k := by
  let e : Bits α k ≃ (univ : Finset α).powersetCard k :=
    (Equiv.refl (Finset α)).subtypeEquiv (by intro s; simp)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,card_univ]

theorem bit_sum (α : Type) [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ i : α, if i∈s then 1 else (0:ℕ)) = s.card := by
  simp

theorem parity_sum (α : Type) [Fintype α] [DecidableEq α] (f : α → ℕ) :
    (∑ i, f i) = 2*(∑ i, f i/2) + (univ.filter fun i => f i%2=1).card := by
  rw [← bit_sum]
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [mem_filter,mem_univ,true_and]
  split_ifs with h
  · have hh := Nat.mod_add_div (f i) 2
    omega
  · have hh := Nat.mod_add_div (f i) 2
    have hd := Nat.mod_lt (f i) (by decide : 0<2)
    omega

private theorem sigmaParity_ext {α : Type} [Fintype α] [DecidableEq α] {q:ℕ}
    {j j' : Fin (q+1)} {s : Bits α (2*j.val)} {t : Bits α (2*j'.val)}
    {f : Comp α (q-j.val)} {g : Comp α (q-j'.val)}
    (hj:j=j') (hs:s.val=t.val) (hf:f.val=g.val) :
    (⟨j,(s,f)⟩ : Σ i : Fin (q+1), Bits α (2*i.val) × Comp α (q-i.val)) = ⟨j',(t,g)⟩ := by
  subst j'
  have hst : s=t := Subtype.ext hs
  have hfg : f=g := Subtype.ext hf
  subst t
  subst g
  rfl

noncomputable def parityEquiv (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) :
  Comp α (2*q) ≃ Σ j : Fin (q+1), Bits α (2*j.val) × Comp α (q-j.val) where
  toFun f :=
    let s := univ.filter fun i => f.val i % 2 = 1
    have hh : 2*q = 2*(∑ i, f.val i/2) + s.card := f.prop.symm.trans (parity_sum α f.val)
    let j : Fin (q+1) := ⟨s.card/2,by omega⟩
    ⟨j,⟨⟨s,by dsimp [j]; omega⟩,⟨fun i=>f.val i/2,by dsimp [j]; omega⟩⟩⟩
  invFun z := ⟨fun i => 2*z.2.2.val i + if i∈z.2.1.val then 1 else 0, by
    rw [sum_add_distrib,← mul_sum,bit_sum]
    have h1 := z.2.1.prop
    have h2 := z.2.2.prop
    have hj := z.1.isLt
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp
    simp only [mem_filter,mem_univ,true_and]
    split_ifs with h
    · have hh := Nat.mod_add_div (f.val i) 2; omega
    · have hh := Nat.mod_add_div (f.val i) 2
      have hd := Nat.mod_lt (f.val i) (by decide : 0<2)
      omega
  right_inv z := by
    obtain ⟨j,s,f⟩ := z
    let g : α → ℕ := fun i => 2*f.val i + if i∈s.val then 1 else 0
    have hs : (univ.filter fun i => g i % 2=1)=s.val := by
      ext i
      simp only [mem_filter,mem_univ,true_and,g]
      split_ifs <;> simp_all [Nat.add_mod]
    have hj : (univ.filter fun i => g i % 2=1).card / 2=j.val := by rw [hs,s.prop]; omega
    have hf : (fun i => g i/2)=f.val := by
      funext i
      change (2*f.val i + if i∈s.val then 1 else 0)/2 = f.val i
      split_ifs <;> rw [Nat.mul_add_div (by decide : 0<2)] <;> simp
    dsimp
    apply sigmaParity_ext
    · exact Fin.ext hj
    · exact hs
    · exact hf

theorem comp_even (α : Type) [Fintype α] [DecidableEq α] (q : ℕ) :
    Nat.card (Comp α (2*q)) = ∑ j : Fin (q+1),
      (Fintype.card α).choose (2*j.val) * (Fintype.card α+(q-j.val)-1).choose (q-j.val) := by
  rw [Nat.card_congr (parityEquiv α q),Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply sum_congr rfl
  intro j hj
  rw [← Nat.card_eq_fintype_card,Nat.card_prod,bits_card,comp_card]

end FerroniIndependence
