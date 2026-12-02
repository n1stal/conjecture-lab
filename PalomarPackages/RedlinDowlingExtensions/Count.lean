module
public import Encode
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace DowlingExtensions
open Finset
noncomputable section
theorem support_fiber_card {n : ℕ} (s : Finset (Fin n)) :
    Nat.card {v:Vec n // supp v=s} = 2^s.card := by
  classical
  let e : {v:Vec n // supp v=s} ≃ (↥s → {x:ZMod 3 // x≠0}) :=
    { toFun := fun v i=>⟨v.val i,(mem_supp _ _).mp (v.property.symm ▸ i.property)⟩
      invFun := fun f=>⟨fun i=>if h:i∈s then (f ⟨i,h⟩).val else 0,by
        ext i
        rw [mem_supp]
        by_cases hi:i∈s
        · simp [hi,(f ⟨i,hi⟩).property]
        · simp [hi]⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        by_cases hi:i∈s
        · simp [hi]
        · have hv : v.val i=0 := by
            by_contra h
            exact hi (v.property ▸ (mem_supp _ _).mpr h)
          simp [hi,hv]
      right_inv := by intro f; funext i; apply Subtype.ext; simp [i.property] }
  rw [Nat.card_congr e]
  let : Fintype {x:ZMod 3 // x≠0} := Fintype.ofFinite _
  let : Fintype ↥s := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe]
  have hc : Nat.card {x:ZMod 3 // x≠0}=2 := by
    let e : {x:ZMod 3 // x≠0} ≃ Fin 2 :=
      { toFun := fun x=>if x.val=1 then 0 else 1
        invFun := fun i=>if i=0 then ⟨1,by decide⟩ else ⟨2,by decide⟩
        left_inv := by
          intro x
          apply Subtype.ext
          have h : x.val=1 ∨ x.val=2 := (show ∀ x:ZMod 3,x≠0→x=1∨x=2 by decide) _ x.property
          rcases h with h|h <;> simp [h,show (2:ZMod 3)≠1 by decide]
        right_inv := by intro i; fin_cases i <;> decide }
    rw [Nat.card_congr e,Nat.card_fin]
  rw [← Nat.card_eq_fintype_card,hc]
theorem pairVec_card_le {n : ℕ} {p : Fin n} (s : PairSupport p) :
    Nat.card (PairVec s) ≤ 2^s.val.card+2^(n-s.val.card) := by
  classical
  let f : PairVec s → {x:Vec n//supp x=s.val} ⊕ {x:Vec n//supp x=s.valᶜ} :=
    fun x=>if h:supp x.val=s.val then .inl ⟨x.val,h⟩ else .inr ⟨x.val,x.property.resolve_left h⟩
  have hi : Function.Injective f := by
    intro x y h
    unfold f at h
    split at h <;> split at h <;> simp_all
    all_goals apply Subtype.ext; assumption
  have hb := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sum,support_fiber_card,support_fiber_card,card_compl,Fintype.card_fin] at hb
  exact hb
theorem pairOption_bound {n : ℕ} {p : Fin n} (s : PairSupport p) :
    Nat.card (Option (PairVec s)) ≤ 2^(max s.val.card (n-s.val.card)+2) := by
  classical
  let : Fintype (PairVec s) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
  have h := pairVec_card_le s
  have h1 : 2^s.val.card ≤ 2^(max s.val.card (n-s.val.card)) := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have h2 : 2^(n-s.val.card) ≤ 2^(max s.val.card (n-s.val.card)) := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have h3 : 0<2^(max s.val.card (n-s.val.card)) := Nat.two_pow_pos _
  rw [pow_add]
  omega
def exponent {n : ℕ} (p : Fin n) : ℕ :=
    2^n + ∑ s : PairSupport p, (max s.val.card (n-s.val.card)+2)
theorem closed_count {n : ℕ} (p : Fin n) :
    Nat.card {B:Set (Vec n)//Closed B} ≤ 2^(exponent p) := by
  classical
  let : Fintype (FullVec n) := Fintype.ofFinite _
  let : Fintype (PairSupport p) := Fintype.ofFinite _
  let (s : PairSupport p) : Fintype (PairVec s) := Fintype.ofFinite _
  have h := Nat.card_le_card_of_injective (encode p) (encode_injective p)
  rw [Nat.card_eq_fintype_card (α:=Set (FullVec n) × ((s:PairSupport p) → Option (PairVec s))),
    Fintype.card_prod,Fintype.card_set,Fintype.card_pi] at h
  have hf : Fintype.card (FullVec n)=2^n := by
    rw [← Nat.card_eq_fintype_card,support_fiber_card,card_univ,Fintype.card_fin]
  rw [hf] at h
  apply h.trans
  unfold exponent
  rw [pow_add,← prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul_left
  have hh : (∏ i : PairSupport p, Fintype.card (Option (PairVec i))) ≤
      ∏ i : PairSupport p, 2^(max i.val.card (n-i.val.card)+2) := by
    exact Finset.prod_le_prod₀ (s:=univ) (fun _ _=>Nat.zero_le _) (fun i _=>by
      rw [← Nat.card_eq_fintype_card]
      exact pairOption_bound i)
  convert hh using 1
  congr
  apply Subsingleton.elim
end
end DowlingExtensions
