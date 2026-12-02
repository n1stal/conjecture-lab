module
public import ParityWitness
@[expose] public section
namespace GenusTutteStep
open Finset Classical
noncomputable section

theorem parity_common_card (h L:ℕ) (aug p:Bool) :
    Nat.card {e:ParityGround h L aug p // ∀i,e∈parityH h L aug p i} =
      ((if aug then 1 else 0)+(if parityBit (fun _:Fin h=>true)=p then 1 else 0))*L := by
  let e : {e:ParityGround h L aug p // ∀i,e∈parityH h L aug p i} ≃
      ↥(parityMeet h L aug p univ) :=
    (Equiv.refl _).subtypeEquiv (fun x=>by
      change (∀i,x∈parityH h L aug p i) ↔ x∈parityMeet h L aug p univ
      simp)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,parityMeet_full_card]

theorem parity_common_ne {h L:ℕ} (hL:0<L) :
    Nat.card {e:ParityGround h L true false // ∀i,e∈parityH h L true false i} ≠
      Nat.card {e:ParityGround h L true true // ∀i,e∈parityH h L true true i} := by
  rw [parity_common_card,parity_common_card]
  cases parityBit (fun _:Fin h=>true) <;> simp <;> omega

theorem pure_even_no_common {L:ℕ} (x:ParityGround 3 L false false) :
    ¬∀i,x∈parityH 3 L false false i := by
  intro hx
  have he : parityWord x = (fun _:Fin 3=>true) := by
    funext i
    exact mem_parityH.mp (hx i)
  have h := pure_parity x
  rw [he,all_true_parity] at h
  contradiction

#print axioms parity_common_ne
#print axioms pure_even_no_common
end
end GenusTutteStep
