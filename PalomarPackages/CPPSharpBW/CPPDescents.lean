module
public import CPPModel
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [Fintype V] [PartialOrder V]

lemma adjacent_swap_lt {p:ℕ} (i:Fin p) {j k:Fin (p+1)} (h:j<k)
    (hne:¬(j=i.castSucc ∧ k=i.succ)) :
    Equiv.swap i.castSucc i.succ j < Equiv.swap i.castSucc i.succ k := by
  by_cases hj:j=i.castSucc
  · subst j
    have hk1:k≠i.castSucc:=ne_of_gt h
    have hk2:k≠i.succ:=fun hh=>hne ⟨rfl,hh⟩
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    have h1 : i.val<k.val:=h
    have h2 : k.val≠i.val+1:=fun hh=>hk2 (Fin.ext hh)
    exact show i.val+1<k.val by omega
  · by_cases hj2:j=i.succ
    · subst j
      have hk2:k≠i.succ:=ne_of_gt h
      have hk1:k≠i.castSucc:=by
        intro e;subst k
        exact (by omega : ¬ i.val+1<i.val) h
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      exact show i.val<k.val by have hh:i.val+1<k.val:=h; omega
    · by_cases hk:k=i.castSucc
      · subst k
        rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hj hj2]
        exact show j.val<i.val+1 by have hh:j.val<i.val:=h;omega
      · by_cases hk2:k=i.succ
        · subst k
          rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hj hj2]
          have hh:j.val<i.val+1:=h
          have h0:j.val≠i.val:=fun ee=>hj (Fin.ext ee)
          exact show j.val<i.val by omega
        · simp only [Equiv.swap_apply_of_ne_of_ne hj hj2,Equiv.swap_apply_of_ne_of_ne hk hk2]
          exact h

noncomputable def swapAdj {p:ℕ} (e:Fin (p+1)≃V) (i:Fin p) : Fin (p+1)≃V :=
  (Equiv.swap i.castSucc i.succ).trans e

omit [Fintype V] [PartialOrder V] in
lemma swapAdj_injective {p:ℕ} (i:Fin p) : Function.Injective (fun e:Fin (p+1)≃V=>swapAdj e i) := by
  intro a b h
  apply Equiv.ext
  intro j
  have hh := congrArg (fun e:Fin (p+1)≃V=>e (Equiv.swap i.castSucc i.succ j)) h
  simpa [swapAdj] using hh

lemma swap_desc_ext (lab:V→ℕ) (hm:Monotone lab) {p:ℕ} {e:Fin (p+1)≃V}
    (he:e∈ext (p+1)) (i:Fin p) (hd:desc lab e i=1) :
    swapAdj e i∈ext (p+1) ∧ desc lab (swapAdj e i) i=0 := by
  classical
  have hd' : lab (e i.succ)<lab (e i.castSucc):=by
    by_contra! h; simp [desc,not_lt.mpr h] at hd
  constructor
  · apply mem_ext.mpr
    intro j k h
    by_cases hcase:j=i.castSucc ∧ k=i.succ
    · obtain ⟨rfl,rfl⟩:=hcase
      simp only [swapAdj,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact fun h=>not_le_of_gt hd' (hm h)
    · exact mem_ext.mp he _ _ (adjacent_swap_lt i h hcase)
  · simp [desc,swapAdj,not_lt.mpr hd'.le]

omit [Fintype V] [PartialOrder V] in
lemma desc_le_one (lab:V→ℕ) {p:ℕ} (e:Fin (p+1)≃V) (i:Fin p) : desc lab e i≤1 := by
  simp [desc]; split <;> omega

theorem descent_mean (lab:V→ℕ) (hm:Monotone lab) (p:ℕ) :
    2*(∑ e∈ext (V:=V) (p+1), des lab e) ≤ p*(ext (V:=V) (p+1)).card := by
  classical
  rw [show (∑ e∈ext (V:=V) (p+1), des lab e)=∑ i:Fin p, ∑ e∈ext (V:=V) (p+1), desc lab e i by
    unfold des; exact sum_comm]
  rw [mul_sum]
  calc
    _ ≤ ∑ _i:Fin p,(ext (V:=V) (p+1)).card := by
      apply sum_le_sum
      intro i hi
      let D := (ext (V:=V) (p+1)).filter (fun e=>desc lab e i=1)
      let A := (ext (V:=V) (p+1)).filter (fun e=>¬ desc lab e i=1)
      have hDA:D.card≤A.card:=by
        apply card_le_card_of_injOn (fun e=>swapAdj e i) _ (swapAdj_injective i).injOn
        intro e he
        have hh:=mem_filter.mp he
        rcases swap_desc_ext lab hm hh.1 i hh.2 with ⟨hs,hs0⟩
        exact mem_filter.mpr ⟨hs,by change ¬ desc lab (swapAdj e i) i=1;omega⟩
      have hsum:D.card=∑ e∈ext (V:=V) (p+1), desc lab e i:=by
        change ((ext (V:=V) (p+1)).filter (fun e=>desc lab e i=1)).card = _
        rw [card_filter]
        apply sum_congr rfl
        intro e he
        have hle:=desc_le_one lab e i
        by_cases h:desc lab e i=1
        · simp [h]
        · have h0:desc lab e i=0:=by omega
          simp [h0]
      have hcards:D.card+A.card=(ext (V:=V) (p+1)).card:=by
        exact card_filter_add_card_filter_not _
      omega
    _ = _ := by simp

#print axioms descent_mean
end
end CPP
