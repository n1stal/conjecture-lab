module
public import Suffix
@[expose] public section
namespace LWWField
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X]

def stageSet {k:ℕ} (l:E→Fin (k+1))(i:Fin k) : Finset E :=
  univ.filter (fun e=>k≤i.val+(l e).val)

def stageOK (P:E→X→Prop){k:ℕ}(l:E→Fin (k+1))(i:Fin k)(x:X) : Prop :=
  ∀ e∈stageSet l i, P e x

def stageCount (P:E→X→Prop){k:ℕ}(l:E→Fin (k+1))(i:Fin k) : ℕ :=
  (univ.filter (stageOK P l i)).card

def chainValue (P:E→X→Prop)(k:ℕ) : ℤ :=
  ∑ l:E→Fin (k+1), (-1:ℤ)^(∑ e:E,(l e).val) *
    ∏ i:Fin k,(stageCount P l i:ℤ)

def goodTuple (P:E→X→Prop){k:ℕ}(x:Fin k→X) : Prop :=
  ∀e:E, Even (suffixLength P x e)

def tupleCount (P:E→X→Prop)(k:ℕ) : ℕ :=
  (univ.filter (goodTuple P (k:=k))).card

omit [DecidableEq E] in
theorem stageCount_sum (P:E→X→Prop){k:ℕ}(l:E→Fin (k+1))(i:Fin k) :
    (stageCount P l i:ℤ)=∑x:X,if stageOK P l i x then 1 else 0 := by
  simp [stageCount]

omit [DecidableEq E] [Fintype X] in
theorem stage_iff_suffix (P:E→X→Prop){k:ℕ}(l:E→Fin (k+1))(x:Fin k→X) :
    (∀i,stageOK P l i (x i)) ↔ (∀e,suffixOK P x e (l e).val) := by
  simp only [stageOK,stageSet,mem_filter,mem_univ,true_and,suffixOK]
  constructor
  · intro h e i hi; exact h i e hi
  · intro h i e hi; exact h e i hi

theorem prod_indicator {ι:Type*} [Fintype ι] (P:ι→Prop) :
    (∏ i:ι,if P i then (1:ℤ) else 0) = if ∀i,P i then 1 else 0 := by
  classical
  by_cases h:∀i,P i
  · simp [h]
  · obtain ⟨j,hj⟩:=not_forall.mp h
    have hz : (∏ i:ι,if P i then (1:ℤ) else 0)=0 :=
      prod_eq_zero (mem_univ j) (ite_eq_right hj)
    simp [hz,h]

omit [DecidableEq E] [Fintype X] in
theorem stage_sign_product (P:E→X→Prop){k:ℕ}(l:E→Fin (k+1))(x:Fin k→X) :
    (-1:ℤ)^(∑ e:E,(l e).val) * (∏ i:Fin k,if stageOK P l i (x i) then 1 else 0) =
      ∏ e:E,if suffixOK P x e (l e).val then (-1:ℤ)^(l e).val else 0 := by
  rw [prod_indicator]
  by_cases h : ∀ e,suffixOK P x e (l e).val
  · have hs := (stage_iff_suffix P l x).mpr h
    rw [ite_eq_left hs,mul_one,←prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro e _
    rw [ite_eq_left (h e)]
  · have hs : ¬∀i,stageOK P l i (x i) := fun ht=>h ((stage_iff_suffix P l x).mp ht)
    rw [ite_eq_right hs,mul_zero]
    obtain ⟨e,he⟩:=not_forall.mp h
    exact (prod_eq_zero (mem_univ e) (ite_eq_right he)).symm

theorem evaluate_suffix_parity (P:E→X→Prop)(k:ℕ) :
    chainValue P k = (tupleCount P k:ℤ) := by
  classical
  unfold chainValue
  simp_rw [stageCount_sum]
  simp_rw [Fintype.prod_sum]
  simp_rw [mul_sum,stage_sign_product]
  rw [sum_comm]
  rw [show (tupleCount P k:ℤ) = ∑ x:Fin k→X,if goodTuple P x then 1 else 0 from by simp [tupleCount]]
  apply sum_congr rfl
  intro x _
  rw [←Fintype.prod_sum (fun e (l:Fin (k+1))=>if suffixOK P x e l.val then (-1:ℤ)^l.val else 0)]
  calc
    _ = ∏ e:E,if Even (suffixLength P x e) then (1:ℤ) else 0 := by
      apply prod_congr rfl
      intro e _
      exact suffix_sum P x e
    _ = _ := by
      by_cases h:goodTuple P x
      · have ht:∀e:E,Even (suffixLength P x e):=h
        simp [h,ht]
      · obtain ⟨e,he⟩:=not_forall.mp (show ¬∀e:E,Even (suffixLength P x e) from h)
        have hz : (∏ e:E,if Even (suffixLength P x e) then (1:ℤ) else 0)=0 :=
          prod_eq_zero (mem_univ e) (ite_eq_right he)
        simp [h,hz]

#print axioms evaluate_suffix_parity
end
end LWWField
