module
public import Evaluate
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section
namespace LWWField
open Finset
open scoped BigOperators
noncomputable section
open Classical
variable {E X:Type*} [Fintype E] [DecidableEq E] [Fintype X]

abbrev NestedChain (E:Type*) (k:ℕ) := {C:Fin k→Finset E // Monotone C}
instance (k:ℕ) : Fintype (NestedChain E k) := by
  unfold NestedChain
  exact Fintype.ofFinite _

omit [DecidableEq E] in
theorem stageSet_mono {k:ℕ}(l:E→Fin (k+1)) : Monotone (stageSet l) := by
  intro i j hij e he
  simp only [stageSet,mem_filter,mem_univ,true_and] at he ⊢
  exact he.trans (Nat.add_le_add_right (Fin.le_def.mp hij) _)

def membershipLength {k:ℕ}(C:NestedChain E k)(e:E):Fin (k+1) :=
  ⟨(univ.filter (fun i:Fin k=>e∈C.val i)).card,by
    have h := card_le_univ (univ.filter fun i:Fin k=>e∈C.val i)
    simp only [Fintype.card_fin] at h
    omega⟩

omit [Fintype E] in
theorem membership_iff_terminal {k:ℕ}(C:NestedChain E k)(e:E)(i:Fin k) :
    e∈C.val i ↔ k≤i.val+(membershipLength C e).val := by
  constructor
  · intro hi
    have hs : Ici i⊆univ.filter (fun j:Fin k=>e∈C.val j) := by
      intro j hj; exact mem_filter.mpr ⟨mem_univ _,C.property (mem_Ici.mp hj) hi⟩
    have hc := card_le_card hs
    rw [Fin.card_Ici] at hc
    change k-i.val≤(membershipLength C e).val at hc
    omega
  · intro h
    by_contra hi
    have hs : univ.filter (fun j:Fin k=>e∈C.val j)⊆Ioi i := by
      intro j hj
      apply mem_Ioi.mpr
      by_contra! hle
      exact hi (C.property hle (mem_filter.mp hj).2)
    have hc := card_le_card hs
    rw [Fin.card_Ioi] at hc
    change (membershipLength C e).val≤k-1-i.val at hc
    omega

theorem membership_stage_length {k:ℕ}(l:E→Fin (k+1))(e:E) :
    membershipLength ⟨stageSet l,stageSet_mono l⟩ e=l e := by
  apply Fin.ext
  change (univ.filter (fun i:Fin k=>e∈stageSet l i)).card=(l e).val
  by_cases h:(l e).val=0
  · rw [h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_filter.mp hi).2
    simp only [stageSet,mem_filter,mem_univ,true_and,h,add_zero] at hm
    omega
  · let a : Fin k := ⟨k-(l e).val,by omega⟩
    have he : univ.filter (fun i:Fin k=>e∈stageSet l i)=Ici a := by
      ext i
      simp only [mem_filter,mem_univ,true_and,stageSet,mem_Ici,Fin.le_def]
      change (k≤i.val+(l e).val) ↔ k-(l e).val≤i.val
      omega
    rw [he,Fin.card_Ici]
    change k-(k-(l e).val)=(l e).val
    omega

def chainEquiv (k:ℕ) : (E→Fin (k+1)) ≃ NestedChain E k where
  toFun l := ⟨stageSet l,stageSet_mono l⟩
  invFun C := membershipLength C
  left_inv l := funext (membership_stage_length l)
  right_inv C := by
    apply Subtype.ext
    funext i
    ext e
    simp only [stageSet,mem_filter,mem_univ,true_and]
    exact (membership_iff_terminal C e i).symm

@[simp] theorem chainEquiv_val {k:ℕ}(l:E→Fin (k+1)) :
    ((chainEquiv k) l).val=stageSet l := rfl

theorem stage_card_sum {k:ℕ}(l:E→Fin (k+1)) :
    (∑ i:Fin k,(stageSet l i).card)=∑ e:E,(l e).val := by
  have hstage (i:Fin k) : (stageSet l i).card=∑ e:E,if e∈stageSet l i then 1 else 0 := by
    simp [stageSet]
  simp_rw [hstage]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he := congrArg Fin.val (membership_stage_length l e)
  change (univ.filter (fun i:Fin k=>e∈stageSet l i)).card=(l e).val at he
  simpa using he

def setCount (P:E→X→Prop)(S:Finset E):ℕ :=
  (@Finset.filter X (fun x=>∀e∈S,P e x) (Classical.decPred _) univ).card

omit [DecidableEq E] in
lemma setCount_stage {k:ℕ}(P:E→X→Prop)(l:E→Fin (k+1))(i:Fin k) :
    setCount P (stageSet l i)=stageCount P l i := by
  unfold setCount stageCount
  congr 1

def literalValue (P:E→X→Prop)(k:ℕ):ℤ :=
  ∑ C : NestedChain E k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card) *
    ∏ i:Fin k,(setCount P (C.val i):ℤ)

theorem literal_eq_chainValue (P:E→X→Prop)(k:ℕ) :
    literalValue P k=chainValue P k := by
  unfold literalValue chainValue
  rw [← (chainEquiv (E:=E) k).sum_comp]
  apply sum_congr rfl
  intro l _
  simp only [chainEquiv_val,stage_card_sum,setCount_stage]

theorem literal_suffix_count (P:E→X→Prop)(k:ℕ) :
    literalValue P k=(tupleCount P k:ℤ) :=
  (literal_eq_chainValue P k).trans (evaluate_suffix_parity P k)

#print axioms literal_suffix_count
end
end LWWField
