module
public import StateModel
@[expose] public section
namespace LWWAlgebra
open Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

theorem mergeOK_reassoc (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)
    (m:ℕ)(odd:Bool)(a b c:RawState E m)
    (_ha:Valid M U m odd a)(hb:Valid M U m odd b)(hc:Valid M U m odd c)
    (hab:MergeOK M U m odd a b)(hleft:MergeOK M U m odd (rawMerge M a b) c):
    MergeOK M U m odd b c ∧ MergeOK M U m odd a (rawMerge M b c) := by
  have hf : Valid M U m odd (rawMerge M a (rawMerge M b c)) := by
    rw [←rawMerge_assoc]
    exact hleft.1
  have hbcv : Valid M U m odd (rawMerge M b c) :=
    valid_middle M hG U hU m odd b c a hb hc (by rw [rawMerge_comm M (rawMerge M b c) a]; exact hf)
  have hRanks (i:Fin m) :
      rk M ((rawMerge M b c).1 i.castSucc)=rk M (b.1 i.castSucc)+rk M (c.1 i.castSucc) ∧
      rk M ((rawMerge M a (rawMerge M b c)).1 i.castSucc)=
        rk M (a.1 i.castSucc)+rk M ((rawMerge M b c).1 i.castSucc) := by
    have h1:=hab.2.1 i
    have h2:=hleft.2.1 i
    rw [rawMerge_assoc] at h2
    have h3:=join_rk_le M (b.1 i.castSucc) (c.1 i.castSucc)
    have h4:=join_rk_le M (a.1 i.castSucc) ((rawMerge M b c).1 i.castSucc)
    change rk M ((rawMerge M b c).1 i.castSucc)≤_ at h3
    change rk M ((rawMerge M a (rawMerge M b c)).1 i.castSucc)≤_ at h4
    omega
  have hD (i:Fin m) : Disjoint (b.2.1 i) (c.2.1 i) ∧
      Disjoint (a.2.1 i) ((rawMerge M b c).2.1 i) := by
    have hd:=hleft.2.2.1 i
    change Disjoint (a.2.1 i∪b.2.1 i) (c.2.1 i) at hd
    have hh:=disjoint_union_left.mp hd
    exact ⟨hh.2,disjoint_union_right.mpr ⟨hab.2.2.1 i,hh.1⟩⟩
  have hBase : Disjoint b.2.2 c.2.2 ∧ Disjoint a.2.2 ((rawMerge M b c).2.2) := by
    have hd:=hleft.2.2.2
    change Disjoint (a.2.2∪b.2.2) c.2.2 at hd
    have hh:=disjoint_union_left.mp hd
    exact ⟨hh.2,disjoint_union_right.mpr ⟨hab.2.2.2,hh.1⟩⟩
  exact ⟨⟨hbcv,fun i=>(hRanks i).1,fun i=>(hD i).1,hBase.1⟩,
    ⟨hf,fun i=>(hRanks i).2,fun i=>(hD i).2,hBase.2⟩⟩

theorem mergeOK_assoc_iff (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)
    (m:ℕ)(odd:Bool)(a b c:RawState E m)
    (ha:Valid M U m odd a)(hb:Valid M U m odd b)(hc:Valid M U m odd c):
    (MergeOK M U m odd a b ∧ MergeOK M U m odd (rawMerge M a b) c) ↔
    (MergeOK M U m odd b c ∧ MergeOK M U m odd a (rawMerge M b c)) := by
  constructor
  · intro h
    exact mergeOK_reassoc M hG U hU m odd a b c ha hb hc h.1 h.2
  · intro h
    have h1:MergeOK M U m odd c b:=(mergeOK_comm M U m odd b c).1 h.1
    have h2:MergeOK M U m odd (rawMerge M c b) a:=by
      rw [rawMerge_comm M c b]
      exact (mergeOK_comm M U m odd a (rawMerge M b c)).1 h.2
    have h3:=mergeOK_reassoc M hG U hU m odd c b a hc hb ha h1 h2
    refine ⟨(mergeOK_comm M U m odd b a).1 h3.1,?_⟩
    rw [rawMerge_comm M a b]
    exact (mergeOK_comm M U m odd c (rawMerge M b a)).1 h3.2

def stateProduct (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)
    (a b:State M U m odd):Option (State M U m odd) :=
  if h:MergeOK M U m odd a.val b.val then some ⟨rawMerge M a.val b.val,h.1⟩ else none

def optProduct (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):
    Option (State M U m odd)→Option (State M U m odd)→Option (State M U m odd)
  | some a,some b=>stateProduct M U m odd a b
  | _,_=>none

theorem stateProduct_comm (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a b:State M U m odd):
    stateProduct M U m odd a b=stateProduct M U m odd b a := by
  unfold stateProduct
  split
  · rename_i h
    rw [dite_eq_left ((mergeOK_comm M U m odd a.val b.val).1 h)]
    congr 1
    exact Subtype.ext (rawMerge_comm M a.val b.val)
  · rename_i h
    rw [dite_eq_right (fun hh=>h ((mergeOK_comm M U m odd a.val b.val).2 hh))]

theorem optProduct_comm (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)
    (a b:Option (State M U m odd)):
    optProduct M U m odd a b=optProduct M U m odd b a := by
  cases a <;> cases b
  all_goals first | rfl | exact stateProduct_comm M U m odd _ _

theorem optProduct_assoc (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)
    (m:ℕ)(odd:Bool)(a b c:Option (State M U m odd)):
    optProduct M U m odd (optProduct M U m odd a b) c=
    optProduct M U m odd a (optProduct M U m odd b c) := by
  cases a with
  | none => cases b <;> cases c <;> simp [optProduct]
  | some a =>
    cases b with
    | none => cases c <;> simp [optProduct]
    | some b =>
      cases c with
      | none => simp [optProduct]
      | some c =>
        have hassoc:=mergeOK_assoc_iff M hG U hU m odd a.val b.val c.val a.property b.property c.property
        simp only [optProduct,stateProduct]
        by_cases hab:MergeOK M U m odd a.val b.val
        · rw [dite_eq_left hab]
          by_cases hbc:MergeOK M U m odd b.val c.val
          · rw [dite_eq_left hbc]
            simp only [optProduct,stateProduct]
            by_cases hl:MergeOK M U m odd (rawMerge M a.val b.val) c.val
            · have hr:MergeOK M U m odd a.val (rawMerge M b.val c.val):=(hassoc.1 ⟨hab,hl⟩).2
              rw [dite_eq_left hl,dite_eq_left hr]
              congr 1
              exact Subtype.ext (rawMerge_assoc M a.val b.val c.val)
            · have hr:¬MergeOK M U m odd a.val (rawMerge M b.val c.val):=fun hr=>hl (hassoc.2 ⟨hbc,hr⟩).2
              rw [dite_eq_right hl,dite_eq_right hr]
          · rw [dite_eq_right hbc]
            simp only [optProduct,stateProduct]
            have hl:¬MergeOK M U m odd (rawMerge M a.val b.val) c.val:=fun hl=>hbc (hassoc.1 ⟨hab,hl⟩).1
            rw [dite_eq_right hl]
        · rw [dite_eq_right hab]
          by_cases hbc:MergeOK M U m odd b.val c.val
          · rw [dite_eq_left hbc]
            simp only [optProduct,stateProduct]
            have hr:¬MergeOK M U m odd a.val (rawMerge M b.val c.val):=fun hr=>hab (hassoc.2 ⟨hbc,hr⟩).1
            rw [dite_eq_right hr]
          · rw [dite_eq_right hbc]

end
end LWWAlgebra
