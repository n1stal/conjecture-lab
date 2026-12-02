module

public import PancakeSingleScalar
public import PancakeEven
public import PancakePairProjection
public import PositivePairBounds

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m : ℕ} [NeZero m]

def oppositeCharge (x y:Fin n) (t:ZMod m) : Fin n→ZMod m :=
  singleCharge x t+singleCharge y (-t)

theorem chargeSum_add (r s:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    chargeSum (r+s) p k=chargeSum r p k+chargeSum s p k := by
  unfold chargeSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem chargeSum_sub (r s:Fin n→ZMod m) (p:Perm n) (k:Fin n) :
    chargeSum (r-s) p k=chargeSum r p k-chargeSum s p k := by
  unfold chargeSum
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem chargeSum_eq_imp (r s:Fin n→ZMod m) (p:Perm n)
    (h:∀k,chargeSum r p k=chargeSum s p k):r=s := by
  apply sub_eq_zero.mp
  apply chargeSum_all_zero (r-s) p
  intro k
  rw [chargeSum_sub,h,sub_self]

theorem chargeSum_opposite (x y:Fin n) (t:ZMod m) (p:Perm n) (k:Fin n):
    chargeSum (oppositeCharge x y t) p k=(if (p x).val≤k.val then t else 0)+(if (p y).val≤k.val then -t else 0) := by
  rw [oppositeCharge,chargeSum_add,chargeSum_single,chargeSum_single]

theorem sparse_charge_classify (r:Fin n→ZMod m) (p:Perm n) (k:Fin n)
    (hk:chargeSum r p k≠0)
    (h:∀l:Fin n,l≠k→chargeSum r p l=0) :
    (∃ x t,t≠0∧r=singleCharge x t)∨
    (∃ x y t,x≠y∧t≠0∧r=oppositeCharge x y t) := by
  let t:=chargeSum r p k
  by_cases hlast:k.val+1=n
  · left
    refine ⟨p.symm k,t,hk,?_⟩
    apply chargeSum_eq_imp _ _ p
    intro l
    rw [chargeSum_single,p.apply_symm_apply]
    by_cases hl:l=k
    · subst l
      simp [t]
    · rw [h l hl,ite_eq_right (by have:=l.isLt; have hn:l.val≠k.val:=fun e=>hl (Fin.ext e);omega)]
  · let j:Fin n:=⟨k.val+1,by have:=k.isLt;omega⟩
    have hne:k≠j:=by
      intro e
      have :=congrArg Fin.val e
      change k.val=k.val+1 at this
      omega
    right
    refine ⟨p.symm k,p.symm j,t,fun e=>hne (p.symm.injective e),hk,?_⟩
    apply chargeSum_eq_imp _ _ p
    intro l
    rw [chargeSum_opposite,p.apply_symm_apply,p.apply_symm_apply]
    by_cases hl:l=k
    · subst l
      have hn:¬j.val≤k.val:=by change ¬k.val+1≤k.val;omega
      simp [t,hn]
    · rw [h l hl]
      have hval:j.val=k.val+1:=rfl
      have hn:l.val≠k.val:=fun e=>hl (Fin.ext e)
      split_ifs <;> simp_all <;> omega

theorem two_active_prefix (r:Fin n→ZMod m) (hr:r≠0)
    (h1:¬∃ x t,t≠0∧r=singleCharge x t)
    (h2:¬∃ x y t,x≠y∧t≠0∧r=oppositeCharge x y t)
    (p:Perm n) : ∃ k l:Fin n,k≠l∧chargeSum r p k≠0∧chargeSum r p l≠0 := by
  have he:∃k,chargeSum r p k≠0:=by
    by_contra hh
    push Not at hh
    exact hr (chargeSum_all_zero r p hh)
  obtain ⟨k,hk⟩:=he
  by_contra hh
  push Not at hh
  have hz:∀l:Fin n,l≠k→chargeSum r p l=0:=by
    intro l hl
    exact hh k l hl.symm hk
  rcases sparse_charge_classify r p k hk hz with h|h
  · exact h1 h
  · exact h2 h

theorem opposite_cross (x y:Fin n) (hxy:x≠y) (t:ZMod m) (p:Perm n) (k:Fin n):
    (pairCross (pairProject x y hxy p) k→chargeSum (oppositeCharge x y t) p k=t∨chargeSum (oppositeCharge x y t) p k= -t) ∧
    (¬pairCross (pairProject x y hxy p) k→chargeSum (oppositeCharge x y t) p k=0) := by
  have hne:(p x).val≠(p y).val:=fun e=>hxy (p.injective (Fin.ext e))
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨ha,hb⟩:=sortPair_lt (p x) (p y) (fun e=>hxy (p.injective e)) hlt
    unfold pairProject pairCross
    rw [ha,hb,chargeSum_opposite]
    constructor
    · rintro ⟨h1,h2⟩
      left
      simp[h1,Nat.not_le.mpr h2]
    · intro h
      split_ifs <;> simp_all <;> omega
  · obtain ⟨ha,hb⟩:=sortPair_gt (p x) (p y) (fun e=>hxy (p.injective e)) hgt
    unfold pairProject pairCross
    rw [ha,hb,chargeSum_opposite]
    constructor
    · rintro ⟨h1,h2⟩
      right
      simp[h1,Nat.not_le.mpr h2]
    · intro h
      split_ifs <;> simp_all <;> omega

theorem root3_nonzero_re (r:ZMod 3) (hr:r≠0) : (root r).re= -1/2 := by
  have hrr:r+r= -r:=by
    have h:∀r:ZMod 3,r+r= -r:=by decide
    exact h r
  have hsq:root r*root r=conj (root r):=by rw [←root_add,hrr,root_neg]
  have hcube:root r*root r*root r=1:=by rw [←root_add,←root_add,hrr,neg_add_cancel,root_zero]
  have hn:root r≠1:=fun h=>hr ((root_eq_one_iff _).mp h)
  have he:(root r-1)*(root r*root r+root r+1)=0:=by linear_combination hcube
  have hz:root r*root r+root r+1=0:=(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  rw [hsq] at hz
  have hh:=congrArg Complex.re hz
  simp at hh
  linarith

end
end Pancake
