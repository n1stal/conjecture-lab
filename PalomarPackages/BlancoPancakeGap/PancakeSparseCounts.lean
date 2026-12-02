module

public import PancakeAbsInduction

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
variable {n m:ℕ} [NeZero m]
attribute [local instance] Classical.propDecidable

theorem chargeCount_zero (r:Fin n→ZMod m) (h:chargeCount r=0):r=0:=by
  have hE:(univ.filter fun i:Fin n=>r i≠0)=∅:=card_eq_zero.mp h
  funext i
  change r i=0
  by_contra hi
  have hm:i∈univ.filter fun i:Fin n=>r i≠0:=mem_filter.mpr ⟨mem_univ _,hi⟩
  rw[hE] at hm
  simpa using hm

theorem chargeCount_single (r:Fin n→ZMod m) (h:chargeCount r=1):
    ∃x t,t≠0∧r=singleCharge x t:=by
  obtain ⟨x,hx⟩:=card_eq_one.mp h
  have hT:r x≠0:=by
    have hm:x∈({x}:Finset (Fin n)):=by simp
    rw[←hx] at hm
    exact (mem_filter.mp hm).2
  refine ⟨x,r x,hT,?_⟩
  funext i
  by_cases hi:i=x
  · subst i;simp[singleCharge]
  · have hz:r i=0:=by
      by_contra hz
      have hm:i∈univ.filter fun i:Fin n=>r i≠0:=mem_filter.mpr ⟨mem_univ _,hz⟩
      rw[hx] at hm
      exact hi (mem_singleton.mp hm)
    simp[singleCharge,hi,hz]

theorem chargeCount_opposite (r:Fin n→ZMod m) (h:chargeCount r=2) (hT:chargeTotal r=0):
    ∃x y t,x≠y∧t≠0∧r=oppositeCharge x y t:=by
  obtain ⟨x,y,hxy,hx⟩:=card_eq_two.mp h
  have ht:r x≠0:=by
    have hm:x∈({x,y}:Finset (Fin n)):=by simp
    rw[←hx] at hm
    exact (mem_filter.mp hm).2
  have hh:r=singleCharge x (r x)+singleCharge y (r y):=by
    funext i
    by_cases hi:i=x
    · subst i;simp[singleCharge,hxy]
    · by_cases hj:i=y
      · subst i;simp[singleCharge,hxy.symm]
      · have hz:r i=0:=by
          by_contra hz
          have hm:i∈univ.filter fun i:Fin n=>r i≠0:=mem_filter.mpr ⟨mem_univ _,hz⟩
          rw[hx] at hm
          simp[hi,hj] at hm
        simp[singleCharge,hi,hj,hz]
  have hsum:chargeTotal r=r x+r y:=by
    nth_rw 1 [hh]
    unfold chargeTotal
    simp[Pi.add_apply,sum_add_distrib,singleCharge]
  have hy:r y= -r x:=by
    rw[hT] at hsum
    exact eq_neg_of_add_eq_zero_right hsum.symm
  refine ⟨x,y,r x,hxy,ht,?_⟩
  rw[oppositeCharge,←hy]
  exact hh

end
end Pancake
