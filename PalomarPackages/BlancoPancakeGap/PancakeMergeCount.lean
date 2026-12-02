module

public import PancakeMergeCharge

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

def chargeCount (r:Fin n→ZMod m):ℕ:=(univ.filter fun i=>r i≠0).card

def markCount (c:ZMod m):ℕ:=if c=0 then 0 else 1

theorem chargeCount_sum (r:Fin n→ZMod m):chargeCount r=∑i:Fin n,markCount (r i):=by
  unfold chargeCount markCount
  calc
    _=∑i∈univ.filter (fun i:Fin n=>r i≠0),(1:ℕ):=by simp
    _=∑i:Fin n,if r i≠0 then 1 else 0:=sum_filter _ _
    _=_:=by apply sum_congr rfl;intro i hi;by_cases h:r i=0 <;> simp[h]

theorem chargeCount_remove (r:Fin (n+1)→ZMod m) (y:Fin (n+1)):
    chargeCount r=markCount (r y)+chargeCount (removeCharge r y):=by
  simp only[chargeCount_sum]
  rw[sum_skip (fun i=>markCount (r i)) y]
  rfl

theorem chargeCount_merge (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y):
    chargeCount (mergeCharge r x y hxy)+markCount (r x)+markCount (r y)=
      chargeCount r+markCount (r x+r y):=by
  have hdel:=chargeCount_remove r y
  have hS:chargeCount (mergeCharge r x y hxy)+markCount (r x)=
      chargeCount (removeCharge r y)+markCount (r x+r y):=by
    simp only[chargeCount_sum]
    let j:=unskip y x hxy
    have he (i:Fin n):markCount (mergeCharge r x y hxy i)+ (if i=j then markCount (r x) else 0)=
        markCount (removeCharge r y i)+(if i=j then markCount (r x+r y) else 0):=by
      by_cases h:i=j
      · subst i
        simp [mergeCharge,removeCharge,singleCharge,j,skip_unskip,add_comm]
      · simp[mergeCharge,removeCharge,singleCharge,h,j]
    have hh:=sum_congr (s₁:=univ) rfl (fun i _=>he i)
    rw[sum_add_distrib,sum_add_distrib] at hh
    simp only[sum_ite_eq',mem_univ,ite_true] at hh
    exact hh
  omega

theorem merge_preserves_count (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y)
    (h:r x=0∨r y=0):chargeCount (mergeCharge r x y hxy)=chargeCount r:=by
  have hC:=chargeCount_merge r x y hxy
  rcases h with h|h <;> simp[h,markCount] at hC <;> omega

theorem merge_count_bounds (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y):
    chargeCount (mergeCharge r x y hxy)≤chargeCount r∧chargeCount r≤chargeCount (mergeCharge r x y hxy)+2:=by
  have hC:=chargeCount_merge r x y hxy
  by_cases hx:r x=0
  · rw[merge_preserves_count _ _ _ _ (Or.inl hx)]
    omega
  · by_cases hy:r y=0
    · rw[merge_preserves_count _ _ _ _ (Or.inr hy)]
      omega
    · unfold markCount at hC
      split_ifs at hC <;> simp_all <;> omega

theorem remove_preserves_count (r:Fin (n+1)→ZMod m) (y:Fin (n+1)) (h:r y=0):
    chargeCount (removeCharge r y)=chargeCount r:=by
  have hh:=chargeCount_remove r y
  simpa[markCount,h] using hh.symm

theorem remove_count_bounds (r:Fin (n+1)→ZMod m) (y:Fin (n+1)):
    chargeCount (removeCharge r y)≤chargeCount r∧chargeCount r≤chargeCount (removeCharge r y)+1:=by
  have hh:=chargeCount_remove r y
  unfold markCount at hh
  split_ifs at hh <;> omega

end
end Pancake
