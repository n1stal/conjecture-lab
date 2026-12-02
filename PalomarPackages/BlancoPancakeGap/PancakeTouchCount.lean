module

public import PancakeThree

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
variable {n:ℕ}

def touchSet (C:Finset (Fin n)) (p:Perm n) (k:Fin n):Finset (Fin n):=
    C.filter (fun i=>(p i).val≤k.val)

def touchCount (C:Finset (Fin n)) (p:Perm n) (k:Fin n):ℕ:=(touchSet C p k).card

theorem touchSet_zero (C:Finset (Fin n)) (p:Perm n) (k:Fin n) (hk:k.val=0):
    touchCount C p k≤1:=by
  unfold touchCount
  have hs:touchSet C p k⊆{p.symm k}:=by
    intro i hi
    have h: (p i).val≤k.val:=(mem_filter.mp hi).2
    have he:p i=k:=Fin.ext (by omega)
    simp
    rw[←he,p.symm_apply_apply]
  exact le_trans (card_le_card hs) (by simp)

theorem touchCount_step (C:Finset (Fin n)) (p:Perm n) (j k:Fin n) (h:j.val+1=k.val):
    touchCount C p k≤touchCount C p j+1:=by
  unfold touchCount
  have hs:touchSet C p k⊆insert (p.symm k) (touchSet C p j):=by
    intro i hi
    have hC:i∈C:=(mem_filter.mp hi).1
    have hk:(p i).val≤k.val:=(mem_filter.mp hi).2
    by_cases hpi:p i=k
    · have he:i=p.symm k:=by rw[←hpi,p.symm_apply_apply]
      simp[he]
    · have hn:(p i).val≠k.val:=fun he=>hpi (Fin.ext he)
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨hC,by omega⟩
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem touchCount_exists (C:Finset (Fin n)) (p:Perm n) (j:ℕ) (hj:0<j) (hJ:j≤C.card):
    ∃k:Fin n,touchCount C p k=j:=by
  have hn:0<n:=by have h:=card_le_univ C;simpa using (show 0<C.card by omega).trans_le h
  let last:Fin n:=⟨n-1,by omega⟩
  have hL:touchCount C p last=C.card:=by
    unfold touchCount touchSet
    congr 1
    apply filter_eq_self.mpr
    intro i hi
    have :=(p i).isLt
    change (p i).val≤n-1
    omega
  let S:Finset (Fin n):=univ.filter (fun k=>j≤touchCount C p k)
  have hS:S.Nonempty:=⟨last,mem_filter.mpr ⟨mem_univ _,by rw[hL];exact hJ⟩⟩
  let k:=S.min' hS
  have hk:j≤touchCount C p k:=(mem_filter.mp (min'_mem S hS)).2
  refine ⟨k,le_antisymm ?_ hk⟩
  by_cases hz:k.val=0
  · have h0:=touchSet_zero C p k hz
    omega
  · let l:Fin n:=⟨k.val-1,by have:=k.isLt;omega⟩
    have hl:l.val+1=k.val:=by dsimp[l];omega
    have hlt:¬j≤touchCount C p l:=by
      intro h
      have hm:l∈S:=mem_filter.mpr ⟨mem_univ _,h⟩
      have hh:=min'_le S l hm
      change k.val≤l.val at hh
      omega
    have hstep:=touchCount_step C p l k hl
    omega

end
end Pancake
