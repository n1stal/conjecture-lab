module

public import PancakeSix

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

def removeCharge (r:Fin (n+1)→ZMod m) (y:Fin (n+1)):Fin n→ZMod m:=
  fun i=>r (skip y i)

def mergeCharge (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y):Fin n→ZMod m:=
  removeCharge r y+singleCharge (unskip y x hxy) (r y)

theorem sum_skip {R:Type*} [AddCommMonoid R] (F:Fin (n+1)→R) (y:Fin (n+1)):
    ∑i:Fin (n+1),F i = F y+∑i:Fin n,F (skip y i):=by
  have h:∑i∈univ.erase y,F i=∑i:Fin n,F (skip y i):=by
    symm
    apply sum_bij (fun i _=>skip y i)
    · intro i hi
      simp[skip_ne]
    · intro i hi j hj he
      exact skip_injective _ he
    · intro i hi
      have hn:= (mem_erase.mp hi).1
      exact ⟨unskip y i hn,mem_univ _,skip_unskip _ _ _⟩
    · intros
      rfl
  rw[←h]
  simpa only [add_comm] using (sum_erase_add _ F (mem_univ y)).symm

theorem chargeSum_delete (r:Fin (n+1)→ZMod m) (g:Deck 2 (n+1)) (y j:Fin (n+1))
    (h:0<j.val∨j.val<(g.pos y).val):
    chargeSum r g.pos j=(if (g.pos y).val≤j.val then r y else 0)+
      chargeSum (removeCharge r y) (deleteDeck g y).pos (compressedCut j (g.pos y) h):=by
  unfold chargeSum
  rw[sum_skip _ y]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ht:(g.pos (skip y i)).val≤j.val↔((deleteDeck g y).pos i).val≤(compressedCut j (g.pos y) h).val:=by
    change (g.pos (skip y i)).val≤j.val↔(deletePos g.pos y i).val≤_
    rw[←deletePos_apply g.pos y i]
    exact compressedTouched _ _ _ _
  by_cases hh:(g.pos (skip y i)).val≤j.val
  · rw[ite_eq_left hh,ite_eq_left (ht.mp hh)]
    rfl
  · rw[ite_eq_right hh,ite_eq_right (fun he=>hh (ht.mpr he))]

theorem chargeSum_merge (r:Fin (n+1)→ZMod m) (g:Deck 2 (n+1)) (x y j:Fin (n+1))
    (hxy:x≠y) (h:0<j.val∨j.val<(g.pos y).val)
    (ht:(g.pos x).val≤j.val↔(g.pos y).val≤j.val):
    chargeSum r g.pos j=chargeSum (mergeCharge r x y hxy) (deleteDeck g y).pos (compressedCut j (g.pos y) h):=by
  rw[chargeSum_delete r g y j h,mergeCharge,chargeSum_add,chargeSum_single,add_comm]
  have hs:(g.pos y).val≤j.val↔((deleteDeck g y).pos (unskip y x hxy)).val≤(compressedCut j (g.pos y) h).val:=by
    rw[←ht]
    change (g.pos x).val≤j.val↔(deletePos g.pos y (unskip y x hxy)).val≤_
    have he:=compressedTouched j (g.pos y) h (deletePos g.pos y (unskip y x hxy))
    rw[deletePos_apply,skip_unskip] at he
    exact he
  congr 1
  by_cases hz:(g.pos y).val≤j.val
  · rw[ite_eq_left hz,ite_eq_left (hs.mp hz)]
  · rw[ite_eq_right hz,ite_eq_right (fun hh=>hz (hs.mpr hh))]

theorem pairFiber_chargeSum (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y) (a b:ZMod 2)
    (g:BondFiber (pairBond x y a b)) (k:Fin n):
    chargeSum r g.1.pos (skip (fiberCut _ g) k)=chargeSum (mergeCharge r x y hxy) (pairFullEquiv x y hxy a b g).pos k:=by
  let c:=fiberCut (pairBond x y a b) g
  let j:=skip c k
  have hh:=bondAt_pair_forward g.1 c x y hxy a b (fiberCut_spec _ g)
  have hdb:(g.1.pos y).val=c.val∨(g.1.pos y).val=c.val+1:=by
    rcases hh.1 with ⟨hxy',_,_⟩|⟨hyx',_,_⟩
    · right;rw[hh.2];omega
    · left;rw[hh.2];omega
  obtain ⟨hj,hcut⟩:=compressedCut_eq_unskip j (g.1.pos y) c hdb (skip_ne c k)
  rw[unskip_skip] at hcut
  have ht:(g.1.pos x).val≤j.val↔(g.1.pos y).val≤j.val:=by
    have hn:j.val≠c.val:=fun h=>skip_ne c k (Fin.ext h)
    rcases hh.1 with ⟨h1,_,_⟩|⟨h1,_,_⟩ <;> omega
  change chargeSum r g.1.pos j=chargeSum (mergeCharge r x y hxy) (deleteDeck g.1 y).pos k
  rw[chargeSum_merge r g.1 x y j hxy hj ht,hcut]

theorem tailFiber_chargeSum (r:Fin (n+1)→ZMod m) (y:Fin (n+1)) (a:ZMod 2)
    (g:BondFiber (tailBond y a)) (k:Fin n):
    chargeSum r g.1.pos (skip (fiberCut _ g) k)=chargeSum (removeCharge r y) (tailFullEquiv y a g).pos k:=by
  let c:=fiberCut (tailBond y a) g
  let j:=skip c k
  have hh:=bondAt_tail_forward g.1 c y a (fiberCut_spec _ g)
  have hdb:(g.1.pos y).val=c.val∨(g.1.pos y).val=c.val+1:=
    Or.inl (congrArg Fin.val (hh.1.1.trans hh.2.symm))
  obtain ⟨hj,hcut⟩:=compressedCut_eq_unskip j (g.1.pos y) c hdb (skip_ne c k)
  rw[unskip_skip] at hcut
  have hnot:¬(g.1.pos y).val≤j.val:=by
    have hn:j.val≠c.val:=fun h=>skip_ne c k (Fin.ext h)
    have hjl:=j.isLt
    have hy:(g.1.pos y).val=n:=congrArg Fin.val hh.1.1
    have hc:c.val=n:=congrArg Fin.val hh.2
    exact fun h=>hn (by omega)
  change chargeSum r g.1.pos j=chargeSum (removeCharge r y) (deleteDeck g.1 y).pos k
  rw[chargeSum_delete r g.1 y j hj,ite_eq_right hnot,zero_add,hcut]

end
end Pancake
