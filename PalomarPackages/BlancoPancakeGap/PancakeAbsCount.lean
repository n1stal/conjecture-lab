module

public import PancakeMergeCount
public import PancakeAbsModel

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

def badChargeBond (r:Fin (n+1)→ZMod m) (B:Bond (n+1)):Prop:=
  ∀ i:Fin (n+1),∀c:ZMod 2,some (i,c)∈B→ r i≠0

theorem badCharge_pair (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (a b:ZMod 2):
    badChargeBond r (pairBond x y a b)↔r x≠0∧r y≠0:=by
  constructor
  · intro h
    exact ⟨h x (a+1) (by simp[pairBond]),h y b (by simp[pairBond])⟩
  · rintro ⟨hx,hy⟩ i c hi
    simp only[pairBond,mem_insert,mem_singleton,Option.some.injEq,Prod.mk.injEq] at hi
    rcases hi with ⟨h,_⟩|⟨h,_⟩
    · rwa[h]
    · rwa[h]

theorem badCharge_tail (r:Fin (n+1)→ZMod m) (y:Fin (n+1)) (a:ZMod 2):
    badChargeBond r (tailBond y a)↔r y≠0:=by
  constructor
  · intro h
    exact h y (a+1) (by simp[tailBond])
  · intro hy i c hi
    simp only[tailBond,mem_insert,mem_singleton,Option.some.injEq,Prod.mk.injEq,Option.some_ne_none,or_false] at hi
    rwa[hi.1]

theorem badCharge_bondAt (r:Fin (n+1)→ZMod m) (g:Deck 2 (n+1)) (k:Fin (n+1))
    (h:badChargeBond r (bondAt g k)):r (labelAt g k)≠0:=by
  apply h (labelAt g k) (g.color (labelAt g k)+1)
  unfold bondAt
  split_ifs <;> simp[rightPort]

theorem badCharge_cuts_le (r:Fin (n+1)→ZMod m) (g:Deck 2 (n+1)):
    (univ.filter fun k:Fin (n+1)=>badChargeBond r (bondAt g k)).card≤chargeCount r:=by
  unfold chargeCount
  apply card_le_card_of_injOn (fun k=>labelAt g k)
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,badCharge_bondAt r g k (mem_filter.mp hk).2⟩
  · intro a ha b hb h
    exact g.pos.symm.injective h

theorem sum_badCharge_fiberNorm (r:Fin (n+1)→ZMod m) (f:Deck 2 (n+1)→ℂ):
    (∑B:Bond (n+1),if badChargeBond r B then fiberNorm B f else 0)≤(chargeCount r:ℝ)*allNorm f:=by
  classical
  simp_rw[fiberNorm_filter]
  have he (B:Bond (n+1)):
      (if badChargeBond r B then ∑ g,if B∈bondSet g then Complex.normSq (f g) else 0 else 0)=
      ∑ g:Deck 2 (n+1),if B∈bondSet g∧badChargeBond r B then Complex.normSq (f g) else 0:=by
    by_cases h:badChargeBond r B <;> simp[h]
  simp_rw[he]
  rw[sum_comm,allNorm,mul_sum]
  apply sum_le_sum
  intro g hg
  rw[←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  have heq:(univ.filter fun B:Bond (n+1)=>B∈bondSet g∧badChargeBond r B)=
      (univ.filter fun k:Fin (n+1)=>badChargeBond r (bondAt g k)).image (bondAt g):=by
    ext B
    simp only[mem_filter,mem_univ,true_and,mem_image,bondSet]
    constructor
    · rintro ⟨⟨k,hk⟩,h⟩
      refine ⟨k,?_,hk⟩
      rw[hk]
      exact h
    · rintro ⟨k,h,hk⟩
      refine ⟨⟨k,hk⟩,?_⟩
      rw[←hk]
      exact h
  rw[heq,card_image_of_injective _ (bondAt_injective g)]
  exact_mod_cast badCharge_cuts_le r g

end
end Pancake
