module

public import PancakeGoodBond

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n:ℕ}
attribute [local instance] Classical.propDecidable

theorem not_avoids_bondAt (g:Deck 2 (n+1)) (z:Fin (n+1)) (k:Fin (n+1))
    (h:¬avoids (bondAt g k) z):
    (g.pos z).val=k.val∨(g.pos z).val=k.val+1:=by
  unfold avoids at h
  push Not at h
  obtain ⟨c,hc⟩:=h
  unfold bondAt at hc
  split_ifs at hc with hk
  · simp only[mem_insert,mem_singleton,rightPort,leftPort,Option.some.injEq,Prod.mk.injEq] at hc
    rcases hc with ⟨he,_⟩|⟨he,_⟩
    · left
      rw[he,pos_labelAt]
    · right
      rw[he,pos_labelAt]
  · simp only[mem_insert,mem_singleton,rightPort,Option.some.injEq,Option.some_ne_none,or_false,Prod.mk.injEq] at hc
    left
    rw[hc.1,pos_labelAt]

theorem bad_cuts_one_le (g:Deck 2 (n+1)) (z:Fin (n+1)):
    (univ.filter fun k:Fin (n+1)=>¬avoids (bondAt g k) z).card≤2:=by
  let p:=g.pos z
  let q:Fin (n+1):=⟨p.val-1,by have:=p.isLt;omega⟩
  have hsub:(univ.filter fun k:Fin (n+1)=>¬avoids (bondAt g k) z)⊆{p,q}:=by
    intro k hk
    have h:=not_avoids_bondAt g z k (mem_filter.mp hk).2
    simp only[mem_insert,mem_singleton]
    rcases h with h|h
    · left
      exact Fin.ext h.symm
    · right
      apply Fin.ext
      change k.val=p.val-1
      omega
  calc
    _≤({p,q}:Finset (Fin (n+1))).card:=card_le_card hsub
    _≤({q}:Finset (Fin (n+1))).card+1:=card_insert_le _ _
    _=2:=by simp

theorem bad_cuts_two_le (g:Deck 2 (n+1)) (a b:Fin (n+1)):
    (univ.filter fun k:Fin (n+1)=>¬(avoids (bondAt g k) a∧avoids (bondAt g k) b)).card≤4:=by
  let A:=univ.filter fun k:Fin (n+1)=>¬avoids (bondAt g k) a
  let B:=univ.filter fun k:Fin (n+1)=>¬avoids (bondAt g k) b
  have he:(univ.filter fun k:Fin (n+1)=>¬(avoids (bondAt g k) a∧avoids (bondAt g k) b))=A∪B:=by
    ext k
    by_cases h:avoids (bondAt g k) a <;> simp[A,B,h]
  rw[he]
  have h1:=bad_cuts_one_le g a
  have h2:=bad_cuts_one_le g b
  have h3:=card_union_le A B
  dsimp[A,B] at h3 ⊢
  omega

theorem sum_bad_fiberNorm (a b:Fin (n+1)) (f:Deck 2 (n+1)→ℂ):
    (∑ B:Bond (n+1),if ¬(avoids B a∧avoids B b) then fiberNorm B f else 0)≤4*allNorm f:=by
  classical
  simp_rw[fiberNorm_filter]
  have he (B:Bond (n+1)):
      (if ¬(avoids B a∧avoids B b) then ∑ g,if B∈bondSet g then Complex.normSq (f g) else 0 else 0)=
      ∑ g:Deck 2 (n+1),if B∈bondSet g∧¬(avoids B a∧avoids B b) then Complex.normSq (f g) else 0:=by
    by_cases h:avoids B a∧avoids B b <;> simp[h]
  simp_rw[he]
  rw[sum_comm,allNorm,mul_sum]
  apply sum_le_sum
  intro g hg
  rw[←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  have heq:(univ.filter fun B:Bond (n+1)=>B∈bondSet g∧¬(avoids B a∧avoids B b))=
      (univ.filter fun k:Fin (n+1)=>¬(avoids (bondAt g k) a∧avoids (bondAt g k) b)).image (bondAt g):=by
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
  exact_mod_cast bad_cuts_two_le g a b

end
end Pancake
