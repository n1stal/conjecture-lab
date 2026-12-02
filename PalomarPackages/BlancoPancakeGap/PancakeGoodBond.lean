module

public import PancakeChargeSupport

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
set_option maxHeartbeats 40000

def avoids (B:Bond (n+1)) (x:Fin (n+1)):Prop :=
    ∀c:ZMod 2,some (x,c)∉B

theorem avoids_pair_left (x y:Fin (n+1)) (a b:ZMod 2) (z:Fin (n+1))
    (h:avoids (pairBond x y a b) z):z≠x:=by
  intro he
  subst z
  exact h (a+1) (by simp[pairBond])

theorem avoids_pair_right (x y:Fin (n+1)) (a b:ZMod 2) (z:Fin (n+1))
    (h:avoids (pairBond x y a b) z):z≠y:=by
  intro he
  subst z
  exact h b (by simp[pairBond])

theorem avoids_tail (y:Fin (n+1)) (b:ZMod 2) (z:Fin (n+1))
    (h:avoids (tailBond y b) z):z≠y:=by
  intro he
  subst z
  exact h (b+1) (by simp[tailBond])

theorem fiber_bound_of_equiv (B:Bond (n+1)) (f:Deck 2 (n+1)→ℂ)
    (t:ℝ) (e:BondFiber B≃Deck 2 n)
    (he:∀(g:BondFiber B)(k:Fin n),e (fiberFlip B g k)=(e g).flip k 1)
    (h: t*deckNorm (fun g=>f (e.symm g).1)≤deckEnergy (fun g=>f (e.symm g).1)):
    t*fiberNorm B f≤fiberEnergy B f:=by
  let u:Deck 2 n→ℂ:=fun g=>f (e.symm g).1
  have hN:allNorm u=fiberNorm B f:=by
    unfold allNorm fiberNorm u
    exact (Fintype.sum_equiv e _ _ (by intro g;simp)).symm
  have hE:burntEnergy u=fiberEnergy B f:=by
    unfold burntEnergy fiberEnergy
    exact (Fintype.sum_equiv e _ _ (by
      intro g
      apply sum_congr rfl
      intro k hk
      unfold burntEdge u
      rw[e.symm_apply_apply,←he g k,e.symm_apply_apply])).symm
  change t*deckNorm u≤deckEnergy u at h
  rwa[deckNorm_eq_allNorm,←burntEnergy_eq_deckEnergy,hN,hE] at h

theorem good_bond_lower (r:Fin (n+1)→ZMod 2) (u:Perm (n+1)→ℂ)
    (a b:Fin (n+1)) (hab:a≠b) (ha:r a=1) (hb:r b=1)
    (B:Bond (n+1)) (hA:avoids B a) (hB:avoids B b)
    (hsmall:∀(s:Fin n→ZMod 2),2≤(chargedSet s).card→∀v:Perm n→ℂ,posNorm v≤posEnergy s v):
    fiberNorm B (lift r u)≤fiberEnergy B (lift r u):=by
  by_cases he:Nonempty (BondFiber B)
  · obtain ⟨g⟩:=he
    rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,c,d,he⟩|⟨y,d,he⟩
    · subst B
      have hay:=avoids_pair_right x y c d a hA
      have hby:=avoids_pair_right x y c d b hB
      let a':Fin n:=unskip y a hay
      let b':Fin n:=unskip y b hby
      have ha':skip y a'=a:=skip_unskip _ _ _
      have hb':skip y b'=b:=skip_unskip _ _ _
      have hab':a'≠b':=by intro h;apply hab;rw[←ha',←hb',h]
      let e:=pairFullEquiv x y hxy c d
      have hf:∀(p:Perm n)c',lift r u (e.symm ⟨p,toggle a' c'⟩).1=
          -lift r u (e.symm ⟨p,c'⟩).1:=by
        intro p c'
        exact lifted_pair_toggle r u x y hxy c d a' (by rw[ha'];exact avoids_pair_left _ _ _ _ _ hA) (by rw[ha'];exact ha) p c'
      have hg:∀(p:Perm n)c',lift r u (e.symm ⟨p,toggle b' c'⟩).1=
          -lift r u (e.symm ⟨p,c'⟩).1:=by
        intro p c'
        exact lifted_pair_toggle r u x y hxy c d b' (by rw[hb'];exact avoids_pair_left _ _ _ _ _ hB) (by rw[hb'];exact hb) p c'
      have hh:=deck_bound_signed_support (fun g=>lift r u (e.symm g).1) 1 a' b' hab' hf hg (by simpa using hsmall)
      have h:=fiber_bound_of_equiv _ (lift r u) 1 e (pairFullEquiv_flip _ _ _ _ _) hh
      simpa using h
    · subst B
      have hay:=avoids_tail y d a hA
      have hby:=avoids_tail y d b hB
      let a':Fin n:=unskip y a hay
      let b':Fin n:=unskip y b hby
      have ha':skip y a'=a:=skip_unskip _ _ _
      have hb':skip y b'=b:=skip_unskip _ _ _
      have hab':a'≠b':=by intro h;apply hab;rw[←ha',←hb',h]
      let e:=tailFullEquiv y d
      have hf:∀(p:Perm n)c',lift r u (e.symm ⟨p,toggle a' c'⟩).1=
          -lift r u (e.symm ⟨p,c'⟩).1:=by
        intro p c'
        exact lifted_tail_toggle r u y d a' (by rw[ha'];exact ha) p c'
      have hg:∀(p:Perm n)c',lift r u (e.symm ⟨p,toggle b' c'⟩).1=
          -lift r u (e.symm ⟨p,c'⟩).1:=by
        intro p c'
        exact lifted_tail_toggle r u y d b' (by rw[hb'];exact hb) p c'
      have hh:=deck_bound_signed_support (fun g=>lift r u (e.symm g).1) 1 a' b' hab' hf hg (by simpa using hsmall)
      have h:=fiber_bound_of_equiv _ (lift r u) 1 e (tailFullEquiv_flip _ _) hh
      simpa using h
  · haveI:IsEmpty (BondFiber B):=not_nonempty_iff.mp he
    simp[fiberNorm,fiberEnergy]

end
end Pancake
