module

public import PancakeAbsModel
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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m:ℕ} [NeZero m]

theorem absDeckFiber_equiv (r:Fin (n+1)→ZMod m) (s:Fin n→ZMod m)
    (B:Bond (n+1)) (f:Deck 2 (n+1)→ℂ) (e:BondFiber B≃Deck 2 n)
    (he:∀(g:BondFiber B) (k:Fin n),e (fiberFlip B g k)=(e g).flip k 1)
    (hw:∀(g:BondFiber B) (k:Fin n),weight r g.1.pos (skip (fiberCut B g) k)=weight s (e g).pos k):
    absDeckFiberEnergy r B f=absDeckEnergy s (fun g=>f (e.symm g).1):=by
  unfold absDeckFiberEnergy absDeckEnergy
  apply Fintype.sum_equiv e
  intro g
  apply sum_congr rfl
  intro k hk
  simp only [e.symm_apply_apply,←he g k,hw]

theorem absDeckFiber_lower_of_equiv (r:Fin (n+1)→ZMod m) (s:Fin n→ZMod m)
    (B:Bond (n+1)) (f:Deck 2 (n+1)→ℂ) (e:BondFiber B≃Deck 2 n)
    (he:∀(g:BondFiber B) (k:Fin n),e (fiberFlip B g k)=(e g).flip k 1)
    (hw:∀(g:BondFiber B) (k:Fin n),weight r g.1.pos (skip (fiberCut B g) k)=weight s (e g).pos k)
    (t:ℝ) (h:∀v:Perm n→ℝ,t*absPosNorm v≤absPosEnergy s v):
    t*fiberNorm B f≤absDeckFiberEnergy r B f:=by
  let u:Deck 2 n→ℂ:=fun g=>f (e.symm g).1
  have hn:allNorm u=fiberNorm B f:=by
    unfold allNorm fiberNorm u
    exact (Fintype.sum_equiv e _ _ (by intro g;simp)).symm
  have hE:=absDeckFiber_equiv r s B f e he hw
  change absDeckFiberEnergy r B f=absDeckEnergy s u at hE
  have h1:=h (aggNorm (fun g:Deck 2 n=>g.pos) u)
  rw[absDeck_norm,hn] at h1
  exact le_trans h1 (hE ▸ absDeck_lower s u)

theorem absPairFiber_lower (r:Fin (n+1)→ZMod m) (x y:Fin (n+1)) (hxy:x≠y)
    (a b:ZMod 2) (f:Deck 2 (n+1)→ℂ) (t:ℝ)
    (h:∀v:Perm n→ℝ,t*absPosNorm v≤absPosEnergy (mergeCharge r x y hxy) v):
    t*fiberNorm (pairBond x y a b) f≤absDeckFiberEnergy r (pairBond x y a b) f:=by
  apply absDeckFiber_lower_of_equiv r (mergeCharge r x y hxy) _ f (pairFullEquiv x y hxy a b)
    (pairFullEquiv_flip _ _ _ _ _) _ t h
  intro g k
  unfold weight
  rw[pairFiber_chargeSum r x y hxy a b g k]

theorem absTailFiber_lower (r:Fin (n+1)→ZMod m) (y:Fin (n+1))
    (a:ZMod 2) (f:Deck 2 (n+1)→ℂ) (t:ℝ)
    (h:∀v:Perm n→ℝ,t*absPosNorm v≤absPosEnergy (removeCharge r y) v):
    t*fiberNorm (tailBond y a) f≤absDeckFiberEnergy r (tailBond y a) f:=by
  apply absDeckFiber_lower_of_equiv r (removeCharge r y) _ f (tailFullEquiv y a)
    (tailFullEquiv_flip _ _) _ t h
  intro g k
  unfold weight
  rw[tailFiber_chargeSum r y a g k]

theorem absDeck_pos_lift (r:Fin n→ZMod m) (v:Perm n→ℝ):
    absDeckEnergy r (fun g=>v g.pos)=(2:ℝ)^n*absPosEnergy r v:=by
  rw[absDeckEnergy,sum_deck_prod]
  simp only[deckEquivProd,Equiv.coe_fn_mk]

  unfold absPosEnergy
  rw[mul_sum]
  apply sum_congr rfl
  intro p hp
  have he:(∑ c:Fin n→ZMod 2,∑k:Fin n,
      (Complex.normSq (↑(v p):ℂ)-|weight r p k| *(conj (↑(v p):ℂ)*↑(v (((⟨p,c⟩:Deck 2 n).flip k 1).pos))).re))=
      ∑c:Fin n→ZMod 2,∑k:Fin n,((v p)^2-|weight r p k| *v p*v (posFlip k p)):=by
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro k hk
    have hf:((⟨p,c⟩:Deck 2 n).flip k 1).pos=posFlip k p:=rfl
    rw[hf]
    simp[Complex.normSq_apply,Complex.mul_re]
    ring
  change _=_
  rw[he,sum_const,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl

theorem absDeck_norm_lift (v:Perm n→ℝ):allNorm (fun g:Deck 2 n=>v g.pos)=(2:ℝ)^n*absPosNorm v:=by
  unfold allNorm absPosNorm
  rw[sum_deck_prod,mul_sum]
  apply sum_congr rfl
  intro p hp
  simp only[deckEquivProd,Equiv.coe_fn_mk,Complex.normSq_ofReal,sum_const,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end
end Pancake
