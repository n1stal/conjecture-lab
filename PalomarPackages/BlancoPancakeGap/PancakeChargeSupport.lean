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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n:ℕ}

theorem deckCoeff_toggle_zero (f:Deck 2 n→ℂ) (z:Fin n)
    (hf:∀(p:Perm n) c,f ⟨p,toggle z c⟩= -f ⟨p,c⟩)
    (r:Fin n→ZMod 2) (hr:r z=0) : deckCoeff f r=0 := by
  funext p
  unfold deckCoeff fourier
  have hn (c:Fin n→ZMod 2): -toggle z c=toggle z (-c):=by
    funext i
    by_cases h:i=z
    · subst i
      simp only[Pi.neg_apply,toggle_at,neg_add_rev]
      rw[show -(1:ZMod 2)=1 by decide]
      ring
    · simp[h,toggle_else]
  have hS:(∑c:Fin n→ZMod 2,phase r (-c)*f ⟨p,c⟩)=
      -(∑c:Fin n→ZMod 2,phase r (-c)*f ⟨p,c⟩):=by
    calc
      _=∑c:Fin n→ZMod 2,phase r (-(toggle z c))*f ⟨p,toggle z c⟩:=
        ((toggleEquiv z).sum_comp (fun c=>phase r (-c)*f ⟨p,c⟩)).symm
      _=_:=by
        simp_rw[hn,phase_toggle,hr,root_zero,mul_one,hf,mul_neg,sum_neg_distrib]
  have hz:(∑c:Fin n→ZMod 2,phase r (-c)*f ⟨p,c⟩)=0:=by linear_combination hS/2
  rw[hz]
  simp

theorem lifted_pair_toggle (r:Fin (n+1)→ZMod 2) (u:Perm (n+1)→ℂ)
    (x y:Fin (n+1)) (hxy:x≠y) (a b:ZMod 2) (z:Fin n)
    (hz:skip y z≠x) (hr:r (skip y z)=1) (p:Perm n) (c:Fin n→ZMod 2):
    lift r u (expandPair x y hxy a b ⟨p,toggle z c⟩)= -lift r u (expandPair x y hxy a b ⟨p,c⟩):=by
  have hne:unskip y x hxy≠z:=by intro h;apply hz;rw[←h,skip_unskip]
  have he:expandPair x y hxy a b ⟨p,toggle z c⟩=
      ⟨(expandPair x y hxy a b ⟨p,c⟩).pos,toggle (skip y z) (expandPair x y hxy a b ⟨p,c⟩).color⟩:=by
    unfold expandPair
    simp only[toggle_else _ _ _ hne]
    split_ifs
    all_goals
      apply Deck.ext
      · rfl
      · funext i
        by_cases hi:i=y
        · subst i
          simp [toggle_else,Ne.symm (skip_ne y z)]
        · obtain ⟨j,rfl⟩:∃j:Fin n,skip y j=i:=⟨unskip y i hi,skip_unskip y i hi⟩
          by_cases hj:j=z
          · subst j
            simp
          · have hjs:skip y j≠skip y z:=fun h=>hj ((skip_injective y) h)
            simp [toggle_else,hj,hjs]
  rw[he]
  simp only[lift,phase_toggle,hr,root_one_two]
  ring

theorem lifted_tail_toggle (r:Fin (n+1)→ZMod 2) (u:Perm (n+1)→ℂ)
    (y:Fin (n+1)) (b:ZMod 2) (z:Fin n)
    (hr:r (skip y z)=1) (p:Perm n) (c:Fin n→ZMod 2):
    lift r u (insertDeck (⟨p,toggle z c⟩:Deck 2 n) y (Fin.last n) b)=
      -lift r u (insertDeck (⟨p,c⟩:Deck 2 n) y (Fin.last n) b):=by
  have he:insertDeck (⟨p,toggle z c⟩:Deck 2 n) y (Fin.last n) b=
      ⟨(insertDeck (⟨p,c⟩:Deck 2 n) y (Fin.last n) b).pos,
        toggle (skip y z) (insertDeck (⟨p,c⟩:Deck 2 n) y (Fin.last n) b).color⟩:=by
    apply Deck.ext
    · rfl
    · funext i
      by_cases hi:i=y
      · subst i
        simp[toggle_else,Ne.symm (skip_ne y z)]
      · obtain ⟨j,rfl⟩:∃j:Fin n,skip y j=i:=⟨unskip y i hi,skip_unskip y i hi⟩
        by_cases hj:j=z
        · subst j;simp
        · have hjs:skip y j≠skip y z:=fun h=>hj ((skip_injective y) h)
          simp[toggle_else,hj,hjs]
  rw[he]
  simp only[lift,phase_toggle,hr,root_one_two]
  ring

theorem deck_bound_signed_support (f:Deck 2 n→ℂ) (t:ℝ) (a b:Fin n) (hab:a≠b)
    (ha:∀(p:Perm n)c,f ⟨p,toggle a c⟩= -f ⟨p,c⟩)
    (hb:∀(p:Perm n)c,f ⟨p,toggle b c⟩= -f ⟨p,c⟩)
    (hsmall:∀(r:Fin n→ZMod 2),2≤(chargedSet r).card→∀u:Perm n→ℂ,t*posNorm u≤posEnergy r u):
    t*deckNorm f≤deckEnergy f:=by
  rw[deckNorm_fourier,deckEnergy_fourier,←mul_assoc,mul_comm t _,mul_assoc,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro r hr
  by_cases h1:r a=0
  · rw[deckCoeff_toggle_zero f a ha r h1]
    simp[posNorm,posEnergy,posInner]
  · by_cases h2:r b=0
    · rw[deckCoeff_toggle_zero f b hb r h2]
      simp[posNorm,posEnergy,posInner]
    · apply hsmall r
      have hset:({a,b}:Finset (Fin n))⊆chargedSet r:=by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with h|h
        · subst i;exact (mem_chargedSet _ _).mpr h1
        · subst i;exact (mem_chargedSet _ _).mpr h2
      have hcard:=card_le_card hset
      simpa[hab] using hcard

end
end Pancake
