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
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem two_charged_outside (r:Fin (n+1)→ZMod 2) (hr:4≤(chargedSet r).card)
    (s:Finset (Fin (n+1))) (hs:s.card≤2) :
    ∃ a b:Fin (n+1), a≠b ∧ r a=1 ∧ r b=1 ∧ a∉s ∧ b∉s := by
  have hcard := Finset.card_le_card_sdiff_add_card (s:=chargedSet r) (t:=s)
  have hc : 1<(chargedSet r\s).card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
  have ha' := mem_sdiff.mp ha
  have hb' := mem_sdiff.mp hb
  exact ⟨a,b,hab,charge_one_of_nonzero _ ((mem_chargedSet _ _).mp ha'.1),
    charge_one_of_nonzero _ ((mem_chargedSet _ _).mp hb'.1),ha'.2,hb'.2⟩

theorem four_charge_bond_good (r:Fin (n+1)→ZMod 2) (hr:4≤(chargedSet r).card)
    (u:Perm (n+1)→ℂ) (B:Bond (n+1))
    (hsmall:∀(s:Fin n→ZMod 2),2≤(chargedSet s).card→∀v:Perm n→ℂ,posNorm v≤posEnergy s v):
    fiberNorm B (lift r u)≤fiberEnergy B (lift r u) := by
  by_cases he:Nonempty (BondFiber B)
  · obtain ⟨g⟩ := he
    rcases bond_has_shape B g.1 g.2 with ⟨x,y,hxy,c,d,h⟩|⟨y,d,h⟩
    · subst B
      have hs:({x,y}:Finset (Fin (n+1))).card≤2 := by
        exact (card_insert_le _ _).trans (by simp)
      obtain ⟨a,b,hab,ha,hb,has,hbs⟩ := two_charged_outside r hr {x,y} hs
      have hav (z:Fin (n+1)) (hz:z∉({x,y}:Finset (Fin (n+1)))) :
          avoids (pairBond x y c d) z := by
        intro e he
        simp only [pairBond,mem_insert,mem_singleton,Option.some.injEq,Prod.mk.injEq] at he
        apply hz
        rcases he with h|h
        · simp [h.1]
        · simp [h.1]
      exact good_bond_lower r u a b hab ha hb _ (hav a has) (hav b hbs) hsmall
    · subst B
      have hs:({y}:Finset (Fin (n+1))).card≤2 := by simp
      obtain ⟨a,b,hab,ha,hb,has,hbs⟩ := two_charged_outside r hr {y} hs
      have hav (z:Fin (n+1)) (hz:z∉({y}:Finset (Fin (n+1)))) :
          avoids (tailBond y d) z := by
        intro e he
        simp only [tailBond,mem_insert,mem_singleton,Option.some.injEq,Prod.mk.injEq,
          Option.some_ne_none,or_false] at he
        exact hz (by simp [he.1])
      exact good_bond_lower r u a b hab ha hb _ (hav a has) (hav b hbs) hsmall
  · have : IsEmpty (BondFiber B):=not_nonempty_iff.mp he
    simp [fiberNorm,fiberEnergy]

theorem four_charge_gap_step (hn:0<n) (r:Fin (n+1)→ZMod 2)
    (hr:4≤(chargedSet r).card) (u:Perm (n+1)→ℂ)
    (hsmall:∀(s:Fin n→ZMod 2),2≤(chargedSet s).card→∀v:Perm n→ℂ,posNorm v≤posEnergy s v) :
    posNorm u≤posEnergy r u := by
  let f:=lift r u
  have hsum : (∑ B:Bond (n+1),fiberNorm B f)≤∑ B:Bond (n+1),fiberEnergy B f :=
    sum_le_sum (fun B _=>four_charge_bond_good r hr u B hsmall)
  rw [sum_fiberNorm,sum_fiberEnergy] at hsum
  have hn0:0≤allNorm f:=sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hmul:(n:ℝ)*allNorm f≤(n:ℝ)*burntEnergy f:=by linarith
  have hnpos:0<(n:ℝ):=by exact_mod_cast hn
  have hnorm:allNorm f≤burntEnergy f:=(mul_le_mul_iff_right₀ hnpos).mp hmul
  rw [←deckNorm_eq_allNorm,burntEnergy_eq_deckEnergy] at hnorm
  change deckNorm (lift r u)≤deckEnergy (lift r u) at hnorm
  rw [deckNorm_lift,deckEnergy_lift] at hnorm
  exact (mul_le_mul_iff_right₀ (show 0<(2:ℝ)^(n+1) from by positivity)).mp hnorm

#print axioms four_charge_gap_step
end
end Pancake
