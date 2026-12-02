module

public import PancakeBadBondCount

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

theorem many_low_bond_means (r:Fin (n+1)→ZMod 2) (hr:2≤(chargedSet r).card)
    (u:Perm (n+1)→ℂ) (lam:ℝ) (hl:lam<1)
    (he:sectorLap r u=fun p=>(lam:ℂ)*u p):
    ∀ B:Bond (n+1),fiberMean B (lift r u)=0:=by
  by_cases h:3≤(chargedSet r).card
  · exact all_bond_mean_many r h u
  · obtain ⟨x,y,hxy,hform⟩:=chargedSet_double r (by omega)
    subst r
    exact all_bond_mean_double x y hxy u (double_low_orth x y hxy u lam hl he)

/-- The strengthened signed-multicharge lower inequality propagates from n to
n+1: good fibres retain at least two marked Fourier coordinates; at most four
bad fibres are incident to any particular deck. -/
theorem many_gap_step (hn:5≤n) (hbeta:(3/4:ℝ)≤beta2 n)
    (hsmall:∀ (s:Fin n→ZMod 2),2≤(chargedSet s).card→∀v:Perm n→ℂ,posNorm v≤posEnergy s v):
    ∀r:Fin (n+1)→ZMod 2,2≤(chargedSet r).card→∀u:Perm (n+1)→ℂ,posNorm u≤posEnergy r u:=by
  intro r hr
  have hN:=Finset.one_lt_card.mp (show 1<(chargedSet r).card by omega)
  obtain ⟨a,ha,b,hb,hab⟩:=hN
  have hra:=charge_one_of_nonzero _ ((mem_chargedSet _ _).mp ha)
  have hrb:=charge_one_of_nonzero _ ((mem_chargedSet _ _).mp hb)
  have hs:∀u:Perm (n+1)→ℂ,(1:ℝ)*posNorm u≤posEnergy r u:=by
    apply sector_bound_of_eigen
    intro lam u hu he
    by_contra hbad
    have hl:lam<1:=lt_of_not_ge hbad
    let f:=lift r u
    have hm:=many_low_bond_means r hr u lam hl he
    have hB (B:Bond (n+1)):beta2 n*fiberNorm B f≤fiberEnergy B f:=by
      apply fiber_bound B f (beta2 n) _ (hm B)
      intro v hv
      rw[←deckMean_eq_allMean] at hv
      rw[←deckNorm_eq_allNorm,burntEnergy_eq_deckEnergy]
      exact burnt_gap_lower n (by omega) v hv
    have hG (B:Bond (n+1)) (h:avoids B a∧avoids B b):fiberNorm B f≤fiberEnergy B f:=
      good_bond_lower r u a b hab hra hrb B h.1 h.2 hsmall
    have hF (B:Bond (n+1)):fiberNorm B f-(1-beta2 n)*(if ¬(avoids B a∧avoids B b) then fiberNorm B f else 0)≤fiberEnergy B f:=by
      by_cases h:avoids B a∧avoids B b
      · simpa [h] using hG B h
      · simp only[h,not_false_eq_true,ite_true]
        linarith [hB B]
    have hall:=sum_le_sum (fun B:Bond (n+1)=>fun (_:B∈univ)=>hF B)
    rw[sum_sub_distrib,←mul_sum,sum_fiberNorm,sum_fiberEnergy] at hall
    have hbadnorm:=sum_bad_fiberNorm a b f
    have hbadnorm':(1-beta2 n)*(∑ B:Bond (n+1),if ¬(avoids B a∧avoids B b) then fiberNorm B f else 0)≤
        (1-beta2 n)*(4*allNorm f):=
      mul_le_mul_of_nonneg_left hbadnorm (sub_nonneg.mpr (beta2_lt_one (by omega:2≤n)).le)
    have hN0:0≤allNorm f:=sum_nonneg fun _ _=>Complex.normSq_nonneg _
    have htarget:(n:ℝ)*allNorm f≤(n:ℝ)*burntEnergy f:=by
      nlinarith [mul_le_mul_of_nonneg_right hbeta hN0]
    have hpositive:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
    have hnorm:allNorm f≤burntEnergy f:=by
      by_contra hb
      exact (not_lt_of_ge htarget) (mul_lt_mul_of_pos_left (lt_of_not_ge hb) hpositive)
    rw[←deckNorm_eq_allNorm,burntEnergy_eq_deckEnergy] at hnorm
    rw[deckNorm_lift,deckEnergy_lift,posEnergy_eigen _ _ lam he] at hnorm
    have huN:=posNorm_pos hu
    have hlt:lam*posNorm u<posNorm u:=by simpa using mul_lt_mul_of_pos_right hl huN
    have hlt':(2:ℝ)^(n+1)*(lam*posNorm u)<(2:ℝ)^(n+1)*posNorm u:=
      mul_lt_mul_of_pos_left hlt (by positivity)
    norm_num at hnorm
    exact (not_lt_of_ge hnorm) hlt
  intro u
  simpa using hs u

end
end Pancake
