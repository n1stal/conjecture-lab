module

public import PancakeSixForms
public import PancakePositiveSingle
public import PancakeThree
public import PairM6Final
public import NaturalHalfPositive

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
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

theorem naturalBeta_le_one (c:ℝ) (hn:2≤n):naturalBeta n c≤1:=by
  let v:Fin n→ℂ:=twoTrial 0
  have hv:v≠0:=by
    intro h
    have hh:=congrFun h (⟨0,by omega⟩:Fin n)
    simp[v,twoTrial] at hh
  have h:=naturalBeta_le_trial c v hv
  change _≤naturalEnergy c (twoTrial 0)/naturalNorm (twoTrial 0) at h
  rw[twoTrial_energy hn,twoTrial_norm hn] at h
  simpa using h

theorem six_sector_lower (hn:7≤n) (r:Fin n→ZMod 6) (hr:r≠0)
    (u:Perm n→ℂ):beta2 n*posNorm u≤posEnergy r u:=by
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  by_cases ht:(fun i=>third6 (r i))=0
  · exact six_pure_order_two r hr ht (by omega) u
  · by_cases hs:∃x t,t≠0∧(fun i=>third6 (r i))=singleCharge x t
    · obtain ⟨x,t,ht0,hform⟩:=hs
      by_cases hpar:(fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)=0
      · obtain ⟨a,ha,hroot,hrmap⟩:=six_pure_single r x t ht0 hform hpar
        rw[hrmap]
        have hh:=beta2_le_positive_half (by omega:4≤n)
        have hu:=mul_le_mul_of_nonneg_right hh hN
        refine le_trans hu ?_
        obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
        exact single_positive_lower (n:=k) (m:=6) x a (1/2) (by norm_num) (by norm_num) hroot
          (naturalBeta_le_one _ (by omega)) u
      · exact six_single_signed_lower (by omega) r x t ht0 hform hpar u
    · by_cases hp:∃x y t,x≠y∧t≠0∧(fun i=>third6 (r i))=oppositeCharge x y t
      · obtain ⟨x,y,t,hxy,ht0,hform⟩:=hp
        have hh:=pair6_lower_beta hn (aggNorm (pairProject x y hxy) u)
        rw[pairNorm_aggregate] at hh
        exact le_trans hh (six_pair_lower r x y hxy t ht0 hform u)
      · have hh:=six_non_sparse_lower r ht hs hp u
        exact le_trans (by simpa using mul_le_mul_of_nonneg_right (beta2_lt_one (by omega:2≤n)).le hN) hh

theorem six_full_lower (n:ℕ) (hn:7≤n):
    ∀ f:Deck 6 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f:=by
  intro f hf
  apply deck_bound_of_sector_bound _ _ f hf
  intro r u hu
  by_cases hr:r=0
  · subst r
    have hm:=hu.resolve_left (by simp)
    have h:=unsigned_gap_all n u hm
    rw[unsignedEnergy_eq (m:=6)] at h
    have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right (beta2_lt_one (by omega:2≤n)).le hN) h
  · exact six_sector_lower hn r hr u

theorem six_large_gap_equality (n:ℕ) (hn:7≤n):
    normalizedFullGap 6 n=beta2 n∧normalizedSchreierGap 6 n=beta2 n:=by
  apply full_schreier_eq_of_lower_witness n (by omega) _ (six_full_lower n hn)
  apply orderTwo_schreier_witness n (by omega) (3:ZMod 6) (by decide)
  rw[root6_three]
  simp

#print axioms six_large_gap_equality
end
end Pancake
