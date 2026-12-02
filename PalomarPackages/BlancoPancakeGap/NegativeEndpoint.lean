module

public import NegativeTrial
public import NegativeMargin
public import NegativeFinite
public import PancakeSevenCos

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem negA_all {n:ℕ}(hn:3≤ n):negA n cNeg< 0:=by
  by_cases h:64≤ n
  · exact negA_large h
  · exact negA_finite hn (by omega)

theorem pair_strict_negative_endpoint {n:ℕ}(hn:2≤ n)(c:ℝ)(hc:cNeg≤ c):
    ∃v:PairState n→ℝ,(∀p,0≤ v p)∧0< pairNorm v∧pairEnergy c v< beta2 n*pairNorm v:=by
  by_cases h:n=2
  · subst n
    let v:PairState 2→ℝ:=distTrial (fun _=>1)
    have hN:pairNorm v=1:=by unfold v;rw [distTrial_norm];norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ]
    have hE:pairEnergy c v=1-c:=by
      unfold v
      rw [distTrial_energy]
      norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,windowNat]
    have h0:0≤ cNeg:=by norm_num [cNeg]
    have hb:=beta2_ge_half (show 0< (2:ℕ) by omega)
    refine ⟨v,fun _=>by unfold v distTrial;norm_num,by rw [hN];norm_num,?_⟩
    rw [hN,hE,mul_one]
    unfold cNeg at hc
    linarith
  · have hn3:3≤ n:=by omega
    let v:=negTrial n cNeg
    have hc1:cNeg< 1:=by norm_num [cNeg]
    have hc0:0≤ cNeg:=by norm_num [cNeg]
    have hv:∀p,0≤ v p:=negTrial_nonneg hn3 cNeg hc0 hc1
    have hN:0< pairNorm v:=negTrial_norm_pos hn3 cNeg
    have hB:=neg_beta_lower hn
    have hL:pairEnergy cNeg v< negLambda n*pairNorm v:=by
      have h:=neg_trial_quad_upper hn3 cNeg hc0 hc1
      change pairEnergy cNeg v-negLambda n*pairNorm v≤_ at h
      linarith [negA_all hn3]
    have hE:=pairEnergy_antitone cNeg c hc v hv
    exact ⟨v,hv,hN,(hE.trans_lt hL).trans_le (mul_le_mul_of_nonneg_right hB hN.le)⟩

theorem pair_strict_negative_maxCos {m n:ℕ}(hm:7≤ m)(hn:2≤ n):
    ∃v:PairState n→ℝ,(∀p,0≤ v p)∧0< pairNorm v∧pairEnergy (maxCos m) v< beta2 n*pairNorm v:=
  pair_strict_negative_endpoint hn _ (by unfold cNeg; exact (maxCos_ge_623 hm).le)

#print axioms pair_strict_negative_maxCos
end
end Pancake
