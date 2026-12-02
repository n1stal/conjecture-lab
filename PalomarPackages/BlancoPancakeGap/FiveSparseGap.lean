module

public import FiveBetaAnalytic
public import PancakeAbsSparse
public import PancakePositiveSingle
public import NaturalHarmonicExact
public import SmallSixTrial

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

theorem beta2_ge_77 (n:ℕ) (hn:6≤n): (77/100:ℝ)≤beta2 n:=by
  by_cases h6:n=6
  · subst n
    linarith[smallNatural6]
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
    rw[Nat.add_comm]
    have hl:5≤l:=by omega
    have hden:(9/2:ℝ)≤(l+2:ℝ)-exactS l:=by
      have hH:=harmonic_bound (by omega:3≤l)
      have hL:(5:ℝ)≤l:=by exact_mod_cast hl
      linarith[exactS_le_harmonic l]
    have hh:=beta2_exact_schur (show 0<(l+2:ℝ)-exactS l by linarith)
    have hq:1/((l+2:ℝ)-exactS l)≤1/(9/2:ℝ):=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    linarith

theorem beta5_negative_mix (n:ℕ) (hn:2≤n):
    naturalBeta n (-b5)≤b5*beta2 n+(1-b5)*2:=by
  have hb:0<b5:=by linarith[b5_bounds.1]
  have hb1:b5<81/100:=by linarith[b5_bounds.2]
  by_cases h6:6≤n
  · have hB:=naturalBeta_le_one (-b5) hn
    have hL:=mul_le_mul_of_nonneg_left (beta2_ge_77 n h6) hb.le
    nlinarith
  · have hh:=beta5_neg_upper_table n hn (by omega)
    have hB:=beta2_ge_half (by omega:0<n)
    interval_cases n
    · norm_num[betaUpperN] at hh
      nlinarith [mul_le_mul_of_nonneg_left hB hb.le]
    · norm_num[betaUpperN] at hh
      nlinarith [mul_le_mul_of_nonneg_left hB hb.le]
    · norm_num[betaUpperN] at hh
      nlinarith [mul_le_mul_of_nonneg_left smallNatural4 hb.le]
    · norm_num[betaUpperN] at hh
      nlinarith [mul_le_mul_of_nonneg_left smallNatural5 hb.le]

theorem five_single_lower (hn:2≤n) (x:Fin n) (t:ZMod 5) (ht:t≠0) (u:Perm n→ℂ):
    beta5 n*posNorm u≤posEnergy (singleCharge x t) u:=by
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  rcases root5_nonzero_choices t ht with hpos|hneg
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    exact single_positive_lower (n:=k) (m:=5) x t a5 (by linarith[a5_bounds.1]) (by linarith[a5_bounds.2])
      hpos (naturalBeta_le_one _ hn) u
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    exact single_negative_lower (n:=k) (m:=5) x t b5 (by linarith[b5_bounds.1]) (by linarith[b5_bounds.2])
      hneg (beta5_negative_mix _ hn) u

theorem beta5_two_upper : beta5 2≤1-a5:=by
  let t:ℝ:= -a5/b5
  let v:Fin 2→ℂ:=twoTrial t
  have hv:v≠0:=by
    intro h
    have hh:=congrFun h 0
    simp[v,twoTrial] at hh
  apply le_trans (min_le_right _ _) (naturalBeta_le_trial (-b5) v hv |>.trans ?_)
  apply (div_le_iff₀ (naturalNorm_pos hv)).2
  change naturalEnergy (-b5) (twoTrial t)≤(1-a5)*naturalNorm (twoTrial t)
  rw[twoTrial_energy (by decide),twoTrial_norm (by decide)]
  have hb:0<b5:=by linarith[b5_bounds.1]
  have hba:b5^2=a5*(1+b5+a5):=by rw[b5_eq];nlinarith[a5_sq]
  dsimp[t]
  field_simp [hb.ne']
  nlinarith[congrArg (fun z:ℝ=>z*a5) hba]

theorem pair2_singleton (w:PairState 2→ℝ) (c:ℝ):
    pairEnergy c w=(1-c)*pairNorm w:=by
  have he:∀p q:PairState 2,p=q:=by
    intro p q
    have hp:=pair_lt p
    have hq:=pair_lt q
    have p1:=p.a.isLt
    have p2:=p.b.isLt
    have q1:=q.a.isLt
    have q2:=q.b.isLt
    exact pair_ext _ _ (by omega) (by omega)
  unfold pairEnergy pairNorm
  rw[mul_sum]
  apply sum_congr rfl
  intro p hp
  rw[Fin.sum_univ_two]
  have ha:p.a.val=0:=by have:=pair_lt p;have:=p.b.isLt;omega
  have hb:p.b.val=1:=by have:=pair_lt p;have:=p.b.isLt;omega
  simp only[he (pairFlip p 0) p,he (pairFlip p 1) p,pairWeight,pairCross,ha,hb]
  norm_num
  ring

theorem five_positive_pair_lower (hn:2≤n) (x y:Fin n) (hxy:x≠y) (t:ZMod 5)
    (hroot:(root t).re=a5) (u:Perm n→ℂ):
    beta5 n*posNorm u≤posEnergy (oppositeCharge x y t) u:=by
  let v:=aggNorm (pairProject x y hxy) u
  have hN:0≤pairNorm v:=sum_nonneg fun _ _=>sq_nonneg _
  have hp:0<a5:=by linarith[a5_bounds.1]
  have hU:a5≤31/100:=by linarith[a5_bounds.2]
  have hh (c:ℝ) (hc:a5≤c):pairEnergy c v≤posEnergy (oppositeCharge x y t) u:=by
    apply sector_pair_abs_bound _ x y hxy c (by linarith)
    intro p k
    rw[opposite_weight_general x y hxy t p k,hroot]
    unfold pairWeight
    split_ifs
    · rw[abs_of_pos hp];exact hc
    · norm_num
  have hnrm:pairNorm v=posNorm u:=pairNorm_aggregate x y hxy u
  rw[←hnrm]
  by_cases h2:n=2
  · subst n
    have he:=hh a5 le_rfl
    rw[pair2_singleton] at he
    exact le_trans (mul_le_mul_of_nonneg_right beta5_two_upper hN) he
  · have h3:3≤n:=by omega
    have hL:=pair5_lower hn v
    have HB:beta5 n≤1-eps5 n:=by
      by_cases h4:4≤n
      · simpa[eps5,div_div] using (beta5_upper_tail n h4).le
      · have hT:=beta5_upper_table n hn (by omega)
        have he:n=3:=by omega
        subst n
        norm_num[betaUpperN,eps5] at hT ⊢
        linarith
    exact le_trans (mul_le_mul_of_nonneg_right HB hN) (hL.trans (hh _ hU))

end
end Pancake
