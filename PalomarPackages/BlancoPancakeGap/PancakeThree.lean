module

public import PancakeSparseCharge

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
set_option maxHeartbeats 200000

theorem posFlip_zero (p:Perm n) (k:Fin n) (hk:k.val=0):posFlip k p=p := by
  ext i
  rw [posFlip_apply]
  by_cases h:(p i).val≤k.val
  · rw[reverseAt_val_le _ _ h];omega
  · rw[reverseAt_val_gt _ _ (by omega)]

theorem opposite3_weight (x y:Fin n) (hxy:x≠y) (t:ZMod 3) (ht:t≠0) (p:Perm n) (k:Fin n):
    weight (oppositeCharge x y t) p k=if pairCross (pairProject x y hxy p) k then -1/2 else 1 := by
  obtain ⟨hc,hn⟩:=opposite_cross x y hxy t p k
  unfold weight
  split_ifs with h
  · rcases hc h with h1|h1
    · rw[h1,root3_nonzero_re t ht]
    · rw[h1,root3_nonzero_re _ (neg_ne_zero.mpr ht)]
  · rw[hn h,root_zero]
    norm_num

def threeBonus (q:PairState n) (k:Fin n):ℝ:=if q.a.val=0 ∧ k.val=0 then 1 else 0

theorem threeBonus_sum (hn:0<n) (v:PairState n→ℝ):
    (∑ q:PairState n,∑ k:Fin n,threeBonus q k*(v q)^2)=boundaryBonus v := by
  unfold boundaryBonus
  apply sum_congr rfl
  intro q hq
  by_cases h:q.a.val=0
  · rw[ite_eq_left h]
    simp only [threeBonus,h,true_and,ite_mul,one_mul,zero_mul]
    have he (k:Fin n):k.val=0↔k=⟨0,hn⟩:=⟨fun e=>Fin.ext e,fun e=>congrArg Fin.val e⟩
    simp_rw[he,sum_ite_eq',mem_univ,ite_true]
  · simp[threeBonus,h]

theorem opposite3_lower (hn:2≤n) (x y:Fin n) (hxy:x≠y) (t:ZMod 3) (ht:t≠0)
    (u:Perm n→ℂ): (1-eps3 n)*posNorm u ≤ posEnergy (oppositeCharge x y t) u := by
  have hE:=sector_pair_aggregate (oppositeCharge x y t) x y hxy (1/2) (by norm_num) u threeBonus (by
    intro p k
    let q:=pairProject x y hxy p
    have hw:=opposite3_weight x y hxy t ht p k
    change weight (oppositeCharge x y t) p k*(conj (u p)*u (posFlip k p)).re≤pairWeight (1/2) q k*‖u p‖*‖u (posFlip k p)‖-threeBonus q k*Complex.normSq (u p)
    by_cases hb:q.a.val=0 ∧ k.val=0
    · have hc:pairCross q k:=by
        unfold pairCross
        have hlt:=pair_lt q
        exact ⟨by omega,by omega⟩
      rw[threeBonus,ite_eq_left hb,pairWeight,ite_eq_left hc,posFlip_zero p k hb.2]
      rw[show weight (oppositeCharge x y t) p k= -1/2 by rw[hw];exact ite_eq_left hc]
      simp only [Complex.conj_mul',ofReal_re]
      rw [Complex.normSq_eq_norm_sq]
      simp
      ring_nf
      norm_cast
    · rw[threeBonus,ite_eq_right hb,zero_mul,sub_zero]
      apply transfer_abs_norm
      rw[hw]
      change |if pairCross q k then (-1/2:ℝ) else 1|≤pairWeight (1/2) q k
      unfold pairWeight
      split_ifs <;> norm_num)
  rw[threeBonus_sum (by omega)] at hE
  have hh:=pair3_lower hn (aggNorm (pairProject x y hxy) u)
  rw[pairNorm_aggregate] at hh
  exact le_trans hh hE

theorem three_potential_lower (hn:2≤n) (r:Fin n→ZMod 3) (hr:r≠0)
    (h1:¬∃ x t,t≠0∧r=singleCharge x t)
    (h2:¬∃ x y t,x≠y∧t≠0∧r=oppositeCharge x y t)
    (u:Perm n→ℂ):posNorm u≤posEnergy r u := by
  have hp:∀p:Perm n,1≤∑ k:Fin n,((1:ℝ)-|weight r p k|):=by
    intro p
    obtain ⟨k,l,hkl,hk,hl⟩:=two_active_prefix r hr h1 h2 p
    have hsum : ∑ j∈({k,l}:Finset (Fin n)),(1-|weight r p j|)=1:=by
      rw[sum_insert (by simpa using hkl),sum_singleton]
      unfold weight
      rw[root3_nonzero_re _ hk,root3_nonzero_re _ hl]
      norm_num
    calc
      1 = _ := hsum.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j hj _=>sub_nonneg.mpr (abs_weight_le_one r p j))
  simpa using sector_bound_of_potential r 1 hp u

theorem three_sector_lower (hn:2≤n) (r:Fin n→ZMod 3) (hr:r≠0)
    (u:Perm n→ℂ):naturalBeta n (-1/2)*posNorm u≤posEnergy r u := by
  have hlt:=naturalBeta_upper3 hn
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hfrac:0<1/(4*(n:ℝ)):=by positivity
  by_cases hs:∃x t,t≠0∧r=singleCharge x t
  · obtain ⟨x,t,ht,rfl⟩:=hs
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: n≠0)
    have hroot:(root t).re= -(1/2:ℝ):=by simpa only [neg_div] using root3_nonzero_re t ht
    have hc:naturalBeta (k+1) (-(1/2:ℝ))≤(1/2:ℝ)*beta2 (k+1)+(1-1/2)*2:=by
      have hb:=beta2_ge_half (by omega:0<k+1)
      have hlt' : naturalBeta (k+1) (-(1/2:ℝ)) < 1-1/(4*((k+1:ℕ):ℝ)) := by
        simpa only [neg_div] using hlt
      linarith
    have hh := single_negative_lower (n:=k) (m:=3) x t (1/2) (by norm_num) (by norm_num) hroot hc u
    simpa only [←neg_div] using hh
  · by_cases hd:∃x y t,x≠y∧t≠0∧r=oppositeCharge x y t
    · obtain ⟨x,y,t,hxy,ht,rfl⟩:=hd
      have hh:=opposite3_lower hn x y hxy t ht u
      exact le_trans (mul_le_mul_of_nonneg_right (by simpa[eps3] using hlt.le) hN) hh
    · have hh:=three_potential_lower hn r hr hs hd u
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right (show naturalBeta n (-1/2)≤1 by linarith) hN]) hh

theorem three_full_lower (n:ℕ) (hn:2≤n):
    ∀f:Deck 3 n→ℂ,deckMean f=0→naturalBeta n (-1/2)*deckNorm f≤deckEnergy f := by
  intro f hf
  apply deck_bound_of_sector_bound _ _ f hf
  intro r u hu
  by_cases hr:r=0
  · subst r
    have hm:=hu.resolve_left (by simp)
    have h:=unsigned_gap_all n u hm
    rw[unsignedEnergy_eq (m:=3)] at h
    have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
    have hh:=naturalBeta_upper3 hn
    have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have hfrac:0<1/(4*(n:ℝ)):=by positivity
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right (show naturalBeta n (-1/2)≤1 by linarith) hN]) h
  · exact three_sector_lower hn r hr u

theorem general_schreier_witness {m:ℕ} [NeZero m] (n:ℕ) (hn:0<n) (r:ZMod m) (hr:r≠0):
   ∃f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=naturalBeta n (root r).re*schreierNorm f := by
  obtain ⟨v,hv,he⟩:=naturalBeta_eigen (root r).re hn
  let w:Fin n→ℂ:=fun p=>v p.rev
  have hw:w≠0:=by
    intro h
    apply hv
    funext i
    have hi:=congrFun h i.rev
    simpa[w] using hi
  let f:=schreierChar r w
  refine ⟨f,schreierChar_mean_nonzero r hr _,schreierChar_norm_pos _ _ hw,?_⟩
  apply schreierEnergy_eigen
  funext s
  unfold f
  rw[schreierChar_lap]
  have h:=revOnePos_natural (root r).re v s.1.rev
  rw[he] at h
  simp only[Fin.rev_rev] at h
  unfold schreierChar
  change root (r*s.2)*onePosLap (root r).re w s.1=_
  rw[h]
  unfold w
  ring

theorem three_gap_equality (n:ℕ) (hn:2≤n):
    normalizedFullGap 3 n=naturalBeta n (-1/2)∧normalizedSchreierGap 3 n=naturalBeta n (-1/2) := by
  apply full_schreier_eq_of_lower_witness n (by omega) _ (three_full_lower n hn)
  have h:=general_schreier_witness n (by omega) (1:ZMod 3) (by decide)
  rw[root3_nonzero_re _ (by decide)] at h
  exact h

#print axioms three_gap_equality
end
end Pancake
