module

public import PancakeAbsModel
public import PancakePairLift
public import PancakeFiveRoots
public import PositiveEndpoint
public import PancakeMergeCount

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

theorem absPair_lower_agg (r:Fin n→ZMod m) (x y:Fin n) (hxy:x≠y)
    (c:ℝ) (hc:0≤c) (h:∀p:Perm n,∀k:Fin n,|weight r p k|≤pairWeight c (pairProject x y hxy p) k)
    (v:Perm n→ℝ):
    pairEnergy c (aggNorm (pairProject x y hxy) (fun p=>v p))≤absPosEnergy r v:=by
  have hh:=aggregate_energy (pairProject x y hxy) posFlip (fun k p=>pairFlip p k) posFlip_involutive
    pairFlip_involutive (pairProject_flip x y hxy) (fun p k=>|weight r p k|) (pairWeight c) (fun _ _=>0)
    (pairWeight_nonneg c hc) (fun p=> (v p:ℂ)) (by
      intro p k
      simp only[zero_mul,sub_zero]
      exact transfer_abs_norm _ _ _ _ (by rw[abs_abs];exact h p k))
  have hE:(∑p:Perm n,∑k:Fin n,(Complex.normSq (↑(v p):ℂ)-|weight r p k| *(conj (↑(v p):ℂ)*↑(v (posFlip k p))).re))
      =absPosEnergy r v:=by
    unfold absPosEnergy
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro k hk
    simp[Complex.normSq_apply,Complex.mul_re]
    ring
  rw[hE] at hh
  simpa[pairEnergy,mul_assoc] using hh

theorem absPair_norm (x y:Fin n) (hxy:x≠y) (v:Perm n→ℝ):
    pairNorm (aggNorm (pairProject x y hxy) (fun p=>v p))=absPosNorm v:=by
  unfold pairNorm absPosNorm
  rw[sum_aggNorm]
  apply sum_congr rfl
  intro p hp
  simp[Complex.normSq_apply]
  ring

theorem abs_opposite5_lower (x y:Fin n) (hxy:x≠y) (t:ZMod 5) (ht:t≠0)
    (G:ℝ) (hG:∀w:PairState n→ℝ,G*pairNorm w≤pairEnergy b5 w)
    (v:Perm n→ℝ):G*absPosNorm v≤absPosEnergy (oppositeCharge x y t) v:=by
  have hb:0≤b5:=by linarith[b5_eq,a5_bounds.1]
  have hh:=absPair_lower_agg (oppositeCharge x y t) x y hxy b5 hb (by
    intro p k
    rw[opposite_weight_general x y hxy t p k]
    unfold pairWeight
    split_ifs
    · exact abs_root5_le_b t ht
    · norm_num) v
  have h:=hG (aggNorm (pairProject x y hxy) (fun p=>v p))
  rw[absPair_norm] at h
  exact le_trans h hh

theorem onePos_energy_natural (c:ℝ) (v:Fin n→ℝ):
    (∑p:Fin n,∑k:Fin n,((v p)^2-(if p.val≤k.val then c else 1)*v p*v (reverseAt k p)))=
      naturalEnergy c (fun i=>(v i.rev:ℂ)):=by
  let w:Fin n→ℂ:=fun p=>v p
  have h (p:Fin n):
      (∑k:Fin n,((v p)^2-(if p.val≤k.val then c else 1)*v p*v (reverseAt k p)))=
      (conj (w p)*onePosLap c w p).re:=by
    unfold onePosLap
    rw[mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro k hk
    by_cases ht:p.val≤k.val
    · rw[ite_eq_left ht,ite_eq_left ht]
      simp[w,Complex.mul_re,Complex.sub_re]
      ring
    · rw[ite_eq_right ht,ite_eq_right ht]
      have he:reverseAt k p=p:=Fin.ext (reverseAt_val_gt _ _ (Nat.lt_of_not_ge ht))
      rw[he]
      simp
      ring
  simp_rw[h]
  unfold naturalEnergy
  rw[Complex.re_sum]
  apply Fintype.sum_equiv ((Fin.rev_involutive.toPerm _))
  intro p
  change (conj (w p)*onePosLap c w p).re=
    (conj (↑(v p.rev.rev):ℂ)*naturalMat c (fun i=>(v i.rev:ℂ)) p.rev).re
  have hh:=revOnePos_natural c (fun i=>(v i.rev:ℂ)) p.rev
  simp only[Fin.rev_rev] at hh ⊢
  rw[←hh]

theorem abs_single_lower (x:Fin n) (t:ZMod m) (v:Perm n→ℝ):
    naturalBeta n |(root t).re| *absPosNorm v≤absPosEnergy (singleCharge x t) v:=by
  let c:ℝ:=|(root t).re|
  let π:Perm n→Fin n:=fun p=>p x
  let u:Perm n→ℂ:=fun p=>v p
  let w:Fin n→ℝ:=aggNorm π u
  have hc:0≤c:=abs_nonneg _
  have hw (p:Perm n) (k:Fin n):|weight (singleCharge x t) p k|=if (p x).val≤k.val then c else 1:=by
    rw[weight,chargeSum_single]
    split_ifs <;> simp[c]
  have h:=aggregate_energy π posFlip reverseAt posFlip_involutive reverseAt_involutive
    (fun k p=>posFlip_apply k p x) (fun p k=>|weight (singleCharge x t) p k|)
    (fun q k=>if q.val≤k.val then c else 1) (fun _ _=>0) (by intro q k;split_ifs <;> linarith)
    u (by
      intro p k
      rw[hw p k]
      simp only[zero_mul,sub_zero]
      exact transfer_abs_norm _ _ _ _ (by split_ifs <;> simp[c,abs_of_nonneg hc]))
  have hE:(∑p:Perm n,∑k:Fin n,(Complex.normSq (u p)-|weight (singleCharge x t) p k| *(conj (u p)*u (posFlip k p)).re))
      =absPosEnergy (singleCharge x t) v:=by
    unfold absPosEnergy
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro k hk
    simp[u,Complex.normSq_apply,Complex.mul_re]
    ring
  rw[hE] at h
  simp only[zero_mul,add_zero] at h
  change (∑q:Fin n,∑k:Fin n,((w q)^2-(if q.val≤k.val then c else 1)*w q*w (reverseAt k q)))≤_ at h
  rw[onePos_energy_natural] at h
  have hN:naturalNorm (fun i=>(w i.rev:ℂ))=absPosNorm v:=by
    rw[naturalNorm_eq_norm_sq]
    simp_rw[Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hrev:(∑i:Fin n,(w i.rev)^2)=∑i:Fin n,(w i)^2:=
      Equiv.sum_comp (Fin.rev_involutive.toPerm _) (fun q=>(w q)^2)
    rw[hrev]
    have hh:=sum_aggNorm π u
    change (∑q:Fin n,(w q)^2)=_ at hh
    unfold absPosNorm
    simp_rw[pow_two] at hh ⊢
    rw[hh]
    apply sum_congr rfl
    intro p hp
    simp[u,Complex.normSq_apply]
  have hB:=naturalBeta_lower c (fun i=>(w i.rev:ℂ))
  rw[hN] at hB
  exact hB.trans h

end
end Pancake
