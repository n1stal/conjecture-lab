module

public import PancakeSixRoots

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

def killedWeight (s:Fin n→ZMod 2) (x:Fin n) (p:Perm n) (k:Fin n):ℝ :=
  if (p x).val≤k.val then 0 else weight s p k

def killedEnergy (s:Fin n→ZMod 2) (x:Fin n) (u:Perm n→ℂ):ℝ :=
  ∑ p,∑ k:Fin n,(Complex.normSq (u p)-killedWeight s x p k*(conj (u p)*u (posFlip k p)).re)

theorem killedEnergy_lower (s:Fin n→ZMod 2) (x:Fin n) (u:Perm n→ℂ):
    posNorm u≤killedEnergy s x u := by
  have hflip (p:Perm n) (k:Fin n):killedWeight s x (posFlip k p) k=killedWeight s x p k:=by
    unfold killedWeight
    simp only [posFlip_apply,reverseAt_touched,weight_flip]
  have hpos (p:Perm n) (k:Fin n):|killedWeight s x p k|≤1:=by
    unfold killedWeight
    split_ifs
    · norm_num
    · exact abs_weight_le_one _ _ _
  have he : (∑ p:Perm n,∑ k:Fin n,(1-|killedWeight s x p k|)*Complex.normSq (u p))≤killedEnergy s x u:=by
    unfold killedEnergy
    have h := sum_le_sum (fun p:Perm n=>fun (_:p∈univ)=>sum_le_sum (fun k:Fin n=>fun (_:k∈univ)=>
      sub_le_sub_left (weighted_transfer_bound (killedWeight s x p k) (u p) (u (posFlip k p))) (Complex.normSq (u p))))
    apply le_trans _ h
    apply le_of_eq
    rw[sum_comm]
    conv_rhs=>rw[sum_comm]
    apply sum_congr rfl
    intro k hk
    have hi:(∑p:Perm n,|killedWeight s x p k| *Complex.normSq (u (posFlip k p)))=∑p:Perm n,|killedWeight s x p k| *Complex.normSq (u p):=by
      calc
        _=∑p:Perm n,|killedWeight s x (posFlip k p) k| *Complex.normSq (u (posFlip k p)):=by
          apply sum_congr rfl;intro p hp;rw[hflip]
        _=_:=(posFlipEquiv k).sum_comp (fun p=>|killedWeight s x p k| *Complex.normSq (u p))
    have hE (p:Perm n):|killedWeight s x p k| *((Complex.normSq (u p)+Complex.normSq (u (posFlip k p)))/2)
        =(1/2:ℝ)*(|killedWeight s x p k| *Complex.normSq (u p)+|killedWeight s x p k| *Complex.normSq (u (posFlip k p))):=by ring
    simp_rw[hE,sum_sub_distrib,←mul_sum,sum_add_distrib,hi,sub_mul,one_mul]
    rw[sum_sub_distrib]
    ring
  refine le_trans ?_ he
  rw[posNorm_eq_normSq]
  apply sum_le_sum
  intro p hp
  rw[←sum_mul]
  have hh:1≤∑ k:Fin n,(1-|killedWeight s x p k|):=by
    have hk:1-|killedWeight s x p (p x)|=1:=by simp[killedWeight]
    calc
      1=_:=hk.symm
      _≤_:=single_le_sum (fun k _=>sub_nonneg.mpr (hpos p k)) (mem_univ (p x))
  simpa using mul_le_mul_of_nonneg_right hh (Complex.normSq_nonneg (u p))

theorem weight6_single_decomp (r:Fin n→ZMod 6) (x:Fin n) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=singleCharge x t) (p:Perm n) (k:Fin n):
    weight r p k=1/2*weight ((fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)) p k+
      1/2*killedWeight (fun i=>parity6 (r i)) x p k :=by
  rw[weight6_signed,hr,chargeSum_single,killedWeight]
  unfold weight
  rw[chargeSum_add,chargeSum_single,root_add]
  by_cases h:(p x).val≤k.val
  · rw[ite_eq_left h,ite_eq_right ht,ite_eq_left h,ite_eq_left h,root_one_two,mul_neg,mul_one,neg_re]
    ring
  · rw[ite_eq_right h,ite_eq_right h,ite_eq_right h,ite_eq_left rfl,root_zero,mul_one]
    ring

theorem six_single_mix (r:Fin n→ZMod 6) (x:Fin n) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=singleCharge x t) (u:Perm n→ℂ):
    posEnergy r u=1/2*posEnergy ((fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)) u+
      1/2*killedEnergy (fun i=>parity6 (r i)) x u :=by
  rw[posEnergy_expand,posEnergy_expand,killedEnergy,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw[mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw[weight6_single_decomp r x t ht hr]
  ring

theorem six_single_signed_lower (hn:2≤n) (r:Fin n→ZMod 6) (x:Fin n) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=singleCharge x t)
    (hpar:(fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)≠0) (u:Perm n→ℂ):
    beta2 n*posNorm u≤posEnergy r u :=by
  rw[six_single_mix r x t ht hr]
  have hB:=sector_burnt_nonzero _ hpar (by omega) u
  have hK:=killedEnergy_lower (fun i=>parity6 (r i)) x u
  have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (beta2_lt_one hn).le hN]

theorem six_single_positive_form (r:Fin n→ZMod 6) (x:Fin n) (t:ZMod 3) (ht:t≠0)
    (hr:(fun i=>third6 (r i))=singleCharge x t)
    (hpar:(fun i=>parity6 (r i))+singleCharge x (1:ZMod 2)=0) (p:Perm n) (k:Fin n):
    weight r p k=singleWeight (1/2) x p k :=by
  rw[weight6_single_decomp r x t ht hr,hpar,killedWeight,singleWeight]
  have hp:weight (0:Fin n→ZMod 2) p k=1:=by simp[weight,chargeSum]
  rw[hp]
  by_cases h:(p x).val≤k.val
  · rw[ite_eq_left h,ite_eq_left h];norm_num
  · rw[ite_eq_right h,ite_eq_right h]
    have hpar' : chargeSum (fun i=>parity6 (r i)) p k=0:=by
      have hh:=congrArg (fun q=>chargeSum q p k) hpar
      rw[chargeSum_add,chargeSum_single,ite_eq_right h,add_zero] at hh
      simpa [chargeSum] using hh
    rw[weight,hpar',root_zero]
    norm_num

end
end Pancake
