module

public import PancakeManyGap
public import PancakeFiveRoots
public import PancakePairLift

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

def residualWeight (r:Fin n→ZMod m) (s:Fin n→ZMod 2) (alpha:ℝ) (p:Perm n) (k:Fin n):ℝ :=
  weight r p k-alpha*weight s p k

theorem signed_mix_potential (r:Fin n→ZMod m) (s:Fin n→ZMod 2) (alpha:ℝ)
    (u:Perm n→ℂ):
    alpha*posEnergy s u+
    (∑p:Perm n,∑k:Fin n,(1-alpha-|residualWeight r s alpha p k|)*Complex.normSq (u p))≤posEnergy r u:=by
  rw[posEnergy_expand,posEnergy_expand]
  rw[mul_sum,←sum_add_distrib]
  simp_rw[mul_sum,←sum_add_distrib]
  have hpoint (p:Perm n) (k:Fin n):
      alpha*(Complex.normSq (u p)-weight s p k*(conj (u p)*u (posFlip k p)).re)+
        ((1-alpha)*Complex.normSq (u p)-residualWeight r s alpha p k*(conj (u p)*u (posFlip k p)).re)
      =Complex.normSq (u p)-weight r p k*(conj (u p)*u (posFlip k p)).re:=by
    unfold residualWeight
    ring
  simp_rw[←hpoint]
  rw[sum_comm]
  conv_rhs=>rw[sum_comm]
  apply sum_le_sum
  intro k hk
  have hS:(∑p:Perm n,|residualWeight r s alpha p k| *Complex.normSq (u (posFlip k p)))=
      ∑p:Perm n,|residualWeight r s alpha p k| *Complex.normSq (u p):=by
    calc
      _=∑p:Perm n,|residualWeight r s alpha (posFlip k p) k| *Complex.normSq (u (posFlip k p)):=by
        apply sum_congr rfl
        intro p hp
        unfold residualWeight
        rw[weight_flip,weight_flip]
      _=_:=(posFlipEquiv k).sum_comp (fun p=>|residualWeight r s alpha p k| * Complex.normSq (u p))
  have hpoint2 (p:Perm n):
      |residualWeight r s alpha p k| *((Complex.normSq (u p)+Complex.normSq (u (posFlip k p)))/2)=
      (1/2:ℝ)*(|residualWeight r s alpha p k| *Complex.normSq (u p)+
        |residualWeight r s alpha p k| *Complex.normSq (u (posFlip k p))):=by ring
  have hsum:(∑p:Perm n,|residualWeight r s alpha p k| *((Complex.normSq (u p)+Complex.normSq (u (posFlip k p)))/2))
      =∑p:Perm n,|residualWeight r s alpha p k| *Complex.normSq (u p):=by
    simp_rw[hpoint2,←mul_sum,sum_add_distrib,hS]
    ring
  have hL:(∑p:Perm n,residualWeight r s alpha p k*(conj (u p)*u (posFlip k p)).re)≤
      ∑p:Perm n,|residualWeight r s alpha p k| *Complex.normSq (u p):=by
    rw[←hsum]
    exact sum_le_sum (fun p _=>weighted_transfer_bound _ _ _)
  simp_rw[sum_add_distrib,sum_sub_distrib,sub_mul]
  rw[sum_sub_distrib]
  linarith

theorem signed_mix_lower_of_row (r:Fin n→ZMod m) (s:Fin n→ZMod 2) (alpha T C:ℝ)
    (ha:0≤alpha) (hS:∀u:Perm n→ℂ,T*posNorm u≤posEnergy s u)
    (hrow:∀p:Perm n,C≤∑k:Fin n,(1-alpha-|residualWeight r s alpha p k|))
    (u:Perm n→ℂ):(alpha*T+C)*posNorm u≤posEnergy r u:=by
  have hm:=signed_mix_potential r s alpha u
  have hS':=mul_le_mul_of_nonneg_left (hS u) ha
  have hR:C*posNorm u≤∑p:Perm n,∑k:Fin n,(1-alpha-|residualWeight r s alpha p k|)*Complex.normSq (u p):=by
    rw[posNorm_eq_normSq,mul_sum]
    apply sum_le_sum
    intro p hp
    rw[←sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow p) (Complex.normSq_nonneg _)
  nlinarith [hS',hR,hm]

theorem negative_pair5_lower (x y:Fin n) (hxy:x≠y) (t:ZMod 5)
    (hroot:(root t).re= -b5)
    (hS:∀u:Perm n→ℂ,posNorm u≤posEnergy (doubleCharge x y) u)
    (u:Perm n→ℂ):posNorm u≤posEnergy (oppositeCharge x y t) u:=by
  have hb:0≤b5:=by linarith[b5_eq,a5_bounds.1]
  have hb1:b5≤1:=by linarith[b5_eq,a5_bounds.2]
  have hh:=signed_mix_lower_of_row (oppositeCharge x y t) (doubleCharge x y) b5 1 (1-b5)
    hb (by simpa using hS) (by
      intro p
      let q:=pairProject x y hxy p
      have hw (k:Fin n):weight (doubleCharge x y) p k=if pairCross q k then -1 else 1:=by
        have he:doubleCharge x y=oppositeCharge x y (1:ZMod 2):=by
          unfold doubleCharge oppositeCharge
          rw[show -(1:ZMod 2)=1 by decide]
        rw[he,opposite_weight_general x y hxy 1 p k,root_one_two_re]
        rfl
      have hr (k:Fin n):1-b5-|residualWeight (oppositeCharge x y t) (doubleCharge x y) b5 p k|=
          if pairCross q k then 1-b5 else 0:=by
        unfold residualWeight
        rw[opposite_weight_general x y hxy t p k,hroot,hw]
        unfold pairWeight
        change 1-b5-|((if pairCross q k then -b5 else 1)-b5*(if pairCross q k then -1 else 1))|=
          if pairCross q k then 1-b5 else 0
        split_ifs
        · rw[show -b5-b5*(-1)=0 by ring,abs_zero,sub_zero]
        · rw[mul_one,abs_of_nonneg (sub_nonneg.mpr hb1),sub_self]
      simp_rw[hr]
      have hcross:pairCross q q.a:=⟨le_rfl,pair_lt q⟩
      calc
        1-b5=(if pairCross q q.a then 1-b5 else 0):=(ite_eq_left hcross).symm
        _≤_:=single_le_sum (f:=fun k:Fin n=>if pairCross q k then 1-b5 else 0) (fun k _=>by split_ifs <;> linarith) (mem_univ q.a)) u
  convert hh using 1 <;> ring

end
end Pancake
