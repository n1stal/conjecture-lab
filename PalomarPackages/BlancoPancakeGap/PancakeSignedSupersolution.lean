module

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

def signedUpperWeight (r:Fin n→ZMod m) (p:Perm n) (k:Fin n):ℝ:=
  if k.val=0 then weight r p k else |weight r p k|

theorem signedUpper_flip (r:Fin n→ZMod m) (p:Perm n) (k:Fin n):
    signedUpperWeight r (posFlip k p) k=signedUpperWeight r p k:=by
  unfold signedUpperWeight
  rw[weight_flip]

theorem signed_ground_state (r:Fin n→ZMod m) (phi:Perm n→ℝ) (hphi:∀p,0<phi p)
    (T:ℝ) (hrow:∀p:Perm n, ∑k:Fin n,(signedUpperWeight r p k*phi (posFlip k p))≤((n:ℝ)-T)*phi p)
    (u:Perm n→ℂ):T*posNorm u≤posEnergy r u:=by
  have hpt (p:Perm n) (k:Fin n):
      weight r p k*(conj (u p)*u (posFlip k p)).re≤
      (signedUpperWeight r p k/2)*
      (phi (posFlip k p)/phi p*Complex.normSq (u p)+
        phi p/phi (posFlip k p)*Complex.normSq (u (posFlip k p))) :=by
    by_cases hk:k.val=0
    · rw[posFlip_zero p k hk]
      unfold signedUpperWeight
      rw[ite_eq_left hk,div_self (hphi p).ne']
      simp [Complex.conj_mul']
      rw[Complex.normSq_eq_norm_sq]
      ring_nf
      norm_cast
    · rw[signedUpperWeight,ite_eq_right hk]
      have hW:=transfer_abs_norm (weight r p k) |weight r p k| (u p) (u (posFlip k p)) le_rfl
      apply le_trans hW
      have h0:‖u p‖*‖u (posFlip k p)‖≤
          (phi (posFlip k p)/phi p*Complex.normSq (u p)+
            phi p/phi (posFlip k p)*Complex.normSq (u (posFlip k p)))/2:=by
        rw[Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
        have hp:=hphi p
        have hq:=hphi (posFlip k p)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
        have hh:0≤(phi (posFlip k p)*‖u p‖-phi p*‖u (posFlip k p)‖)^2:=sq_nonneg _
        have hM:0<phi p*phi (posFlip k p):=mul_pos hp hq
        apply (le_of_mul_le_mul_right _ hM)
        field_simp [hp.ne',hq.ne']
        nlinarith
      have hh:=mul_le_mul_of_nonneg_left h0 (abs_nonneg (weight r p k))
      linarith
  have hS:(∑p:Perm n,∑k:Fin n,weight r p k*(conj (u p)*u (posFlip k p)).re)≤
      ∑p:Perm n,∑k:Fin n,signedUpperWeight r p k*phi (posFlip k p)/phi p*Complex.normSq (u p):=by
    rw[sum_comm]
    conv_rhs=>rw[sum_comm]
    apply sum_le_sum
    intro k hk
    have h1:=sum_le_sum (fun p:Perm n=>fun (_:p∈univ)=>hpt p k)
    have he:(∑p:Perm n,signedUpperWeight r p k*phi p/phi (posFlip k p)*Complex.normSq (u (posFlip k p)))=
        ∑p:Perm n,signedUpperWeight r p k*phi (posFlip k p)/phi p*Complex.normSq (u p):=by
      calc
        _=∑p:Perm n,signedUpperWeight r (posFlip k p) k*phi (posFlip k (posFlip k p))/phi (posFlip k p)*Complex.normSq (u (posFlip k p)):=by
          apply sum_congr rfl
          intro p hp
          rw[signedUpper_flip,posFlip_involutive]
        _=_:=(posFlipEquiv k).sum_comp (fun p=>signedUpperWeight r p k*phi (posFlip k p)/phi p*Complex.normSq (u p))
    have h2 (p:Perm n):signedUpperWeight r p k/2*
        (phi (posFlip k p)/phi p*Complex.normSq (u p)+phi p/phi (posFlip k p)*Complex.normSq (u (posFlip k p)))=
      (1/2:ℝ)*(signedUpperWeight r p k*phi (posFlip k p)/phi p*Complex.normSq (u p)+
        signedUpperWeight r p k*phi p/phi (posFlip k p)*Complex.normSq (u (posFlip k p))):=by ring
    simp_rw[h2,←mul_sum,sum_add_distrib,he] at h1
    linarith
  have hR:(∑p:Perm n,∑k:Fin n,signedUpperWeight r p k*phi (posFlip k p)/phi p*Complex.normSq (u p))≤
      ((n:ℝ)-T)*posNorm u:=by
    rw[posNorm_eq_normSq,mul_sum]
    apply sum_le_sum
    intro p hp
    rw[←sum_mul,←sum_div]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    exact (div_le_iff₀ (hphi p)).2 (hrow p)
  rw[posEnergy_expand]
  simp_rw[sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw[←mul_sum,←posNorm_eq_normSq]
  linarith

end
end Pancake
