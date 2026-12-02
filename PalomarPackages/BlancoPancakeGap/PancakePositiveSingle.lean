module

public import PancakeSingleScalar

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
variable {n m:ℕ} [NeZero m]

theorem singleEnergy_one (x:Fin n) (u:Perm n→ℂ): singleEnergy 1 x u=unsignedEnergy u:=by
  rw[unsignedEnergy_eq (m:=2),posEnergy_expand]
  unfold singleEnergy singleWeight weight
  simp only [ite_self,chargeSum,Pi.zero_apply,ite_self,sum_const_zero,root_zero,one_re]

theorem single_positive_lower (x:Fin (n+1)) (r:ZMod m) (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (hroot:(root r).re=c) (hbeta:naturalBeta (n+1) c≤1):
    ∀u:Perm (n+1)→ℂ,naturalBeta (n+1) c*posNorm u≤posEnergy (singleCharge x r) u :=by
  apply sector_bound_of_eigen
  intro lam u hu he
  by_contra hbad
  have hL:lam<naturalBeta (n+1) c:=lt_of_not_ge hbad
  have ho:=single_general_low_orth x r u lam (by rw[hroot];exact hL) he
  have ht:tailPermMean x u=0:=by rw[tailPermMean_inner];exact ho atZero
  have hm:∑p:Perm (n+1),u p=0:=by
    have hh:=ho (fun _=>1)
    simpa [posInner,naturalPull] using hh
  have hZ:=singleEnergy_zero_lower x u ht
  have hU:=unsigned_gap_all (n+1) u hm
  rw[←singleEnergy_one x] at hU
  have hE:=posEnergy_eigen _ _ lam he
  rw[singleEnergy_sector,hroot] at hE
  have hmix:singleEnergy c x u=c*singleEnergy 1 x u+(1-c)*singleEnergy 0 x u:=by
    convert singleEnergy_affine c 1 0 x u using 1 <;> ring
  rw[hmix] at hE
  have hN:=posNorm_pos hu
  have h1:=mul_le_mul_of_nonneg_left hU hc
  have h2:=mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hc1)
  nlinarith [mul_le_mul_of_nonneg_right hbeta hN.le,mul_lt_mul_of_pos_right hL hN,
    mul_nonneg (sub_nonneg.mpr hc1) hN.le]

end
end Pancake
