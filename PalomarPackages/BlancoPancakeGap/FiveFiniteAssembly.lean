module

public import FiveExceptionAssembly
public import FiniteDispatch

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

theorem hard_allowed_large (r:Fin n→ZMod 5) (hr:hardCharge r) (hn:9≤n):fiveFiniteAllowed r:=
  hard_allowed_large_local r hr hn

theorem hard_exception_signed (hn:2≤n) (r:Fin n→ZMod 5) (hr:hardCharge r)
    (h:¬fiveFiniteAllowed r) (hS:signedManyBound n) (u:Perm n→ℂ):
    beta5 n*posNorm u≤posEnergy r u:=
  hard_exception_signed_local hn r hr h hS u

theorem absSmall_many_of_cert (G:ℝ)
    (hm:∀n:ℕ,n≤9→∀r:Fin n→ZMod 5,5≤nzCount5 r→∀v:Perm n→ℝ,G*absPosNorm v≤absPosEnergy r v)
    (hG:93/100≤G):
    ∀n:ℕ,2≤n→n≤9→∀r:Fin n→ZMod 5,5≤chargeCount r→∀v:Perm n→ℝ,
      beta5 n*absPosNorm v≤absPosEnergy r v:=by
  intro n hn h9 r hr v
  have hb:=beta5_upper_table n hn (by omega)
  have hU:(betaUpperN n:ℝ)/100000000≤93/100:=by interval_cases n <;> norm_num[betaUpperN]
  exact le_trans (mul_le_mul_of_nonneg_right (hb.le.trans (hU.trans hG)) (sum_nonneg fun _ _=>sq_nonneg _))
    (hm n h9 r (by rwa[←count5_matches]) v)

theorem absSmall_hard9_of_bundle (cert:ReducedCertBundle)
    (hMany:∀n:ℕ,2≤n→n≤9→∀r:Fin n→ZMod 5,5≤chargeCount r→∀v:Perm n→ℝ,
      beta5 n*absPosNorm v≤absPosEnergy r v):
    absHardBound 9:=by
  intro r hr v
  by_cases hq:chargeCount r≤4
  · have hq1:2≤chargeCount r:=by unfold hardCharge at hr;omega
    exact five_small_abs_from_bundle cert r (by decide) (by decide) (by rwa[←count5_matches])
      (by rwa[←count5_matches]) (hard_allowed_large r hr (by decide)) v
  · exact hMany 9 (by decide) (by decide) r (by omega) v

theorem hardSigned_small_of_bundle (cert:ReducedCertBundle)
    (hMany:∀n:ℕ,2≤n→n≤9→∀r:Fin n→ZMod 5,5≤chargeCount r→∀v:Perm n→ℝ,
      beta5 n*absPosNorm v≤absPosEnergy r v)
    (hn:2≤n) (h9:n≤9) (hS:signedManyBound n):
    hardSignedBound n:=by
  intro r hr u
  by_cases hq:chargeCount r≤4
  · by_cases hA:fiveFiniteAllowed r
    · have hq1:2≤chargeCount r:=by unfold hardCharge at hr;omega
      have hh:=five_small_abs_from_bundle cert r hn (by omega) (by rwa[←count5_matches]) (by rwa[←count5_matches]) hA (fun p=>‖u p‖)
      rw[absPosNorm_sector] at hh
      exact le_trans hh (absPos_lower_sector r u)
    · exact hard_exception_signed hn r hr hA hS u
  · have hh:=hMany n hn h9 r (by omega) (fun p=>‖u p‖)
    rw[absPosNorm_sector] at hh
    exact le_trans hh (absPos_lower_sector r u)

end
end Pancake
