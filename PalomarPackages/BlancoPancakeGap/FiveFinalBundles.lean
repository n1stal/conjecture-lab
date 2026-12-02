module

public import FiveFiniteAssembly
public import FiveRows
public import PancakeManyAll
public import GammaAnchors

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
open scoped BigOperators
open Finset
noncomputable section

theorem five_gap_equality_from_bundles (cert:ReducedCertBundle) (many:FiveCertBundle)
    (n:ℕ) (hn:2≤n):
    normalizedFullGap 5 n=beta5 n∧normalizedSchreierGap 5 n=beta5 n:=by
  have hMany:∀k:ℕ,2≤k→k≤9→∀r:Fin k→ZMod 5,5≤chargeCount r→∀v:Perm k→ℝ,
      beta5 k*absPosNorm v≤absPosEnergy r v:=by
    intro k hk hK r hr v
    exact five_many_small_abs_from_bundle many r hk hK (by rwa[←count5_matches]) v
  have hS:signedManyBound n:=signed_many_gap_all n
  have hHardAbs:∀k:ℕ,9≤k→absHardBound k:=by
    apply absHard_global (absSmall_hard9_of_bundle cert hMany)
    · intro k hk hK r hr hq v
      have hq1:2≤chargeCount r:=by unfold hardCharge at hr;omega
      exact five_small_abs_from_bundle cert r (by omega) hK (by rwa[←count5_matches])
        (by rwa[←count5_matches]) (hard_allowed_large r hr (by omega)) v
    · intro k hk hK
      exact beta_safe_lower hk hK
    · intro k hk hK v
      exact gamma_lower_finite hk hK v
    · intro k hk v
      exact gamma_lower_large hk v
  have hHard:hardSignedBound n:=by
    by_cases h:n≤9
    · exact hardSigned_small_of_bundle cert hMany hn h hS
    · exact hardSigned_of_abs n (hHardAbs n (by omega))
  exact five_gap_equality_of_cases n hn hS hHard

end
end Pancake
