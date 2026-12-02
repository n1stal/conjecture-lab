module

public import PancakeManyBase
public import PancakeManyGap
public import NaturalThreeQuarter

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
noncomputable section

theorem signed_many_gap_all (n:ℕ):
    ∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u:=by
  induction n with
  | zero => intro r hr u;exact many_gap_base 0 (by decide) r hr u
  | succ n ih =>
    by_cases h:n+1≤5
    · intro r hr u
      exact many_gap_base (n+1) h r hr u
    · exact many_gap_step (by omega) (beta2_ge_three_quarters (by omega:5≤n)) ih

#print axioms signed_many_gap_all
end
end Pancake
