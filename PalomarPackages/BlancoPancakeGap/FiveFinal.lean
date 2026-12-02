module

public import FiveFinalBundles
public import FiniteBundles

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

/-- Entire pentary equality, in the actual full-deck and Schreier forms,
with both independent exact finite word-certificate bundles supplied. -/
theorem five_gap_equality (n:ℕ) (hn:2≤n):
    normalizedFullGap 5 n=beta5 n∧normalizedSchreierGap 5 n=beta5 n :=
  five_gap_equality_from_bundles reducedBundle fiveBundle n hn

#print axioms five_gap_equality
end
end Pancake
