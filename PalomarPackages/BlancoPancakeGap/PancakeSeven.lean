module

public import PancakeStrict
public import NegativeEndpoint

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
noncomputable section

theorem seven_gap_strict {m n:ℕ} [NeZero m] (hm:7≤m) (hn:2≤n):
    normalizedFullGap m n<normalizedSchreierGap m n:=by
  have hc:0<maxCos m:=by linarith[maxCos_ge_623 hm]
  apply strict_of_negative_pair (by omega) hn hc
  obtain ⟨v,hv,hN,hE⟩:=pair_strict_negative_maxCos hm hn
  exact ⟨v,hN,hE⟩

#print axioms seven_gap_strict
end
end Pancake
