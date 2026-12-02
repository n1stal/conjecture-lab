module

public import PancakeStrict
public import SmallSixTrial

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

theorem six_small_gap_strict (n:ℕ) (hn:2≤n) (hN:n≤6):
    normalizedFullGap 6 n<normalizedSchreierGap 6 n:=by
  have hc:maxCos 6=1/2:=by rw[←root_one_maxCos (m:=6) (by decide),root6_one_re]
  apply strict_of_negative_pair (m:=6) (by decide) hn (by rw[hc];norm_num)
  rw[hc]
  exact pair6_small_negative hn hN

#print axioms six_small_gap_strict
end
end Pancake
