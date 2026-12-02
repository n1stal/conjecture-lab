module

public import PairM6Finite

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem finite6_chunk3 : ∀ i:Fin 16,Check6 (48+i.val) := by
  decide +kernel
#print axioms finite6_chunk3
end Pancake
