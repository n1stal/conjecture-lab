module

public import SignedData2Q2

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
open scoped BigOperators Matrix ComplexOrder
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def signedCheck2Q2 (i:Fin 2) : Prop :=
  ∀ j:Fin 2, signedD2Q2 * signedIntMatrix signedTable2 2 i j =
    intGram signedW2Q2 signedG2Q2 i j
instance signedCheck2Q2Dec (i:Fin 2) : Decidable (signedCheck2Q2 i) := inferInstanceAs (Decidable (∀ j:Fin 2, signedD2Q2 * signedIntMatrix signedTable2 2 i j = intGram signedW2Q2 signedG2Q2 i j))
theorem signedChk2Q2_0 : ∀i:Fin 2, 0 ≤ i.val → i.val < 2 → signedCheck2Q2 i := by decide +kernel
theorem signedPSD2Q2 : (sectorMatrix (canonCharge (n:=2) 2)-1).PosSemidef := by
  apply signedInt_certificate signedTable2 signedTable2_bijective signedTable2_injective (by decide) 2 signedD2Q2 signedD2Q2_pos signedW2Q2 signedG2Q2 signedW2Q2_nonneg
  intro i j
  exact signedChk2Q2_0 i (by omega) (by omega) j
#print axioms signedPSD2Q2
end Pancake
