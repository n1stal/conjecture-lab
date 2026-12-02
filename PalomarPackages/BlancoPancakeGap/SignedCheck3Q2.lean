module

public import SignedData3Q2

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
def signedCheck3Q2 (i:Fin 6) : Prop :=
  ∀ j:Fin 6, signedD3Q2 * signedIntMatrix signedTable3 2 i j =
    intGram signedW3Q2 signedG3Q2 i j
instance signedCheck3Q2Dec (i:Fin 6) : Decidable (signedCheck3Q2 i) := inferInstanceAs (Decidable (∀ j:Fin 6, signedD3Q2 * signedIntMatrix signedTable3 2 i j = intGram signedW3Q2 signedG3Q2 i j))
theorem signedChk3Q2_0 : ∀i:Fin 6, 0 ≤ i.val → i.val < 6 → signedCheck3Q2 i := by decide +kernel
theorem signedPSD3Q2 : (sectorMatrix (canonCharge (n:=3) 2)-1).PosSemidef := by
  apply signedInt_certificate signedTable3 signedTable3_bijective signedTable3_injective (by decide) 2 signedD3Q2 signedD3Q2_pos signedW3Q2 signedG3Q2 signedW3Q2_nonneg
  intro i j
  exact signedChk3Q2_0 i (by omega) (by omega) j
#print axioms signedPSD3Q2
end Pancake
