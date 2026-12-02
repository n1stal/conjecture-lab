module

public import SignedQBlock2B0
public import SignedQBlock2B1
public import SignedQBlock2B2
public import SignedQBlock2B3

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
open Finset
set_option maxHeartbeats 3000000
theorem signedOrbitPSD5Q2 : (sectorMatrix (canonCharge (n:=5) 2)-1).PosSemidef := by
  apply orbit_psd signedTable5 signedTable5_bijective signedTable5_injective (by decide) 2
    signFlip5 orbitSign2 signFlip5_correct orbitSign2_correct
    orbitIdxA orbitIdxA_bijective orbitLabelPermA orbitCharge2 orbitRelA
  intro b
  have h : b=0∨b=1∨b=2∨b=3 := by
    have hh: ∀b:Fin 4,b=0∨b=1∨b=2∨b=3 := by decide +kernel
    exact hh b
  rcases h with rfl|rfl|rfl|rfl
  · exact blockPSD2B0
  · exact blockPSD2B1
  · exact blockPSD2B2
  · exact blockPSD2B3
#print axioms signedOrbitPSD5Q2
end Pancake
