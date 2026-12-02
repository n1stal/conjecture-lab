module

public import SignedTables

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
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Complex Matrix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def signedD2Q2 : ℤ := 2
def signedW2Q2Data : Array ℤ := #[1,3]
def signedG2Q2Data : Array (Array ℤ) := #[
  #[2,0],
  #[-1,1]]
def signedW2Q2 (k:Fin 2) : ℤ := signedW2Q2Data.getD k.val 0
def signedG2Q2 (k:Fin 2) (i:Fin 2) : ℤ := (signedG2Q2Data[i.val]!).getD k.val 0

theorem signedD2Q2_pos : 0<signedD2Q2 := by decide +kernel
theorem signedW2Q2_nonneg : ∀k,0≤signedW2Q2 k := by decide +kernel
end Pancake
