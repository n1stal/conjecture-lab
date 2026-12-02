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

def signedD3Q2 : ℤ := 24
def signedW3Q2Data : Array ℤ := #[8,8,1,1,6]
def signedG3Q2Data : Array (Array ℤ) := #[
  #[3,0,0,0,0],
  #[0,3,0,0,0],
  #[-1,0,8,0,0],
  #[0,-1,0,8,0],
  #[0,1,-3,1,1],
  #[-1,0,-1,3,-1]]
def signedW3Q2 (k:Fin 5) : ℤ := signedW3Q2Data.getD k.val 0
def signedG3Q2 (k:Fin 5) (i:Fin 6) : ℤ := (signedG3Q2Data[i.val]!).getD k.val 0

theorem signedD3Q2_pos : 0<signedD3Q2 := by decide +kernel
theorem signedW3Q2_nonneg : ∀k,0≤signedW3Q2 k := by decide +kernel
end Pancake
