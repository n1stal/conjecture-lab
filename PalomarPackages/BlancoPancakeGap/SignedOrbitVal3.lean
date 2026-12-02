module

public import SignedOrbitQuotB
public import SignedOrbitSign3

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
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def quotVal3Data:Array (Array ℤ) := #[
  #[-1,1,-1,-1,-1],
  #[-1,1,1,-1,-1],
  #[-1,1,1,1,-1],
  #[-1,1,-1,-1,-1],
  #[-1,1,1,-1,-1],
  #[-1,1,1,1,-1],
  #[-1,-1,1,-1,-1],
  #[-1,-1,1,1,-1],
  #[-1,-1,1,-1,-1],
  #[-1,-1,1,1,-1],
  #[-1,-1,-1,1,-1],
  #[-1,-1,-1,1,-1],
  #[-1,1,-1,-1,-1],
  #[-1,1,1,-1,-1],
  #[-1,1,1,1,-1],
  #[-1,-1,1,-1,-1],
  #[-1,-1,1,1,-1],
  #[-1,-1,-1,1,-1],
  #[1,-1,1,-1,-1],
  #[1,-1,1,1,-1],
  #[1,-1,1,-1,-1],
  #[1,-1,1,1,-1],
  #[1,-1,-1,1,-1],
  #[1,-1,-1,1,-1],
  #[1,-1,1,-1,-1],
  #[1,-1,1,1,-1],
  #[1,-1,-1,1,-1],
  #[1,1,-1,1,-1],
  #[1,1,-1,1,-1],
  #[1,1,-1,1,-1]]
def quotVal3(i:Fin 30)(k:Fin 5):ℤ := (quotVal3Data[i.val]!).getD k.val 0
theorem quotVal3_correct : ∀i k,quotVal3 i k=orbitSign3 (orbitIdxB (i,0)) k := by decide +kernel
theorem blockQuot3_actual (b:Fin 4)(i j:Fin 30):
    orbitIntBlock orbitIdxB signFlip5 orbitSign3 b i j=quotientBlock quotNextB quotVal3 b i j :=
  orbitBlock_eq_quotient orbitIdxB orbitBackB signFlip5 orbitSign3
    orbitIdxB_bijective.injective orbitBackB_right quotNextB quotVal3 quotNextB_correct quotVal3_correct b i j
end Pancake
