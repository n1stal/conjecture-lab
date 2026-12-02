module

public import SignedOrbitQuotA
public import SignedOrbitSign2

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

def quotVal2Data:Array (Array ℤ) := #[
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1]]
def quotVal2(i:Fin 30)(k:Fin 5):ℤ := (quotVal2Data[i.val]!).getD k.val 0
theorem quotVal2_correct : ∀i k,quotVal2 i k=orbitSign2 (orbitIdxA (i,0)) k := by decide +kernel
theorem blockQuot2_actual (b:Fin 4)(i j:Fin 30):
    orbitIntBlock orbitIdxA signFlip5 orbitSign2 b i j=quotientBlock quotNextA quotVal2 b i j :=
  orbitBlock_eq_quotient orbitIdxA orbitBackA signFlip5 orbitSign2
    orbitIdxA_bijective.injective orbitBackA_right quotNextA quotVal2 quotNextA_correct quotVal2_correct b i j
end Pancake
