module

public import SignedOrbitGroupA
public import SignedOrbitGroupB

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

def orbitSign2Data : Array (Array ℤ) := #[
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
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
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
  #[-1,1,1,1,1],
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
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,1,1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[-1,-1,-1,1,1],
  #[-1,-1,-1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,1,1,1],
  #[1,-1,1,1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,-1,-1,1,1],
  #[1,-1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,-1,1,1],
  #[1,1,-1,-1,1],
  #[1,1,1,-1,1],
  #[1,1,1,-1,1]]
def orbitSign2 (i:Fin 120) (k:Fin 5):ℤ := (orbitSign2Data[i.val]!).getD k.val 0
theorem orbitSign2_correct : ∀(i:Fin 120)(k:Fin 5),orbitSign2 i k=if (∑ l:Fin 5,if (signedTable5 i l).val≤k.val then canonCharge 2 l else 0)=0 then 1 else -1 := by decide +kernel
theorem orbitCharge2 : ∀(g:Fin 4)(l:Fin 5),canonCharge 2 (orbitLabelPermA g l)=canonCharge 2 l := by
  have h:∀(g:Fin 4)(l:Fin 5),canonCharge 2 (orbitLabelA g l)=canonCharge 2 l := by decide +kernel
  exact h

end Pancake
