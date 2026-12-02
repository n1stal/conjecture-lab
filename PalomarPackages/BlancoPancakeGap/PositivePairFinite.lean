module

public import PositivePairElim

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
open scoped BigOperators
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def gapTRat (c e:ℚ)(d:ℕ):ℚ:=(1-c)*(d:ℚ)-1+ e
def gapDRat (n:ℕ)(c e b:ℚ)(d:ℕ):ℚ:=
  gapTRat c e d+ b+ c+((n-d-1:ℕ):ℚ)*gapTRat c e d/(1+ gapTRat c e d)
def gapQRat (n:ℕ)(c e b:ℚ)(d:ℕ):ℚ:=c^2/gapDRat n c e b d
def centerRat (n:ℕ)(c e b:ℚ):ℚ:= e-c+ b+
    ∑d∈Ico 2 n,(e-gapQRat n c e b d)/(1+ e-gapQRat n c e b d)

theorem finite_center3 : ∀ n:Fin 128,2≤ n.val→0≤ centerRat n.val (1/2) (1/(4*(n.val:ℚ))) 1:=by
  decide +kernel
theorem finite_center5 : ∀ n:Fin 128,2≤ n.val→0≤ centerRat n.val (31/100) (13/(20*(n.val:ℚ))) 0:=by
  decide +kernel

#print axioms finite_center3
#print axioms finite_center5
end Pancake
