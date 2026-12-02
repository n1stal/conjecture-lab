module

public import PancakeSparseCounts
public import PancakeFiveRoots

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m:ℕ} [NeZero m]

theorem chargeSum_neg (r:Fin n→ZMod m) (p:Perm n) (k:Fin n):
    chargeSum (-r) p k= -chargeSum r p k:=by
  unfold chargeSum
  rw[←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp

theorem weight_neg (r:Fin n→ZMod m) (p:Perm n) (k:Fin n):
    weight (-r) p k=weight r p k:=by
  unfold weight
  rw[chargeSum_neg,root_neg]
  simp

theorem posEnergy_charge_neg (r:Fin n→ZMod m) (u:Perm n→ℂ):
    posEnergy (-r) u=posEnergy r u:=by
  rw[posEnergy_expand,posEnergy_expand]
  simp_rw[weight_neg]

end
end Pancake
