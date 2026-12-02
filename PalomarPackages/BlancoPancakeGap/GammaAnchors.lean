module

public import GammaMonotone
public import GammaData16
public import GammaData19
public import FiveRatioTable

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem b5_pos_lt_one:0< b5∧b5< 1:=by
  constructor <;> linarith [a5_bounds.1,a5_bounds.2,b5_eq]

theorem gammaLowerN_const {n:ℕ}(hn:16≤ n)(hN:n≤ 29):gammaLowerN n=74768000:=by
  interval_cases n <;> rfl

theorem gamma_lower_finite {n:ℕ}(hn:16≤ n)(hN:n≤ 29)(v:PairState n→ℝ):
    (gammaLowerN n:ℝ)/100000000*pairNorm v≤ pairEnergy b5 v:=by
  rw [gammaLowerN_const hn hN]
  exact pair_lower_tail (n0:=16) (by omega) b5 ((74768000:ℝ)/100000000)
    b5_pos_lt_one.1 b5_pos_lt_one.2 gammaLower16 n hn v

theorem gamma_lower_large {n:ℕ}(hn:30≤ n)(v:PairState n→ℝ):
    (161/200:ℝ)*pairNorm v≤ pairEnergy b5 v:=by
  apply pair_lower_tail (n0:=19) (by omega) b5 (161/200) b5_pos_lt_one.1 b5_pos_lt_one.2 _ n (by omega) v
  intro u
  have h:=gammaLower19 u
  have hu:0≤ pairNorm u:=by unfold pairNorm;positivity
  exact (mul_le_mul_of_nonneg_right (by norm_num : (161/200:ℝ)≤ 80557000/100000000) hu).trans h

#print axioms gamma_lower_finite
#print axioms gamma_lower_large
end
end Pancake
