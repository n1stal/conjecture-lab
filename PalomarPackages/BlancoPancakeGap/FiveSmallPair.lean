module

public import PancakeSignedSupersolution
public import FiveBetaAnalytic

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
variable {n:ℕ}

def smallMixedPhi (n:ℕ) (i j:Fin n):ℝ:=
  if n=2 then if i.val=0 then 2 else 1
  else match i.val,j.val with
  | 0,1 => 5
  | 0,2 => 3
  | 1,0 => 3
  | 1,2 => 4
  | 2,0 => 3
  | 2,1 => 7
  | _,_ => 1

theorem smallMixedPhi_pos (n:ℕ) (i j:Fin n):0<smallMixedPhi n i j:=by
  unfold smallMixedPhi
  split_ifs
  all_goals (try split) <;> norm_num

def smallMixedWeight (i j k:Fin n):ℝ:=
  if j.val≤k.val then if k.val=0 then -(4/5:ℝ) else 81/100
  else if i.val≤k.val then 31/100 else 1

theorem smallMixedWeight_upper (x y:Fin n) (p:Perm n) (k:Fin n):
    signedUpperWeight (singleCharge x (1:ZMod 5)+singleCharge y 2) p k≤smallMixedWeight (p x) (p y) k:=by
  have ha:0<a5:=by linarith[a5_bounds.1]
  have hb:0<b5:=by linarith[b5_bounds.1]
  unfold signedUpperWeight weight smallMixedWeight
  rw[chargeSum_add,chargeSum_single,chargeSum_single]
  split_ifs with h0 hx hy hy' hx'
  all_goals try omega
  all_goals
    norm_num [root5_one_re,root5_two_re,root5_three_re,abs_of_pos ha,abs_of_pos hb] <;>
      linarith[a5_bounds.1,a5_bounds.2,b5_bounds.1,b5_bounds.2]

theorem smallMixedRow (n:ℕ) (hn:2≤n) (hN:n≤3) (i j:Fin n) (hij:i≠j):
    (∑k:Fin n,smallMixedWeight i j k*smallMixedPhi n (reverseAt k i) (reverseAt k j))≤((n:ℝ)-1)*smallMixedPhi n i j:=by
  interval_cases n <;> fin_cases i <;> fin_cases j <;> norm_num [smallMixedWeight,smallMixedPhi,Fin.sum_univ_succ,reverseAt] at *

theorem small_mixed_pair_lower (hn:2≤n) (hN:n≤3) (x y:Fin n) (hxy:x≠y) (u:Perm n→ℂ):
    posNorm u≤posEnergy (singleCharge x (1:ZMod 5)+singleCharge y 2) u:=by
  have h:=signed_ground_state (singleCharge x (1:ZMod 5)+singleCharge y 2)
    (fun p=>smallMixedPhi n (p x) (p y)) (fun p=>smallMixedPhi_pos _ _ _) 1 (by
      intro p
      apply le_trans _ (smallMixedRow n hn hN (p x) (p y) (fun h=>hxy (p.injective h)))
      apply sum_le_sum
      intro k hk
      rw[posFlip_apply,posFlip_apply]
      exact mul_le_mul_of_nonneg_right (smallMixedWeight_upper x y p k) (smallMixedPhi_pos _ _ _).le) u
  simpa using h

end
end Pancake
