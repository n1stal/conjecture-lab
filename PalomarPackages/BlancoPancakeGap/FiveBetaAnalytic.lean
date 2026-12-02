module

public import FiveBetaUpper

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

theorem b5_bounds:80901699/100000000<b5∧b5<80901700/100000000:=by
  constructor <;> linarith[b5_eq,a5_bounds.1,a5_bounds.2]

theorem beta5_upper_tail (n:ℕ) (hn:4≤n):
    beta5 n<1-(13/20:ℝ)/(n:ℝ):=by
  let t:ℝ:= -b5/(n:ℝ)
  let v:Fin n→ℂ:=twoTrial t
  have hv:v≠0:=by
    intro h
    have hh:=congrFun h (⟨0,by omega⟩:Fin n)
    simp[v,twoTrial] at hh
  have hN:=twoTrial_norm (by omega:2≤n) t
  have hE:=twoTrial_energy (by omega:2≤n) (-b5) t
  have hB:=naturalBeta_le_trial (-b5) v hv
  apply lt_of_le_of_lt (min_le_right _ _)
  apply lt_of_le_of_lt hB
  apply (div_lt_iff₀ (naturalNorm_pos hv)).2
  change naturalEnergy (-b5) (twoTrial t)<(1-13/20/(n:ℝ))*naturalNorm (twoTrial t)
  rw[hE,hN]
  have hnR:(4:ℝ)≤n:=by exact_mod_cast hn
  have hp:0<(n:ℝ):=by linarith
  have hb:0<b5:=by linarith[b5_bounds.1]
  have hb1:b5<81/100:=by linarith[b5_bounds.2]
  have hb2:b5^2>13/20:=by nlinarith[b5_bounds.1,b5_eq,a5_sq]
  have hneg:b5-1+b5^2/(n:ℝ)<0:=by
    have hsq:b5^2<(81/100:ℝ)^2:=by nlinarith
    have he:b5^2/(n:ℝ)≤(81/100:ℝ)^2/4:=by
      apply (div_le_iff₀ hp).2
      nlinarith
    linarith
  have he:1+((n:ℝ)+b5)*t^2-2*(-b5)*t-
      (1-b5^2/(n:ℝ))*(1+t^2)=b5^2/(n:ℝ)^2*(b5-1+b5^2/(n:ℝ)):=by
    dsimp[t]
    field_simp [hp.ne']
    ring
  have hlt:1+((n:ℝ)+b5)*t^2-2*(-b5)*t<(1-b5^2/(n:ℝ))*(1+t^2):=by
    have hm:=mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos hb) (sq_pos_of_pos hp)) hneg
    linarith
  simp only [sub_neg_eq_add]
  apply hlt.trans_le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h:=div_le_div_of_nonneg_right hb2.le hp.le
  linarith

theorem beta5_lt_one (n:ℕ) (hn:2≤n):beta5 n<1:=by
  by_cases h:4≤n
  · have hh:=beta5_upper_tail n h
    have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have he:0<(13/20:ℝ)/(n:ℝ):=by positivity
    linarith
  · have hh:=beta5_upper_table n hn (by omega)
    interval_cases n <;> norm_num [betaUpperN] at hh <;> linarith

end
end Pancake
