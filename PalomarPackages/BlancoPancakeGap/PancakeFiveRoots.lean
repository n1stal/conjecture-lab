module

public import PancakeSix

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

def a5:ℝ:=(Real.sqrt 5-1)/4
def b5:ℝ:=(Real.sqrt 5+1)/4

theorem a5_sq:a5^2+a5/2=1/4:=by
  unfold a5
  nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]

theorem b5_eq:b5=a5+1/2:=by unfold a5 b5;ring

theorem a5_bounds:30901699/100000000<a5∧a5<30901700/100000000:=by
  have h:=Real.sq_sqrt (by norm_num:(0:ℝ)≤5)
  have hp:=Real.sqrt_nonneg (5:ℝ)
  unfold a5
  constructor
  · by_contra hbad
    have hB:Real.sqrt 5≤(4*(30901699/100000000:ℝ)+1):=by linarith
    have he:=mul_le_mul hB hB hp (by norm_num:(0:ℝ)≤4*(30901699/100000000)+1)
    nlinarith
  · by_contra hbad
    have hB:(4*(30901700/100000000:ℝ)+1)≤Real.sqrt 5:=by linarith
    have he:=mul_le_mul hB hB (by norm_num:(0:ℝ)≤4*(30901700/100000000)+1) hp
    nlinarith

theorem root5_one_re:(root (1:ZMod 5)).re=a5:=by
  let z:=root (1:ZMod 5)
  have hsum:=sum_root_mul (m:=5) (1:ZMod 5)
  simp only [one_mul,ite_eq_right (by decide:(1:ZMod 5)≠0)] at hsum
  have hS: (∑i:ZMod 5,root i)=root (0:ZMod 5)+root (1:ZMod 5)+root (2:ZMod 5)+root (3:ZMod 5)+root (4:ZMod 5):=by
    have hu:(univ:Finset (ZMod 5))={0,1,2,3,4}:=by decide
    rw[hu,sum_insert (by decide:(0:ZMod 5)∉({1,2,3,4}:Finset (ZMod 5))),
      sum_insert (by decide:(1:ZMod 5)∉({2,3,4}:Finset (ZMod 5))),
      sum_insert (by decide:(2:ZMod 5)∉({3,4}:Finset (ZMod 5))),
      sum_insert (by decide:(3:ZMod 5)∉({4}:Finset (ZMod 5))),sum_singleton]
    ring
  rw[hS,root_zero,show (4:ZMod 5)= -1 by decide,root_neg,show (3:ZMod 5)= -2 by decide,root_neg] at hsum
  have h2:root (2:ZMod 5)=z*z:=by rw[show (2:ZMod 5)=1+1 by decide,root_add]
  rw[h2] at hsum
  have hr:=congrArg Complex.re hsum
  change (1+z+z*z+conj (z*z)+conj z).re=0 at hr
  simp[Complex.mul_re] at hr
  have hn:Complex.normSq z=1:=by
    rw[Complex.normSq_eq_norm_sq]
    change ‖root (1:ZMod 5)‖^2=1
    rw[root_norm]
    norm_num
  rw[Complex.normSq_apply] at hn
  have hpol:4*z.re^2+2*z.re-1=0:=by nlinarith
  have hzpos:0<z.re:=by
    unfold z
    rw[root_re]
    rw[show (1:ZMod 5).val=1 by decide]
    norm_num
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hapos:0<a5:=by linarith[a5_bounds.1]
  have hm:(z.re-a5)*(4*(z.re+a5)+2)=0:=by nlinarith[a5_sq]
  have he:(4*(z.re+a5)+2)≠0:=by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right he)

theorem root5_two_re:(root (2:ZMod 5)).re= -b5:=by
  rw[show (2:ZMod 5)=1+1 by decide,root_add,Complex.mul_re,root5_one_re,b5_eq]
  have hn:Complex.normSq (root (1:ZMod 5))=1:=by rw[Complex.normSq_eq_norm_sq,root_norm];norm_num
  rw[Complex.normSq_apply,root5_one_re] at hn
  nlinarith[a5_sq]

theorem root5_four_re:(root (4:ZMod 5)).re=a5:=by
  rw[show (4:ZMod 5)= -1 by decide,root_neg]
  simpa using root5_one_re

theorem root5_three_re:(root (3:ZMod 5)).re= -b5:=by
  rw[show (3:ZMod 5)= -2 by decide,root_neg]
  simpa using root5_two_re

theorem root5_nonzero_choices (r:ZMod 5) (hr:r≠0):
    (root r).re=a5∨(root r).re= -b5:=by
  have h:∀r:ZMod 5,r=0∨r=1∨r=2∨r=3∨r=4:=by decide
  rcases h r with he|he|he|he|he
  · exact False.elim (hr he)
  · left;rw[he,root5_one_re]
  · right;rw[he,root5_two_re]
  · right;rw[he,root5_three_re]
  · left;rw[he,root5_four_re]

theorem abs_root5_le_b (r:ZMod 5) (hr:r≠0):|(root r).re|≤b5:=by
  have ha:0<a5:=by linarith[a5_bounds.1]
  have hb:0<b5:=by linarith[b5_eq]
  rcases root5_nonzero_choices r hr with he|he
  · rw[he,abs_of_pos ha]
    linarith[b5_eq]
  · rw[he,abs_neg,abs_of_pos hb]

#print axioms root5_nonzero_choices
end
end Pancake
