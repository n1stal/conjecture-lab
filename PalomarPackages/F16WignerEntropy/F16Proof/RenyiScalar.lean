module
public import F16Proof.ShannonStrong
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section
/-! A pointwise exponential-convexity deficit gives the Hellinger budget
at every exponent strictly between one and two. No log-moment regularity
or unproved interpolation lemma. -/
namespace F16
noncomputable section
open Set
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

theorem exponent_interp {x r s a b:ℝ}(hx:0≤x)(hr:0<r)(hs:0<s)
    (ha:0≤a)(hb:0≤b)(hab:a+b=1):
    x^(a*r+b*s)≤a*x^r+b*x^s:=by
  rcases eq_or_lt_of_le hx with h0|hp
  · have he:0<a*r+b*s:=by
      by_cases hh:a=0
      · have hh':b=1:=by linarith
        simp [hh,hh',hs]
      · have ha':0<a:=lt_of_le_of_ne ha (Ne.symm hh)
        exact add_pos_of_pos_of_nonneg (mul_pos ha' hr) (mul_nonneg hb hs.le)
    rw [←h0,Real.zero_rpow he.ne',Real.zero_rpow hr.ne',Real.zero_rpow hs.ne']
    simp
  have h:=convexOn_exp.2 (Set.mem_univ (Real.log x*r)) (Set.mem_univ (Real.log x*s)) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [Real.rpow_def_of_pos hp]
  convert h using 2 <;> ring

theorem rpow_three_half {x:ℝ}(hx:0≤x):x^(3/2:ℝ)=x*Real.sqrt x:=by
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),Real.sqrt_zero,mul_zero]
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add h,Real.rpow_one]

theorem hellTerm_rpow {x:ℝ}(hx:0≤x):hellTerm x=x+x^2-2*x^(3/2:ℝ):=by
  rw [rpow_three_half hx]
  unfold hellTerm
  nlinarith [Real.sq_sqrt hx]

theorem renyi_point_deficit {x α:ℝ}(hx:0≤x)(hα:1<α)(hα':α<2):
    min (α-1) (2-α)*hellTerm x≤(2-α)*x+(α-1)*x^2-x^α:=by
  rw [hellTerm_rpow hx]
  by_cases hh:α≤3/2
  · have hi:=exponent_interp (x:=x) (r:=1) (s:=3/2)
      (a:=3-2*α) (b:=2*(α-1)) hx (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by ring)
    rw [show (3-2*α)*1+2*(α-1)*(3/2)=α by ring,Real.rpow_one] at hi
    rw [min_eq_left (by linarith : α-1≤2-α)]
    linarith only [hi]
  · have hi:=exponent_interp (x:=x) (r:=3/2) (s:=2)
      (a:=2*(2-α)) (b:=2*α-3) hx (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by ring)
    rw [show 2*(2-α)*(3/2)+(2*α-3)*2=α by ring,Real.rpow_two] at hi
    rw [min_eq_right (by linarith : 2-α≤α-1)]
    linarith only [hi]

theorem renyi_deficit_nonneg {x α:ℝ}(hx:0≤x)(hα:1<α)(hα':α<2):
    0≤(2-α)*x+(α-1)*x^2-x^α:=
  (mul_nonneg (le_min (by linarith) (by linarith)) (sq_nonneg _)).trans
    (renyi_point_deficit hx hα hα')

theorem rpow_le_linear_sq {x α:ℝ}(hx:0≤x)(hα:1≤α)(hα':α≤2):
    x^α≤x+x^2:=by
  by_cases hh:x≤1
  · have h:=Real.rpow_le_rpow_of_exponent_ge' hx hh (by norm_num : (0:ℝ)≤1) hα
    rw [Real.rpow_one] at h
    linarith [sq_nonneg x]
  · have h:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hh) hα'
    rw [Real.rpow_two] at h
    linarith

end
end F16
