module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace F16
noncomputable section
open Set
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Scalar estimates, source draft (not yet kernel-replayed).
The cubic log proof avoids a removable singularity at x=1. -/
def flatten (x : ℝ) : ℝ := if 1/2 ≤ x then 1 else 0
def klTerm (x : ℝ) : ℝ := x * (x - 1 - Real.log x)
def hellTerm (x : ℝ) : ℝ := (Real.sqrt x - x)^2

theorem monotone_positive_of_hasDerivAt {f d : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt f (d x) x)
    (hn : ∀ x, 0 < x → 0 ≤ d x) : MonotoneOn f (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    exact hn x hx

/-- The elementary symmetric rational upper estimate on log for x≥1. -/
theorem log_upper_large {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x^2-1)/(2*x) := by
  let F (y : ℝ) := (y^2-1)/(2*y)-Real.log y
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt F ((y-1)^2/(2*y^2)) y := by
    have hnum : HasDerivAt (fun t : ℝ => t^2-1) (2*y) y := by
      simpa [id] using (((hasDerivAt_id y).pow 2).sub_const (1:ℝ))
    have hden : HasDerivAt (fun t : ℝ => 2*t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2:ℝ)
    have hne : (2:ℝ)*y ≠ 0 := by positivity
    convert (hnum.div hden hne).sub (Real.hasDerivAt_log hy.ne') using 1 <;>
      (try dsimp [F,id]) <;> field_simp [hy.ne'] <;> ring
  have hm := monotone_positive_of_hasDerivAt hd (fun y hy => by positivity)
  have h := hm (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show x ∈ Ioi 0 by exact lt_of_lt_of_le zero_lt_one hx) hx
  have h1 : F 1=0 := by norm_num [F]
  rw [h1] at h
  exact sub_nonneg.mp h

/-- The cubic atanh lower estimate, in its x≤1 sign convention. -/
theorem log_upper_small {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤
      2*((x-1)/(x+1)+((x-1)/(x+1))^3/3) := by
  let u (y : ℝ) := (y-1)/(y+1)
  let F (y : ℝ) := Real.log y-2*(u y+(u y)^3/3)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt F ((y-1)^4/(y*(y+1)^4)) y := by
    have hne : y+1 ≠ 0 := by positivity
    have hu : HasDerivAt u (2/(y+1)^2) y := by
      convert ((hasDerivAt_id y).sub_const (1:ℝ)).div
        ((hasDerivAt_id y).add_const (1:ℝ)) hne using 1
      · funext t; rfl
      · simp only [id]; field_simp [hne] <;> ring
    have hv := (hu.add ((hu.pow 3).div_const (3:ℝ))).const_mul (2:ℝ)
    convert (Real.hasDerivAt_log hy.ne').sub hv using 1 <;>
      (try dsimp [F,u,id]) <;> field_simp [hne,hy.ne'] <;> ring
  have hm := monotone_positive_of_hasDerivAt hd (fun y hy => by positivity)
  have h := hm (show x ∈ Ioi 0 from hx)
    (show (1:ℝ) ∈ Ioi 0 by norm_num) hx1
  have h1 : F 1=0 := by norm_num [F,u]
  rw [h1] at h
  exact sub_nonpos.mp h

theorem kl_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klTerm x := by
  rcases eq_or_lt_of_le hx with rfl|h
  · simp [klTerm]
  · exact mul_nonneg h.le (by linarith [Real.log_le_sub_one_of_pos h])

theorem kl_outside {x : ℝ} (hx : 0 ≤ x) (hh : x < 1/2) :
    x ≤ (16/3:ℝ)*klTerm x := by
  rcases eq_or_lt_of_le hx with rfl|hp
  · simp [klTerm]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne'] at hlog
  have hc : 3/16 ≤ x-1-Real.log x := by
    linarith [Real.log_two_gt_d9]
  have he := mul_le_mul_of_nonneg_left hc hx
  unfold klTerm
  nlinarith

theorem lower_ratio_small {x : ℝ} (hx : 1/2 ≤ x) :
    3/8 ≤ x/(x+1)+2*x*(1-x)/(3*(x+1)^3) := by
  have hp : 0 < x+1 := by linarith
  have hpoly : 0 ≤ 15*x^3+5*x^2+13*x-9 := by
    have h := mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 15*x^2+(25/2:ℝ)*x+77/4 by positivity)
    nlinarith
  rw [← sub_nonneg]
  have he :
      x/(x+1)+2*x*(1-x)/(3*(x+1)^3)-3/8 =
      (15*x^3+5*x^2+13*x-9)/(24*(x+1)^3) := by
    field_simp [hp.ne'] <;> ring
  rw [he]
  exact div_nonneg hpoly (by positivity)

theorem kl_flat {x : ℝ} (hx : 0 ≤ x) :
    (x-flatten x)^2 ≤ (8/3:ℝ)*klTerm x := by
  rcases eq_or_lt_of_le hx with rfl|hp
  · norm_num [flatten,klTerm]
  by_cases hh : x < 1/2
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < 2*x by positivity)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne'] at hlog
    have hc : (3/8:ℝ)*x ≤ x-1-Real.log x := by
      linarith [Real.log_two_gt_d9]
    have he := mul_le_mul_of_nonneg_left hc hp.le
    simp only [flatten,not_le_of_gt hh,ite_false,sub_zero,klTerm]
    nlinarith
  have hh' : 1/2 ≤ x := le_of_not_gt hh
  by_cases hl : 1 ≤ x
  · have hlog := mul_le_mul_of_nonneg_left (log_upper_large hl) hp.le
    have he : x*((x^2-1)/(2*x))=(x^2-1)/2 := by
      field_simp [hp.ne'] <;> ring
    rw [he] at hlog
    simp only [flatten,hh',ite_true,klTerm]
    nlinarith [sq_nonneg (x-1)]
  · have hlog := log_upper_small hp (le_of_not_ge hl)
    have hb : 0 < x+1 := by positivity
    have h := mul_le_mul_of_nonneg_left hlog hp.le
    have hfactor :
        x*(x-1-2*((x-1)/(x+1)+((x-1)/(x+1))^3/3)) =
          (x-1)^2*(x/(x+1)+2*x*(1-x)/(3*(x+1)^3)) := by
      field_simp [hb.ne']; ring
    have hineq : (x-1)^2*(3/8:ℝ) ≤
        (x-1)^2*(x/(x+1)+2*x*(1-x)/(3*(x+1)^3)) :=
      mul_le_mul_of_nonneg_left (lower_ratio_small hh') (sq_nonneg _)
    rw [← hfactor] at hineq
    simp only [flatten,hh',ite_true,klTerm]
    linarith [show x*(x-1-2*((x-1)/(x+1)+((x-1)/(x+1))^3/3)) ≤
        x*(x-1-Real.log x) by nlinarith]

theorem hell_flat {x : ℝ} (hx : 0 ≤ x) :
    (x-flatten x)^2 ≤ 6*hellTerm x := by
  let y := Real.sqrt x
  have hy : 0 ≤ y := Real.sqrt_nonneg x
  have hy2 : y^2=x := Real.sq_sqrt hx
  by_cases hh : 1/2 ≤ x
  · have hy7 : 7/10 ≤ y := by
      by_contra! h
      have hsq := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤7/10+y by positivity)
      nlinarith
    have hpoly : 0 ≤ 5*y^2-2*y-1 := by
      have h := mul_nonneg (sub_nonneg.mpr hy7) (show 0 ≤ 5*y+3/2 by positivity)
      nlinarith
    have hm := mul_nonneg hpoly (sq_nonneg (y-1))
    simp only [flatten,hh,ite_true,hellTerm]
    change (x-1)^2≤6*(y-x)^2
    rw [←hy2]
    nlinarith
  · have hy71 : y ≤ 71/100 := by
      by_contra! h
      have hsq := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤y+71/100 by positivity)
      nlinarith
    have hpoly : 0 ≤ 5*y^2-12*y+6 := by
      have h1 : 0 ≤ 12-5*(y+71/100) := by linarith
      have h := mul_nonneg (sub_nonneg.mpr hy71) h1
      nlinarith
    have hm := mul_nonneg hpoly (sq_nonneg y)
    simp only [flatten,hh,ite_false,sub_zero,hellTerm]
    change x^2≤6*(y-x)^2
    rw [←hy2]
    nlinarith

theorem hell_outside {x : ℝ} (hx : 0 ≤ x) (hh : x < 1/2) :
    x ≤ 12*hellTerm x := by
  let y := Real.sqrt x
  have hy : 0 ≤ y := Real.sqrt_nonneg x
  have hy2 : y^2=x := Real.sq_sqrt hx
  have hy71 : y ≤ 71/100 := by
    by_contra! h
    have hsq:=mul_nonneg (sub_nonneg.mpr h.le) (show 0≤y+71/100 by positivity)
    nlinarith
  have hpoly : 1 ≤ 12*(1-y)^2 := by
    have h:=mul_nonneg (sub_nonneg.mpr hy71) (show 0≤2-y-71/100 by linarith)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hpoly (sq_nonneg y)
  change x≤12*(y-x)^2
  rw [←hy2]
  nlinarith

/-- Exact algebraic identity used in the measure-space rounding. -/
theorem flat_mass_decomposition {x : ℝ} :
    2*x-x^2-flatten x =
      (if 1/2≤x then -(x-1)^2 else x*(2-x)) := by
  by_cases h : (1/2:ℝ)≤x
  · simp only [flatten,h,ite_true]; ring
  · simp only [flatten,h,ite_false]; ring

end
end F16
