module
public import WangFourierDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
@[expose] public section
open Set Finset MeasureTheory
open scoped BigOperators
namespace WangRegular
theorem abs_cos_periodic : Function.Periodic (fun x:ℝ=>|Real.cos x|) Real.pi := by
  intro x
  change |Real.cos (x+Real.pi)| = |Real.cos x|
  rw [Real.cos_add_pi,abs_neg]
theorem abs_cos_half_integral : ∫ x in -(Real.pi/2)..(Real.pi/2), |Real.cos x| = 2 := by
  have H:(∫ x in -(Real.pi/2)..(Real.pi/2), |Real.cos x|)=
      ∫ x in -(Real.pi/2)..(Real.pi/2),Real.cos x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi/2)≤Real.pi/2)]
    intro x hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
  rw [H,integral_cos,Real.sin_neg,Real.sin_pi_div_two]
  norm_num
theorem abs_cos_pi_integral (t:ℝ) : (∫ x in t..t+Real.pi, |Real.cos x|)=2:=by
  rw [abs_cos_periodic.intervalIntegral_add_eq t (-(Real.pi/2))]
  rw [show -(Real.pi/2)+Real.pi=Real.pi/2 by ring]
  exact abs_cos_half_integral
theorem abs_cos_full_integral (t:ℝ) : (∫ x in t..t+2*Real.pi, |Real.cos x|)=4:=by
  let f:ℝ→ℝ:=fun x=>|Real.cos x|
  have cf:Continuous f:=Real.continuous_cos.abs
  rw [show t+2*Real.pi=t+Real.pi+Real.pi by ring,
    ←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable t (t+Real.pi))
      (cf.intervalIntegrable (t+Real.pi) (t+Real.pi+Real.pi)),
      abs_cos_pi_integral,abs_cos_pi_integral]
  norm_num
theorem grid_piece (t h:ℝ)(hh:0≤h):
    h*(|Real.cos t|-h)≤∫ x in t..t+h,|Real.cos x| :=by
  have ht:t≤t+h:=by linarith
  have H:=intervalIntegral.integral_mono_on ht
    (continuous_const.intervalIntegrable t (t+h) :
      IntervalIntegrable (fun _:ℝ=>|Real.cos t|-h) volume t (t+h))
    (Real.continuous_cos.abs.intervalIntegrable t (t+h))
    (fun x hx=>by
      have ha:|x-t|≤h:=by rw [abs_of_nonneg (by linarith [hx.1])];linarith [hx.2]
      have hb: |Real.cos t|-|Real.cos x|≤h:=by
        have e:=abs_sub_abs_le_abs_sub (Real.cos t) (Real.cos x)
        have ec:=Real.abs_cos_sub_cos_le t x
        rw [abs_sub_comm t x] at ec
        linarith
      linarith)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at H
  exact H
theorem regular_grid_bound (g:ℕ)(hg:0<g)(t:ℝ):
    ∑i:Fin g,|Real.cos (t+2*Real.pi*(i.val:ℝ)/(g:ℝ))|≤2*(g:ℝ)/Real.pi+2*Real.pi :=by
  let h:ℝ:=2*Real.pi/g
  have hh:0<h:=div_pos (by positivity) (by positivity)
  let a:ℕ→ℝ:=fun i=>t+h*i
  have step(k:ℕ):a (k+1)=a k+h:=by simp only [a,Nat.cast_add,Nat.cast_one];ring
  have piece(k:ℕ):h*(|Real.cos (a k)|-h)≤∫ x in a k..a (k+1),|Real.cos x| :=by
    rw [step]
    exact grid_piece _ _ hh.le
  have sum:=Finset.sum_le_sum (s:=Finset.range g) (fun k _=>piece k)
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun i _=>Real.continuous_cos.abs.intervalIntegrable (a i) (a (i+1)))] at sum
  have a0:a 0=t:=by simp [a]
  have ag:a g=t+2*Real.pi:=by dsimp [a,h];field_simp
  rw [a0,ag,abs_cos_full_integral] at sum
  have E: (∑k∈Finset.range g,h*(|Real.cos (a k)|-h))=
      h*((∑k∈Finset.range g,|Real.cos (a k)|)-(g:ℝ)*h):=by
    simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [E] at sum
  have he:(g:ℝ)*h=2*Real.pi:=by dsimp [h];field_simp
  rw [he] at sum
  have H:(∑k∈Finset.range g,|Real.cos (a k)|)≤4/h+2*Real.pi:=by
    have e: (∑k∈Finset.range g,|Real.cos (a k)|)-2*Real.pi≤4/h:=(le_div_iff₀ hh).mpr (by simpa only [mul_comm] using sum)
    linarith
  rw [←Fin.sum_univ_eq_sum_range] at H
  have Eq:4/h=2*(g:ℝ)/Real.pi:=by dsimp [h];field_simp; ring
  rw [Eq] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  dsimp [a,h]
  ring
#print axioms regular_grid_bound
end WangRegular
