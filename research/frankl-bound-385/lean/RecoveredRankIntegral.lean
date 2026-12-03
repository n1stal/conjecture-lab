import RecoveredRankBernstein
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real Set Polynomial MeasureTheory
open scoped Interval Polynomial BigOperators
namespace FranklRecovery.Rank

theorem eval_continuous (P : ℝ[X]) : Continuous (fun t => P.eval t) :=
  continuous_iff_continuousAt.mpr (fun t => (P.hasDerivAt t).continuousAt)

theorem mass_continuous (n k : ℕ) : Continuous (mass n k) :=
  eval_continuous _
theorem dens_continuous (n k : ℕ) : Continuous (dens n k) :=
  continuous_const.mul (mass_continuous n k)
theorem surv_continuous (n k : ℕ) : Continuous (surv n k) :=
  eval_continuous _

/-- A rank has unit mass. This includes the first and last ranks. -/
theorem dens_integral (n k : ℕ) (hk : k≤n) :
    ∫ t in (0:ℝ)..1, dens n k t = 1 := by
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => hasDerivAt_surv n k t) ((dens_continuous n k).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, surv_one n k hk, surv_zero] at J
  linarith

/-- General exact one-cell conversion of the late cumulative-rank probability
against any polynomial density, from its polynomial primitive. Matching primitives on
adjacent cells telescope without introducing endpoint errors. -/
theorem late_cell (n k : ℕ) (P : ℝ[X]) (a b : ℝ) :
    (∫ t in a..b, P.derivative.eval t * surv n k t) =
      P.eval b * surv n k b - P.eval a * surv n k a +
        ∫ t in a..b, P.eval t * dens n k t := by
  have J := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=a) (b:=b)
    (u:=surv n k) (v:=fun t => P.eval t) (u':=fun t => -dens n k t) (v':=fun t => P.derivative.eval t)
    (surv_continuous n k).continuousOn (eval_continuous P).continuousOn
    (fun t _ => hasDerivAt_surv n k t) (fun t _ => P.hasDerivAt t)
    ((dens_continuous n k).neg.intervalIntegrable _ _) ((eval_continuous P.derivative).intervalIntegrable _ _)
  simp_rw [neg_mul, mul_comm (dens n k _) (P.eval _)] at J
  rw [intervalIntegral.integral_neg] at J
  simpa only [mul_comm (surv n k _) _, sub_neg_eq_add] using J
#print axioms dens_integral
#print axioms late_cell
end FranklRecovery.Rank
