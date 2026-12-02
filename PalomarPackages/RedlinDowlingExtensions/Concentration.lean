module
public import Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace DowlingExtensions
open Finset
theorem centered_square_sum {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ S ∈ T.powerset,(2*(S.card:ℝ)-T.card)^2) = (T.card:ℝ)*2^T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_powerset_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,pow_succ,←sum_add_distrib]
    have hh : ∀S∈T.powerset,
        (2*(S.card:ℝ)-(T.card+1))^2+(2*((insert a S).card:ℝ)-(T.card+1))^2 =
        2*(2*(S.card:ℝ)-T.card)^2+2 := by
      intro S hS
      rw [card_insert_of_notMem (fun h=>ha ((mem_powerset.mp hS) h)),Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_congr rfl hh,sum_add_distrib,← mul_sum,ih,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow]
    norm_num
    ring
theorem centered_abs_sum {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ S ∈ T.powerset,|2*(S.card:ℝ)-T.card|) ≤ Real.sqrt T.card*2^T.card := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq T.powerset (fun S=>|2*(S.card:ℝ)-T.card|) (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  simp_rw [sq_abs] at h
  rw [centered_square_sum,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at h
  have hpos : (0:ℝ)≤Real.sqrt T.card*2^T.card := by positivity
  have he : (Real.sqrt (T.card:ℝ)*2^T.card)^2 = 2^T.card*((T.card:ℝ)*2^T.card) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [←he] at h
  nlinarith
end DowlingExtensions
