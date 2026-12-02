module
public import ClarkeActual
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def bin6 (x:ℚ):ℚ := (x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)/720
def bin3 (x:ℚ):ℚ := (x+1)*(x+2)*(x+3)/6

theorem choose6_poly (k:ℕ) : (((6+k).choose k:ℕ):ℚ)=bin6 (k:ℚ) := by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose k 6
  have hs : (k+6).choose 6=(6+k).choose k := by
    rw [Nat.add_comm k 6]
    exact Nat.choose_symm_add
  rw [hs] at H
  have Hr : (((k+1).ascFactorial 6:ℕ):ℚ)=((6).factorial:ℚ)*((6+k).choose k:ℚ) := by exact_mod_cast H
  simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.factorial_succ,Nat.factorial_zero] at Hr
  push_cast at Hr
  norm_num at Hr
  unfold bin6
  linarith

theorem choose3_poly (k:ℕ) : (((3+k).choose k:ℕ):ℚ)=bin3 (k:ℚ) := by
  have H:=Nat.ascFactorial_eq_factorial_mul_choose k 3
  have hs : (k+3).choose 3=(3+k).choose k := by
    rw [Nat.add_comm k 3]
    exact Nat.choose_symm_add
  rw [hs] at H
  have Hr : (((k+1).ascFactorial 3:ℕ):ℚ)=((3).factorial:ℚ)*((3+k).choose k:ℚ) := by exact_mod_cast H
  simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.factorial_succ,Nat.factorial_zero] at Hr
  push_cast at Hr
  norm_num at Hr
  unfold bin3
  linarith

theorem shiftCount6_poly (k s:ℕ)(h:s≤k) :
    (shiftCount 7 k s:ℚ)=bin6 ((k:ℚ)-s) := by
  unfold shiftCount
  rw [ite_eq_left_iff.mpr (fun hn=>False.elim (hn h))]
  rw [show 7+(k-s)-1=6+(k-s) by omega,choose6_poly,Nat.cast_sub h]

def fullPoly (x:ℚ):ℚ := bin6 x+bin6 (x-1)+bin6 (x-3)+bin6 (x-4)

theorem fullCount_poly (k:ℕ): (fullCount k:ℚ)=fullPoly (k:ℚ) := by
  by_cases hk:4≤k
  · rw [fullCount_formula]
    push_cast
    simp only [shiftCount6_poly k 0 (by omega),shiftCount6_poly k 1 (by omega),
      shiftCount6_poly k 3 (by omega),shiftCount6_poly k 4 hk,fullPoly,Nat.cast_zero,sub_zero,Nat.cast_one]
    norm_num
  · interval_cases k <;> norm_num [fullCount_formula,shiftCount,fullPoly,bin6,Nat.choose]

def evenPoly (x:ℚ):ℚ := bin3 x+bin3 (x-1)
def oddPoly (x:ℚ):ℚ := bin3 (x-1)+bin3 (x-2)

theorem fixed_even_poly (k:ℕ) : (fixedCount (2*k):ℚ)=evenPoly (k:ℚ) := by
  by_cases hk:1≤k
  · rw [fixedCount_formula]
    have h0 : fixedShift (2*k) 0=(3+k).choose k := by simp [fixedShift]
    have h2 : fixedShift (2*k) 2=(3+(k-1)).choose (k-1) := by
      unfold fixedShift
      have H : (2*k-2)/2=k-1 := by omega
      simp only [show 2≤2*k by omega,show (2*k-2)%2=0 by omega,true_and,ite_true,H]
      congr 1
      omega
    have h3 : fixedShift (2*k) 3=0 := by unfold fixedShift; split_ifs with h <;> omega
    have h5 : fixedShift (2*k) 5=0 := by unfold fixedShift; split_ifs with h <;> omega
    rw [h0,h2,h3,h5]
    push_cast
    rw [choose3_poly,choose3_poly,Nat.cast_sub hk]
    norm_num [evenPoly]
  · have h:k=0:=by omega
    subst k
    norm_num [fixedCount_formula,fixedShift,evenPoly,bin3]

theorem fixed_odd_poly (k:ℕ) : (fixedCount (2*k+1):ℚ)=oddPoly (k:ℚ) := by
  by_cases hk:2≤k
  · rw [fixedCount_formula]
    have h0 : fixedShift (2*k+1) 0=0 := by unfold fixedShift; split_ifs with h <;> omega
    have h2 : fixedShift (2*k+1) 2=0 := by unfold fixedShift; split_ifs with h <;> omega
    have h3 : fixedShift (2*k+1) 3=(3+(k-1)).choose (k-1) := by
      unfold fixedShift
      have H : (2*k+1-3)/2=k-1 := by omega
      simp only [show 3≤2*k+1 by omega,show (2*k+1-3)%2=0 by omega,true_and,ite_true,H]
      congr 1
      omega
    have h5 : fixedShift (2*k+1) 5=(3+(k-2)).choose (k-2) := by
      unfold fixedShift
      have H : (2*k+1-5)/2=k-2 := by omega
      simp only [show 5≤2*k+1 by omega,show (2*k+1-5)%2=0 by omega,true_and,ite_true,H]
      congr 1
      omega
    rw [h0,h2,h3,h5]
    push_cast
    rw [choose3_poly,choose3_poly,Nat.cast_sub (by omega:1≤k),Nat.cast_sub hk]
    norm_num [oddPoly]
  · interval_cases k <;> norm_num [fixedCount_formula,fixedShift,oddPoly,bin3]

end
end ClarkeDilates
