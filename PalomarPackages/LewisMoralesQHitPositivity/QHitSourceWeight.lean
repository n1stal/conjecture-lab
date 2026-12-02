module
public import QHitWeight
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace QHit
open Polynomial Finset
open scoped BigOperators
noncomputable section

def qFact (q n : ℕ) : ℚ :=
  ∏ j ∈ range n, ((q:ℚ)^(j+1)-1)/((q:ℚ)-1)

def pochInv (q r : ℕ) : ℚ[X] :=
  ∏ j ∈ range r, (1-C (((q:ℚ)^j)⁻¹)*X)

def literalHit (q m n : ℕ) (mr : ℕ → ℕ) : ℚ[X] :=
  C ((q:ℚ)^(m*(m-1)/2)) *
    ∑ r ∈ range (m+1), C ((mr r:ℚ)/((q:ℚ)-1)^r *
      qFact q (n-r)/qFact q (n-m)*(-1)^r) * pochInv q r

theorem qFact_zero (q : ℕ) : qFact q 0=1 := by simp [qFact]

theorem qFact_succ (q n : ℕ) :
    qFact q (n+1) = qFact q n * (((q:ℚ)^(n+1)-1)/((q:ℚ)-1)) := by
  unfold qFact
  rw [prod_range_succ]

theorem qFact_pos {q : ℕ} (hq : 1<q) (n : ℕ) : 0<qFact q n := by
  unfold qFact
  apply Finset.prod_pos
  intro j _
  apply div_pos
  · exact (by simpa only [pow_zero] using weight_den_pos hq (by omega : 0<j+1))
  · exact sub_pos.mpr (by exact_mod_cast hq)

theorem qFact_ne_zero {q : ℕ} (hq : 1<q) (n : ℕ) : qFact q n ≠0 :=
  (qFact_pos hq n).ne'

private theorem qFact_ratio_succ {q n r : ℕ} (hq : 1<q) (hr : r<n) :
    qFact q n/qFact q (n-(r+1)) =
      (qFact q n/qFact q (n-r))*(((q:ℚ)^(n-r)-1)/((q:ℚ)-1)) := by
  have hidx : n-(r+1)+1=n-r := by omega
  have hq1 : (q:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q≠1))
  have hf := qFact_ne_zero hq (n-(r+1))
  have hpow : (q:ℚ)^(n-r)-1 ≠ 0 := by
    have h := weight_den_pos hq (by omega : 0<n-r)
    simpa only [pow_zero] using h.ne'
  calc
    _ = qFact q n / (qFact q (n-(r+1))*(((q:ℚ)^(n-r)-1)/((q:ℚ)-1))) * (((q:ℚ)^(n-r)-1)/((q:ℚ)-1)) := by field_simp
    _ = _ := by
      have hF := qFact_succ q (n-(r+1))
      rw [hidx] at hF
      rw [←hF]

private theorem qPowDifference {q n r : ℕ} (hr : r≤n) :
    (q:ℚ)^n-(q:ℚ)^r = (q:ℚ)^r * ((q:ℚ)^(n-r)-1) := by
  have hi : r+(n-r)=n := by omega
  nth_rw 1 [← hi]
  rw [pow_add]
  ring

private theorem tri_succ (m : ℕ) :
    (m+1)*((m+1)-1)/2 = m*(m-1)/2+m := by
  rw [←Finset.sum_range_id,←Finset.sum_range_id,Finset.sum_range_succ]

theorem den_product_eq {q n m : ℕ} (hq : 1<q) (hm : m≤n) :
    ∏ j∈range m, ((q:ℚ)^n-(q:ℚ)^j) =
      (q:ℚ)^(m*(m-1)/2)*(qFact q n/qFact q (n-m))*((q:ℚ)-1)^m := by
  have hq1 : (q:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q≠1))
  induction m with
  | zero => simp [qFact_ne_zero hq]
  | succ m ih =>
    rw [prod_range_succ,ih (by omega),tri_succ,pow_add,
      qFact_ratio_succ hq (by omega),pow_succ,qPowDifference (by omega : m≤n)]
    field_simp

private theorem pochInv_succ (q r : ℕ) :
    pochInv q (r+1)=pochInv q r*(1-C (((q:ℚ)^r)⁻¹)*X) := by
  unfold pochInv
  rw [prod_range_succ]

private theorem factorSource {q n r : ℕ} (hq : 1<q) (hr : r<n) :
    C ((q:ℚ)^(n-r)-1) *
      (C (((q:ℚ)^n-(q:ℚ)^r)⁻¹)*(X-C ((q:ℚ)^r))) =
    - (1-C (((q:ℚ)^r)⁻¹)*X) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (by omega : q≠0)
  have hpow : (q:ℚ)^(n-r)-1 ≠0 := by
    have h := weight_den_pos hq (by omega : 0<n-r)
    simpa only [pow_zero] using h.ne'
  have hsc : ((q:ℚ)^(n-r)-1)*((q:ℚ)^n-(q:ℚ)^r)⁻¹ = ((q:ℚ)^r)⁻¹ := by
    rw [qPowDifference hr.le]
    field_simp
  rw [←mul_assoc,←C_mul,hsc,mul_sub,←C_mul,inv_mul_cancel₀ (pow_ne_zero _ hq0),map_one]
  ring

theorem signedPoch_eq_weight {q n r : ℕ} (hq : 1<q) (hr : r≤n) :
    C ((-1:ℚ)^r)*pochInv q r =
    C ((qFact q n/qFact q (n-r))*((q:ℚ)-1)^r)*weight q n r := by
  have hq1 : (q:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q≠1))
  induction r with
  | zero => simp [pochInv,qFact_ne_zero hq]
  | succ r ih =>
    have hrat : (qFact q n/qFact q (n-(r+1)))*((q:ℚ)-1)^(r+1) =
        ((qFact q n/qFact q (n-r))*((q:ℚ)-1)^r)*((q:ℚ)^(n-r)-1) := by
      rw [qFact_ratio_succ hq (by omega),pow_succ]
      field_simp
    rw [pochInv_succ,pow_succ,C_mul,hrat,C_mul,weight_succ]
    calc
      _ = (C ((-1:ℚ)^r)*pochInv q r)*(-(1-C (((q:ℚ)^r)⁻¹)*X)) := by
        simp only [map_neg,map_one]
        ring
      _ = _ := by
        rw [ih (by omega),←factorSource (n:=n) (r:=r) hq (by omega)]
        ring

theorem literalHit_eq_common {q m n : ℕ} (hq : 1<q) (hm : m≤n) (mr : ℕ→ℕ) :
    literalHit q m n mr =
    C ((∏ j∈range m, ((q:ℚ)^n-(q:ℚ)^j))/((q:ℚ)-1)^m) *
      ∑ r∈range (m+1), C (mr r:ℚ)*weight q n r := by
  have hq1 : (q:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q≠1))
  have hden : (∏ j∈range m, ((q:ℚ)^n-(q:ℚ)^j))/((q:ℚ)-1)^m =
      (q:ℚ)^(m*(m-1)/2)*(qFact q n/qFact q (n-m)) := by
    rw [den_product_eq hq hm]
    field_simp
  unfold literalHit
  rw [hden,mul_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : r≤n := by have := Finset.mem_range.mp hr; omega
  rw [C_mul (a:=((mr r:ℚ)/((q:ℚ)-1)^r*qFact q (n-r)/qFact q (n-m))) (b:=(-1:ℚ)^r),mul_assoc (C _) (C _) (pochInv q r),signedPoch_eq_weight hq hrn]
  have hsc : ((mr r:ℚ)/((q:ℚ)-1)^r*qFact q (n-r)/qFact q (n-m)) *
      ((qFact q n/qFact q (n-r))*((q:ℚ)-1)^r) =
      (qFact q n/qFact q (n-m))*(mr r:ℚ) := by
    field_simp [qFact_ne_zero hq]
  rw [←mul_assoc _ _ (weight q n r),←mul_assoc _ _ (weight q n r),←C_mul,hsc,C_mul,C_mul]
  ring

theorem literalHit_common_pos {q m n : ℕ} (hq : 1<q) (hm : m≤n) :
    0 < (∏ j∈range m, ((q:ℚ)^n-(q:ℚ)^j))/((q:ℚ)-1)^m := by
  apply div_pos
  · apply Finset.prod_pos
    intro j hj
    exact weight_den_pos hq (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)
  · exact pow_pos (sub_pos.mpr (by exact_mod_cast hq)) _

#print axioms literalHit_eq_common
#print axioms literalHit_common_pos
end
end QHit
