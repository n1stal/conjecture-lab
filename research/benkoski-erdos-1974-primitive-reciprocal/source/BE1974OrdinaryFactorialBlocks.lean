module
public import BE1974OrdinaryBase
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

/-- Group into consecutive blocks of t factors, each at most the block's
right endpoint. All quantities are integers. -/
theorem factorial_upper_blocks (a t:ℕ) :
    (a*t).factorial ≤ (a.factorial*t^a)^t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ht : t≤(a+1)*t := by rw [Nat.succ_mul]; omega
    have hsub : (a+1)*t-t=a*t := by rw [Nat.succ_mul]; omega
    have he := Nat.factorial_mul_descFactorial ht
    rw [hsub] at he
    calc
      ((a+1)*t).factorial =
          (a*t).factorial*((a+1)*t).descFactorial t := he.symm
      _ ≤ (a.factorial*t^a)^t*((a+1)*t)^t :=
          Nat.mul_le_mul ih (Nat.descFactorial_le_pow _ _)
      _ = ((a+1).factorial*t^(a+1))^t := by
        rw [←mul_pow,Nat.factorial_succ,pow_succ]
        congr 1
        ring

/-- Group all but the initial t factors by their left endpoint. -/
theorem factorial_lower_blocks (a t:ℕ) :
    t.factorial*(a.factorial*t^a)^t ≤ ((a+1)*t).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : ((a+1)*t).factorial*(((a+1)*t)+1)^t≤(((a+1)*t)+t).factorial :=
      Nat.factorial_mul_pow_le_factorial
    calc
      t.factorial*((a+1).factorial*t^(a+1))^t =
          t.factorial*((a.factorial*t^a)*((a+1)*t))^t := by
        congr 1
        congr 1
        rw [Nat.factorial_succ,pow_succ]
        ring
      _ = (t.factorial*(a.factorial*t^a)^t)*((a+1)*t)^t := by
        rw [mul_pow,mul_assoc]
      _ ≤ ((a+1)*t).factorial*((a+1)*t)^t := Nat.mul_le_mul_right _ ih
      _ ≤ ((a+1)*t).factorial*(((a+1)*t)+1)^t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ ≤ (((a+1)*t)+t).factorial := he
      _ = ((a+1+1)*t).factorial := by
        congr 1
        ring

private lemma two_pow_le_factorial_succ (n:ℕ) :
    2^n≤(n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.factorial_succ]
    calc
      (2:ℕ)^n*2≤(n+1).factorial*(n+1+1) :=
        Nat.mul_le_mul ih (by omega)
      _ = _ := Nat.mul_comm _ _

private lemma reciprocal_factorial_bound (n:ℕ) :
    (1:ℝ)/((n+1).factorial:ℝ)≤(1/2:ℝ)^n := by
  rw [div_pow,one_pow]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact_mod_cast two_pow_le_factorial_succ n

private lemma sum_recip_factorial_le_three (n:ℕ) :
    (∑j∈range (n+1),(1:ℝ)/(j.factorial:ℝ))≤3 := by
  have h : ∀n:ℕ,
      (∑j∈range (n+1),(1:ℝ)/(j.factorial:ℝ))≤3-2*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith [reciprocal_factorial_bound n]
  exact (h n).trans (by
    have hp : 0≤2*(1/2:ℝ)^n := by positivity
    linarith)

/-- A finite binomial estimate, avoiding any analytic exponential
approximation or infinite series. -/
lemma binomial_ratio_le_three {t:ℕ}(ht:0<t) :
    (1+(1:ℝ)/(t:ℝ))^t≤3 := by
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  rw [add_comm,add_pow]
  apply le_trans _ (sum_recip_factorial_le_three t)
  apply sum_le_sum
  intro j hj
  have hc := Nat.descFactorial_le_pow t j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hc
  have hcR : (j.factorial:ℝ)*(t.choose j:ℝ)≤(t:ℝ)^j := by exact_mod_cast hc
  calc
    ((1:ℝ)/(t:ℝ))^j*1^(t-j)*(t.choose j:ℝ) =
        (t.choose j:ℝ)/(t:ℝ)^j := by rw [div_pow,one_pow,one_pow,mul_one]; ring
    _ ≤ 1/(j.factorial:ℝ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul,mul_comm]
      exact hcR

/-- Coarse inverse-factorial bound t! ≥ (t/3)^t, obtained by induction. -/
theorem factorial_ge_third_pow (t:ℕ) :
    ((t:ℝ)/3)^t ≤ (t.factorial:ℝ) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases ht:t=0
    · subst t
      norm_num
    have ht0 : 0<t := Nat.pos_of_ne_zero ht
    have htR : 0<(t:ℝ) := by exact_mod_cast ht0
    have he : ((t:ℝ)+1)/3=((t:ℝ)/3)*(1+1/(t:ℝ)) := by
      field_simp [htR.ne']
    have hbase :
        (((t:ℝ)+1)/3)^t≤3*((t:ℝ)/3)^t := calc
      _ = ((t:ℝ)/3)^t*(1+(1:ℝ)/(t:ℝ))^t := by rw [he,mul_pow]
      _ ≤ ((t:ℝ)/3)^t*3 := mul_le_mul_of_nonneg_left
        (binomial_ratio_le_three ht0) (by positivity)
      _ = _ := mul_comm _ _
    rw [Nat.cast_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    calc
      (((t:ℝ)+1)/3)^t*(((t:ℝ)+1)/3)≤
          (3*((t:ℝ)/3)^t)*(((t:ℝ)+1)/3) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ((t:ℝ)/3)^t*((t:ℝ)+1) := by ring
      _ ≤ (t.factorial:ℝ)*((t:ℝ)+1) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := mul_comm _ _

/-- The lower block estimate in the form needed at deficit 117t. -/
theorem factorial_117_lower (t:ℕ) :
    (((116:ℕ).factorial:ℝ)*(t:ℝ)^117/3)^t≤((117*t).factorial:ℝ) := by
  have hb := factorial_lower_blocks 116 t
  have hbR : (t.factorial:ℝ)*(((116:ℕ).factorial:ℝ)*(t:ℝ)^116)^t≤
      ((117*t).factorial:ℝ) := by exact_mod_cast hb
  calc
    _ = ((t:ℝ)/3)^t*(((116:ℕ).factorial:ℝ)*(t:ℝ)^116)^t := by
      rw [←mul_pow]
      congr 1
      rw [show 117=116+1 by decide,pow_succ]
      ring
    _ ≤ (t.factorial:ℝ)*(((116:ℕ).factorial:ℝ)*(t:ℝ)^116)^t :=
      mul_le_mul_of_nonneg_right (factorial_ge_third_pow t) (by positivity)
    _ ≤ _ := hbR

end BenkoskiErdos1974
