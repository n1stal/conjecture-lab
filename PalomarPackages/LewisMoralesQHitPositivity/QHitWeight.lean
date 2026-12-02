module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace QHit
open Polynomial Finset
open scoped BigOperators
noncomputable section

def weight (q n r : ℕ) : ℚ[X] :=
  ∏ j ∈ range r, C (((q:ℚ)^n-(q:ℚ)^j)⁻¹) * (X-C ((q:ℚ)^j))

@[simp] theorem weight_zero (q n : ℕ) : weight q n 0 = 1 := by simp [weight]

theorem weight_succ (q n r : ℕ) :
    weight q n (r+1) = weight q n r *
      (C (((q:ℚ)^n-(q:ℚ)^r)⁻¹) * (X-C ((q:ℚ)^r))) := by
  unfold weight
  rw [prod_range_succ]

theorem weight_one (q n : ℕ) :
    weight q n 1 = C (((q:ℚ)^n-1)⁻¹) * (X-1) := by
  rw [weight_succ,weight_zero,one_mul,pow_zero,map_one]

theorem weight_den_pos {q n r : ℕ} (hq : 1<q) (hr : r<n) :
    0 < (q:ℚ)^n-(q:ℚ)^r := by
  apply sub_pos.mpr
  exact pow_lt_pow_right₀ (by exact_mod_cast hq) hr

theorem weight_one_mul_den {q n : ℕ} (hq : 1<q) (hn : 0<n) :
    C ((q:ℚ)^n-1) * weight q n 1 = X-1 := by
  have hne : (q:ℚ)^n-1 ≠ 0 := by
    have h := weight_den_pos hq hn
    simpa only [pow_zero] using h.ne'
  rw [weight_one, ←mul_assoc, ←C_mul, mul_inv_cancel₀ hne,map_one,one_mul]

theorem weight_one_ne_zero {q n : ℕ} (hq : 1<q) (hn : 0<n) :
    weight q n 1 ≠ 0 := by
  intro h
  have H := weight_one_mul_den hq hn
  rw [h,mul_zero] at H
  have hh := congrArg (fun p:ℚ[X] => p.coeff 1) H
  rw [coeff_zero,coeff_sub,coeff_X_one,coeff_one] at hh
  norm_num at hh

private theorem factor_shift {q n r : ℕ} (hq : 1<q) (hn : 0<n)
    (hr : r+1<n) :
    (C (((q:ℚ)^(n-1)-(q:ℚ)^r)⁻¹) * (X-C ((q:ℚ)^r))).comp (C ((q:ℚ)⁻¹)*X) =
      C (((q:ℚ)^n-(q:ℚ)^(r+1))⁻¹) * (X-C ((q:ℚ)^(r+1))) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hn1 : n-1+1=n := by omega
  have hD : (q:ℚ)^n-(q:ℚ)^(r+1) = (q:ℚ)*((q:ℚ)^(n-1)-(q:ℚ)^r) := by
    nth_rw 1 [←hn1]
    rw [pow_succ,pow_succ]
    ring
  have hbase : (q:ℚ)^(n-1)-(q:ℚ)^r ≠ 0 := (weight_den_pos hq (by omega : r<n-1)).ne'
  have hinv : ((q:ℚ)^n-(q:ℚ)^(r+1))⁻¹ =
      ((q:ℚ)^(n-1)-(q:ℚ)^r)⁻¹*(q:ℚ)⁻¹ := by
    rw [hD,mul_inv_rev]
  have hconst : ((q:ℚ)^(n-1)-(q:ℚ)^r)⁻¹*(q:ℚ)⁻¹*(q:ℚ)^(r+1) =
      ((q:ℚ)^(n-1)-(q:ℚ)^r)⁻¹*(q:ℚ)^r := by
    rw [pow_succ]
    field_simp
  rw [mul_comp,C_comp,sub_comp,X_comp,C_comp,hinv,C_mul]
  rw [mul_sub,mul_sub,←mul_assoc,←C_mul,←C_mul,←C_mul,hconst]

theorem weight_one_mul_shift {q n r : ℕ} (hq : 1<q) (hn : 0<n) (hr : r<n) :
    weight q n 1 * (weight q (n-1) r).comp (C ((q:ℚ)⁻¹)*X) =
      weight q n (r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [weight_succ q (n-1) r,mul_comp,←mul_assoc,
      ih (by omega),factor_shift hq hn (by omega),weight_succ q n (r+1)]

theorem weight_avg {q n r : ℕ} (hq : 1<q) (hr : r<n) :
    C ((q:ℚ)^r-1)*weight q n r +
      C ((q:ℚ)^n-(q:ℚ)^r)*weight q n (r+1) =
    C ((q:ℚ)^n-1)*weight q n 1*weight q n r := by
  have hden := (weight_den_pos hq hr).ne'
  rw [weight_succ q n r,weight_one_mul_den hq (by omega)]
  calc
    _ = C ((q:ℚ)^r-1)*weight q n r +
        (C ((q:ℚ)^n-(q:ℚ)^r)*C (((q:ℚ)^n-(q:ℚ)^r)⁻¹))*
          ((X-C ((q:ℚ)^r))*weight q n r) := by ring
    _ = _ := by
      rw [←C_mul,mul_inv_cancel₀ hden,map_one,one_mul,C_sub,map_one]
      ring

theorem coeff_comp_scale (p : ℚ[X]) (a : ℚ) (i : ℕ) :
    (p.comp (C a*X)).coeff i = p.coeff i*a^i := by
  induction p using Polynomial.induction_on' with
  | add p' q hp hq => simp only [add_comp,coeff_add,hp,hq]; ring
  | monomial n c =>
    rw [monomial_comp,mul_pow,←C_pow,←mul_assoc,←C_mul,coeff_C_mul_X_pow]
    rw [←C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow]
    split <;> simp_all

theorem comp_q_pos_coeff {q : ℕ} (p : ℚ[X]) (hp : ∀ i, 0≤p.coeff i) :
    ∀ i, 0≤(p.comp (C ((q:ℚ)⁻¹)*X)).coeff i := by
  intro i
  rw [coeff_comp_scale]
  exact mul_nonneg (hp i) (pow_nonneg (inv_nonneg.mpr (by positivity)) _)

#print axioms weight_one_mul_shift
#print axioms weight_avg
#print axioms comp_q_pos_coeff
end
end QHit
