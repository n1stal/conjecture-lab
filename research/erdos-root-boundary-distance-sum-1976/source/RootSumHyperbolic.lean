module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real

/-- A nonnegative power increment is increasing in its base. -/
private theorem pow_increment_mono {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (k : ℕ) :
    (x+c)^k-x^k ≤ (y+c)^k-y^k := by
  have hy : 0 ≤ y := hx.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hnon : 0 ≤ (x+c)^k-x^k :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx (by linarith) k)
    have hh := mul_le_mul (show x+c ≤ y+c by linarith) ih hnon (by positivity : 0 ≤ y+c)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) hc
    calc
      (x+c)^(k+1)-x^(k+1) = (x+c)*((x+c)^k-x^k)+c*x^k := by
        rw [pow_succ,pow_succ]
        ring
      _ ≤ (y+c)*((y+c)^k-y^k)+c*y^k := add_le_add hh hp
      _ = (y+c)^(k+1)-y^(k+1) := by rw [pow_succ,pow_succ]; ring

/-- The hyperbolic comparison needed to absorb the radial variance. -/
theorem sinh_variance_compare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sinh (a-b)^2 + sinh a*sinh b ≤ sinh (sqrt (a^2+b^2-a*b))^2 := by
  let X := (a-b)^2
  let Y := (a+b)^2
  let r := sqrt (a^2+b^2-a*b)
  have hX : 0 ≤ X := sq_nonneg _
  have hXY : X ≤ Y := by dsimp [X,Y]; nlinarith [mul_nonneg ha hb]
  have hrr : r^2 = a^2+b^2-a*b := Real.sq_sqrt (by nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b])
  have hsq : (2*r)^2 = Y+3*X := by dsimp [X,Y]; nlinarith
  have hcoef (k : ℕ) : ((2*(a-b))^2)^k + Y^k-X^k ≤ ((2*r)^2)^k := by
    have hinc := pow_increment_mono hX hXY (show 0 ≤ 3*X by positivity) k
    have hx4 : (2*(a-b))^2 = X+3*X := by dsimp [X]; ring
    rw [hx4,hsq]
    linarith
  have hleft := ((Real.hasSum_cosh (2*(a-b))).add (Real.hasSum_cosh (a+b))).sub
    (Real.hasSum_cosh (a-b))
  have hright := Real.hasSum_cosh (2*r)
  have hle := hleft.summable.tsum_le_tsum (fun k => by
    have hd : 0 ≤ ((2*k).factorial : ℝ) := by positivity
    change (2*(a-b))^(2*k)/((2*k).factorial : ℝ) +
        (a+b)^(2*k)/((2*k).factorial : ℝ) -
        (a-b)^(2*k)/((2*k).factorial : ℝ) ≤
        (2*r)^(2*k)/((2*k).factorial : ℝ)
    rw [← add_div,← sub_div]
    simp only [pow_mul]
    exact div_le_div_of_nonneg_right (hcoef k) hd) hright.summable
  rw [hleft.tsum_eq,hright.tsum_eq] at hle
  have hl : cosh (2*(a-b))+cosh (a+b)-cosh (a-b) =
      1+2*(sinh (a-b)^2+sinh a*sinh b) := by
    rw [Real.cosh_two_mul,Real.cosh_sq,Real.cosh_add,Real.cosh_sub]
    ring
  have hr : cosh (2*r) = 1+2*sinh r^2 := by
    rw [Real.cosh_two_mul,Real.cosh_sq]
    ring
  rw [hl,hr] at hle
  exact (show sinh (a-b)^2+sinh a*sinh b ≤ sinh r^2 by linarith)

/-- Splitting a symmetric hyperbolic regularizer into its product and
a nonnegative variance term. -/
theorem sinh_mean_ge_mul (a b : ℝ) :
    sinh a * sinh b ≤ sinh ((a+b)/2)^2 := by
  have h1 : cosh (a+b) = 1+2*sinh ((a+b)/2)^2 := by
    calc
      _ = cosh (2*((a+b)/2)) := by congr 1; ring
      _ = _ := by rw [Real.cosh_two_mul,Real.cosh_sq]; ring
  have h2 : cosh (a-b) = 1+2*sinh ((a-b)/2)^2 := by
    calc
      _ = cosh (2*((a-b)/2)) := by congr 1; ring
      _ = _ := by rw [Real.cosh_two_mul,Real.cosh_sq]; ring
  rw [Real.cosh_add] at h1
  rw [Real.cosh_sub] at h2
  nlinarith [sq_nonneg (sinh ((a-b)/2))]

theorem one_sub_exp_neg_two_mul (x : ℝ) :
    1 - exp (-2*x) = 2*exp (-x)*sinh x := by
  have he : exp (-x)*exp x=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have he2 : exp (-2*x)=exp (-x)*exp (-x) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [Real.sinh_eq,he2]
  nlinarith

/-- Exponential form of the exact diagonal ratio. -/
theorem sinh_exp_ratio {x : ℝ} (hx : 0 < x) (n : ℕ) :
    exp (((n:ℝ)-1)*x) *
      ((1-exp (-2*(n:ℝ)*x))/(1-exp (-2*x))) =
      sinh ((n:ℝ)*x)/sinh x := by
  have hxs : sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  rw [show -2*(n:ℝ)*x = -2*((n:ℝ)*x) by ring,
    one_sub_exp_neg_two_mul ((n:ℝ)*x),one_sub_exp_neg_two_mul x]
  have he : exp (((n:ℝ)-1)*x) * exp (-((n:ℝ)*x)) = exp (-x) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  calc
    _ = (exp (((n:ℝ)-1)*x)*exp (-((n:ℝ)*x))/exp (-x)) *
        (sinh ((n:ℝ)*x)/sinh x) := by
      field_simp [hxs, Real.exp_ne_zero (-x)] <;> ring
    _ = _ := by rw [he,div_self (Real.exp_ne_zero (-x)),one_mul]

end Erdos1976RootSum
