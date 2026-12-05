module
public import RootSumSlopeBounds
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Set

def breakpoint : ℝ := (4+Real.sqrt 7)/3
def adaptiveQuad (x : ℝ) : ℝ := x+3/2*(x-1)^2
def adaptiveQuadSlope (x : ℝ) : ℝ := 3*x-2
def adaptive (x : ℝ) : ℝ := if x ≤ breakpoint then adaptiveQuad x else 2*x

theorem breakpoint_bounds : (11:ℝ)/5 < breakpoint ∧ breakpoint < 9/4 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  have hp := Real.sqrt_nonneg (7:ℝ)
  have hl : (13:ℝ)/5 < √7 := by
    by_contra! h
    have hh := pow_le_pow_left₀ hp h 2
    norm_num at hh
  have hu : √(7:ℝ)<11/4 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤11/4 by norm_num) h 2
    norm_num at hh
  unfold breakpoint
  constructor <;> linarith

theorem adaptiveQuad_breakpoint : adaptiveQuad breakpoint = 2*breakpoint := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  unfold adaptiveQuad breakpoint
  nlinarith

theorem adaptiveQuad_ge (x : ℝ) : x ≤ adaptiveQuad x := by
  unfold adaptiveQuad
  nlinarith [sq_nonneg (x-1)]

theorem adaptiveQuad_pos {x : ℝ} (hx : 0<x) : 0<adaptiveQuad x :=
  hx.trans_le (adaptiveQuad_ge x)

theorem adaptive_ge {x : ℝ} (hx : 0≤x) : x≤adaptive x := by
  unfold adaptive
  split
  · exact adaptiveQuad_ge x
  · linarith

theorem adaptive_pos {x : ℝ} (hx : 0<x) : 0<adaptive x :=
  hx.trans_le (adaptive_ge hx.le)

theorem adaptive_one : adaptive 1 = 1 := by
  rw [adaptive,if_pos (by linarith [breakpoint_bounds.1])]
  norm_num [adaptiveQuad]

theorem adaptive_eq_linear {x : ℝ} (hx : breakpoint≤x) :
    adaptive x = 2*x := by
  rcases hx.eq_or_lt with he|he
  · rw [←he,adaptive,if_pos (le_refl _),adaptiveQuad_breakpoint]
  · exact if_neg (not_le.mpr he)

theorem hasDerivAt_adaptiveQuad (x : ℝ) :
    HasDerivAt adaptiveQuad (adaptiveQuadSlope x) x := by
  have h := (hasDerivAt_id x).add
    ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3/2:ℝ))
  convert h using 1
  all_goals
    first
    | (funext y; simp [adaptiveQuad,id,Pi.add_apply,Pi.pow_apply] <;> ring)
    | (simp [adaptiveQuadSlope,id] <;> ring)

theorem hasDerivAt_adaptiveQuadSlope (x : ℝ) :
    HasDerivAt adaptiveQuadSlope 3 x := by
  convert ((hasDerivAt_id x).const_mul (3:ℝ)).sub_const 2 using 1
  all_goals
    first
    | (funext y; simp [adaptiveQuadSlope,id])
    | norm_num

theorem adaptiveQuad_bounds {x : ℝ} (hx : 0≤x) (hX : x≤3/2) :
    adaptiveQuad x≤15/8 ∧ |adaptiveQuadSlope x|≤5/2 := by
  have hprod := mul_nonneg hx (show 0≤3/2-x by linarith)
  constructor
  · unfold adaptiveQuad; nlinarith
  · apply abs_le.mpr
    unfold adaptiveQuadSlope
    constructor <;> linarith

private theorem adaptive_pair_ordered {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    2*√(x^2+y^2-x*y) ≤ adaptive x+adaptive y := by
  have hy : 0<y := hx.trans_le hxy
  have hz : 0≤x^2+y^2-x*y := by nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  have hs := Real.sq_sqrt hz
  have hp := Real.sqrt_nonneg (x^2+y^2-x*y)
  by_cases h : y≤breakpoint
  · rw [adaptive,if_pos (hxy.trans h),adaptive,if_pos h]
    have hi : adaptiveQuad x+adaptiveQuad y =
        x^2+y^2-x*y+1+(x+y-2)^2/2 := by unfold adaptiveQuad; ring
    rw [hi]
    nlinarith [sq_nonneg (√(x^2+y^2-x*y)-1),sq_nonneg (x+y-2)]
  · rw [adaptive_eq_linear (le_of_lt (lt_of_not_ge h))]
    have ht : √(x^2+y^2-x*y)≤y := by
      have hm := mul_nonneg hx.le (sub_nonneg.mpr hxy)
      by_contra! hd
      have hstrict : y^2 < (√(x^2+y^2-x*y))^2 :=
        pow_lt_pow_left₀ hd hy.le (n:=2) (by decide)
      nlinarith
    have hU := adaptive_pos hx
    linarith

theorem adaptive_pair {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    2*√(x^2+y^2-x*y) ≤ adaptive x+adaptive y := by
  rcases le_total x y with h|h
  · exact adaptive_pair_ordered hx h
  · convert adaptive_pair_ordered hy h using 1 <;> ring

/-- Rational secant bounds on the intermediate branch.  This avoids an
additional convexity calculus lemma in the tangent proof. -/
theorem intermediate_scalar_bound {x : ℝ} (hx : 3/2≤x) (hX : x≤9/4) :
    x⁻¹+x/24+adaptiveQuad x*adaptiveQuadSlope x/48 < 1 := by
  have hp : 0≤(x-3/2)*(9/4-x) := mul_nonneg (by linarith) (by linarith)
  have hpos : 0<x := by linarith
  have hrec : x⁻¹ ≤ (30-8*x)/27 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<27)).mpr
    have he : x⁻¹*x=1 := inv_mul_cancel₀ hpos.ne'
    have hh : (x⁻¹*27)*x≤(30-8*x)*x := by nlinarith
    exact le_of_mul_le_mul_right hh hpos
  have hP : adaptiveQuad x*adaptiveQuadSlope x ≤
      75/16+731/32*(x-3/2) := by
    have hq := mul_nonneg hp (show 0≤(9/2)*(x+15/4)-9 by linarith)
    have he : 75/16+731/32*(x-3/2)-adaptiveQuad x*adaptiveQuadSlope x =
        (x-3/2)*(9/4-x)*((9/2)*(x+15/4)-9) := by
      unfold adaptiveQuad adaptiveQuadSlope
      ring
    linarith
  linarith

end Erdos1976RootSum
