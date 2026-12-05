module
public import TailBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set
open scoped Classical

/-- The literal standard-Cauchy probability of [a-W,a+W]. -/
def standardWindowMass (a W : ℝ) : ℝ :=
  (Real.arctan (a+W)-Real.arctan (a-W))/Real.pi

private theorem arctan_ge_half {x:ℝ} (hx:0≤x) (hx1:x≤1) :
    x/2 ≤ Real.arctan x := by
  have hb (z:ℝ) (hz:z∈interior (Icc (0:ℝ) 1)) :
      (1/2:ℝ) ≤ deriv Real.arctan z := by
    have hz' := interior_subset hz
    rw [Real.deriv_arctan]
    change (1/2:ℝ) ≤ 1/(1+z^2)
    apply (le_div_iff₀ (by positivity)).mpr
    have hle : z^2 ≤ 1 := by nlinarith [mul_nonneg hz'.1 (sub_nonneg.mpr hz'.2)]
    linarith
  have h := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    hb 0 (by simp) x ⟨hx,hx1⟩ hx
  simpa [Real.arctan_zero,div_eq_mul_inv,mul_comm] using h

/-- A uniform shifted-window margin. Algebraic arctangent addition avoids
any second-derivative or differentiation-under-integral assumption. -/
theorem standardWindowMass_lower {a W:ℝ} (hW:1≤W) (hW2:W≤2)
    (ha:|a|≤Real.sqrt (W-1)/2) :
    1/2+(W-1)/(8*Real.pi) ≤ standardWindowMass a W := by
  have hd : 0≤W-1 := sub_nonneg.mpr hW
  have hs : Real.sqrt (W-1)^2=W-1 := Real.sq_sqrt hd
  have hs1 : Real.sqrt (W-1)≤1 := by
    nlinarith [Real.sqrt_nonneg (W-1)]
  have ha2 : a^2≤(W-1)/4 := by
    calc
      a^2=|a|^2 := (sq_abs a).symm
      _ ≤ (Real.sqrt (W-1)/2)^2 :=
        pow_le_pow_left₀ (abs_nonneg a) ha 2
      _ = (W-1)/4 := by rw [div_pow,hs]; norm_num
  by_cases he : W=1
  · subst W
    have ha0 : a=0 := abs_eq_zero.mp (le_antisymm (by simpa using ha) (abs_nonneg _))
    subst a
    unfold standardWindowMass
    simp only [zero_add,zero_sub,Real.arctan_neg,Real.arctan_one,sub_self,zero_div,add_zero]
    field_simp [Real.pi_ne_zero] <;> norm_num
  have hdpos : 0<W-1 := sub_pos.mpr (lt_of_le_of_ne hW (Ne.symm he))
  have hnum : W-1 ≤ W^2-a^2-1 := by
    nlinarith [sq_nonneg (W-1)]
  have hnumpos : 0<W^2-a^2-1 := hdpos.trans_le hnum
  have ha1 : |a|≤1/2 := ha.trans (by linarith)
  have hpos : 0<W+a := by linarith [(abs_le.mp ha1).1]
  have hprod : 1<(W+a)*(W-a) := by nlinarith
  let z := (W^2-a^2-1)/(2*W)
  have hz : 0<z := div_pos hnumpos (by positivity)
  have hzlo : (W-1)/4 ≤ z := by
    dsimp [z]
    apply (le_div_iff₀ (by positivity : 0<2*W)).mpr
    have hh : 0≤(W-1)*(2-W) := mul_nonneg hd (sub_nonneg.mpr hW2)
    nlinarith
  have hArg : Real.arctan (a+W)-Real.arctan (a-W) =
      Real.pi/2+Real.arctan z := by
    have hsum := Real.arctan_add_eq_add_pi hprod hpos
    have hratio : ((W+a)+(W-a))/(1-(W+a)*(W-a)) = -z⁻¹ := by
      dsimp [z]
      have hden : 1-(W+a)*(W-a)≠0 := by linarith
      field_simp [hden,hnumpos.ne',show W≠0 by linarith]
      <;> ring
    rw [hratio,Real.arctan_neg,Real.arctan_inv_of_pos hz] at hsum
    have hneg : a-W=-(W-a) := by ring
    rw [hneg,Real.arctan_neg]
    rw [show a+W=W+a by ring]
    linarith
  have hlo := (arctan_ge_half (x:=(W-1)/4) (div_nonneg hd (by norm_num)) (by linarith)).trans
    (Real.arctan_mono hzlo)
  unfold standardWindowMass
  rw [hArg]
  apply (le_div_iff₀ Real.pi_pos).mpr
  have hrewrite : (1/2+(W-1)/(8*Real.pi))*Real.pi =
      Real.pi/2+(W-1)/8 := by field_simp [Real.pi_ne_zero] <;> ring
  rw [hrewrite]
  linarith

end Erdos1968Tail
