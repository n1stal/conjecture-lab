module
public import TailChebHerglotz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro

theorem chebDen_ge_sq {h:ℝ} (hh1:h≤1) (s:ℝ) : h^2≤chebDen h s := by
  unfold chebDen
  nlinarith [mul_nonneg (sub_nonneg.mpr hh1) (sub_nonneg.mpr (Real.cos_le_one s))]

theorem chebDen_norm_sq (h s:ℝ) :
    chebDen h s=‖circleMap (0:ℂ) 1 s-circleMap 0 (1-h) 0‖^2 := by
  rw [norm_circleMap_sub_circleMap_sq]
  unfold chebDen
  simp
  ring

theorem chebCircle_lip (s t:ℝ) : ‖circleMap (0:ℂ) 1 s-circleMap 0 1 t‖≤2*|s-t| := by
  have hn : ‖circleMap (0:ℂ) 1 s-circleMap 0 1 t‖^2=
      (Real.cos s-Real.cos t)^2+(Real.sin s-Real.sin t)^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,circleMap_zero_re,circleMap_zero_im,one_mul]
    ring
  have h1:=Real.abs_cos_sub_cos_le s t
  have h2:=Real.abs_sin_sub_sin_le s t
  have ha : (Real.cos s-Real.cos t)^2≤|s-t|^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 _
  have hb : (Real.sin s-Real.sin t)^2≤|s-t|^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 _
  nlinarith [norm_nonneg (circleMap (0:ℂ) 1 s-circleMap 0 1 t),abs_nonneg (s-t)]

/-- Uniform local denominator comparability; no circular counting is needed. -/
theorem chebDen_compare {h:ℝ} (hh:0<h) (hh1:h≤1) {s t:ℝ} (hst:|s-t|≤h) :
    chebDen h s≤10*chebDen h t := by
  have hnorm : ‖circleMap (0:ℂ) 1 s-circleMap 0 (1-h) 0‖≤
      ‖circleMap (0:ℂ) 1 t-circleMap 0 (1-h) 0‖+2*h := by
    calc
      _=‖(circleMap (0:ℂ) 1 s-circleMap 0 1 t)+
          (circleMap (0:ℂ) 1 t-circleMap 0 (1-h) 0)‖ := by congr 1; ring
      _≤‖circleMap (0:ℂ) 1 s-circleMap 0 1 t‖+
          ‖circleMap (0:ℂ) 1 t-circleMap 0 (1-h) 0‖ := norm_add_le _ _
      _≤_ := by linarith [chebCircle_lip s t]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hb := chebDen_ge_sq hh1 t
  have he : h^2≤‖circleMap (0:ℂ) 1 t-circleMap 0 (1-h) 0‖^2 := by simpa only [chebDen_norm_sq] using hb
  rw [chebDen_norm_sq,chebDen_norm_sq]
  nlinarith [sq_nonneg (‖circleMap (0:ℂ) 1 t-circleMap 0 (1-h) 0‖-2*h)]

theorem chebDen_continuous (h:ℝ) : Continuous (chebDen h) := by unfold chebDen; fun_prop

theorem chebConj_continuous {h:ℝ} (hh:0<h) (hh1:h≤1) : Continuous (chebConj h) := by
  exact (continuous_const.mul Real.continuous_sin).div (chebDen_continuous h)
    (fun s=> (chebDen_pos hh hh1 s).ne')

theorem chebDen_deriv (h s:ℝ) : HasDerivAt (chebDen h) (2*(1-h)*Real.sin s) s := by
  unfold chebDen
  convert (hasDerivAt_const s (h^2)).add (((hasDerivAt_const s (1:ℝ)).sub
    (Real.hasDerivAt_cos s)).const_mul (2*(1-h))) using 1 <;> ring

theorem chebConj_deriv {h:ℝ} (hh:0<h) (hh1:h≤1) (s:ℝ) :
    HasDerivAt (chebConj h)
      (2*(1-h)*((1+(1-h)^2)*Real.cos s-2*(1-h))/(chebDen h s)^2) s := by
  unfold chebConj
  convert ((Real.hasDerivAt_sin s).const_mul (2*(1-h))).div (chebDen_deriv h s)
    (chebDen_pos hh hh1 s).ne' using 1
  change (2*(1-h)*((1+(1-h)^2)*Real.cos s-2*(1-h)))/(chebDen h s)^2 =
    ((2*(1-h)*Real.cos s)*chebDen h s-(2*(1-h)*Real.sin s)*(2*(1-h)*Real.sin s))/(chebDen h s)^2
  have he : 2*(1-h)*((1+(1-h)^2)*Real.cos s-2*(1-h)) =
      (2*(1-h)*Real.cos s)*chebDen h s-(2*(1-h)*Real.sin s)*(2*(1-h)*Real.sin s) := by
    unfold chebDen
    nlinarith [Real.sin_sq_add_cos_sq s,congrArg (fun z:ℝ=>4*(1-h)^2*z) (Real.sin_sq_add_cos_sq s)]
  rw [he]

theorem chebConj_deriv_abs {h:ℝ} (hh:0<h) (hh1:h≤1) (s:ℝ) :
    |deriv (chebConj h) s|≤2/chebDen h s := by
  have hD := chebDen_pos hh hh1 s
  have he : |(1+(1-h)^2)*Real.cos s-2*(1-h)|≤chebDen h s := by
    apply abs_le.mpr
    unfold chebDen
    constructor
    · have h := mul_nonneg (sq_nonneg h) (by linarith [Real.neg_one_le_cos s] : 0≤1+Real.cos s)
      nlinarith
    · have h := mul_nonneg (sq_nonneg (2-h)) (by linarith [Real.cos_le_one s] : 0≤1-Real.cos s)
      nlinarith
  rw [(chebConj_deriv hh hh1 s).deriv,abs_div,abs_mul,abs_of_nonneg (by linarith : 0≤2*(1-h)),abs_of_nonneg (sq_nonneg (chebDen h s))]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).2
  have hmul:=mul_le_mul_of_nonneg_left he (by linarith : 0≤2*(1-h))
  have heq : 2/chebDen h s*(chebDen h s)^2=2*chebDen h s := by field_simp [hD.ne'] <;> ring
  rw [heq]
  exact hmul.trans (by nlinarith [mul_nonneg hh.le hD.le])

theorem chebConj_local_lip {h:ℝ} (hh:0<h) (hh1:h≤1) {s t:ℝ}
    (hst:|s-t|≤h) : |chebConj h s-chebConj h t|≤(20/chebDen h t)*|s-t| := by
  have hd : Differentiable ℝ (chebConj h) := fun u=>(chebConj_deriv hh hh1 u).differentiableAt
  have hdb : ∀ u∈Set.uIcc s t, ‖deriv (chebConj h) u‖≤20/chebDen h t := by
    intro u hu
    have hu' : |t-u|≤h := by
      rw [Set.uIcc] at hu
      rw [abs_le] at hst ⊢
      rcases le_total s t with hst'|hst'
      · simp [min_eq_left hst',max_eq_right hst'] at hu
        constructor <;> linarith [hu.1,hu.2,hst.1,hst.2]
      · simp [min_eq_right hst',max_eq_left hst'] at hu
        constructor <;> linarith [hu.1,hu.2,hst.1,hst.2]
    rw [Real.norm_eq_abs]
    apply (chebConj_deriv_abs hh hh1 u).trans
    apply (div_le_div_iff₀ (chebDen_pos hh hh1 u) (chebDen_pos hh hh1 t)).2
    linarith [chebDen_compare hh hh1 hu']
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Set.uIcc s t) (fun u _=>hd u) hdb (convex_uIcc s t)
    (left_mem_uIcc) (right_mem_uIcc)
  simpa [Real.norm_eq_abs,abs_sub_comm] using hnorm

theorem tail_herglotz_re {h:ℝ} (hh:0<h) (hh1:h≤1/2) (θ t:ℝ) :
    (herglotzRieszKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t)).re =
      (1-(1-h)^2)/chebDen h (t-θ) := by
  rw [show (herglotzRieszKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t)).re=
    _root_.poissonKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t) by
      rw [poissonKernel_eq_re_herglotzRieszKernel]; rfl,
    poissonKernel_def,sub_zero,sub_zero,norm_circleMap_zero,norm_circleMap_zero,
    abs_of_nonneg (by linarith : 0≤1-h),abs_one,norm_circleMap_sub_circleMap_sq]
  unfold chebDen
  congr 1 <;> ring

/-- Native Poisson normalization controls total derivative and quadrature error. -/
theorem chebDen_inv_integral {h:ℝ} (hh:0<h) (hh1:h≤1/2) (θ:ℝ) :
    (∫ t in 0..2*Real.pi, (chebDen h (t-θ))⁻¹)≤2*Real.pi/h := by
  have hz : ‖circleMap (0:ℂ) (1-h) θ‖<1 := by
    rw [norm_circleMap_zero,abs_of_nonneg (by linarith : 0≤1-h)]
    linarith
  have hm := tail_circleKernel_re_mean hz
  rw [Real.circleAverage_def,smul_eq_mul] at hm
  have he : (∫ t in 0..2*Real.pi, (herglotzRieszKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t)).re)=
      ∫ t in 0..2*Real.pi, (1-(1-h)^2)*(chebDen h (t-θ))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t _
    change (herglotzRieszKernel 0 (circleMap 0 (1-h) θ) (circleMap 0 1 t)).re=(1-(1-h)^2)*(chebDen h (t-θ))⁻¹
    rw [tail_herglotz_re hh hh1,div_eq_mul_inv]
  rw [he,intervalIntegral.integral_const_mul] at hm
  have hpos : 0<(1-(1-h)^2) := by nlinarith
  have hI : (∫ t in 0..2*Real.pi, (chebDen h (t-θ))⁻¹) =
      2*Real.pi/(1-(1-h)^2) := by
    apply (eq_div_iff hpos.ne').2
    have hπ : 2*Real.pi≠0 := by positivity
    field_simp [hπ] at hm
    simpa only [one_div,mul_comm] using hm
  rw [hI]
  exact div_le_div_of_nonneg_left (by positivity) hh (by nlinarith)

theorem chebConj_minus_cot {h:ℝ} (hh:0<h) (hh1:h≤1) (s:ℝ) :
    tailCot s-chebConj h s=tailCot s*h^2/(chebDen h s) := by
  by_cases hzero : 1-Real.cos s=0
  · have hs : Real.sin s=0 := by nlinarith [Real.sin_sq_add_cos_sq s]
    simp [tailCot,chebConj,hzero,hs]
  · unfold tailCot chebConj
    have hd := (chebDen_pos hh hh1 s).ne'
    field_simp [hzero,hd]
    unfold chebDen
    ring

theorem abs_sin_nat_mul_le (n:ℕ) (s:ℝ) : |Real.sin ((n:ℝ)*s)|≤(n:ℝ)*|Real.sin s| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1:=mul_le_mul ih (Real.abs_cos_le_one s) (abs_nonneg _) (by positivity : 0≤(n:ℝ)*|Real.sin s|)
    have h2:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*s)) (abs_nonneg (Real.sin s))
    linarith

theorem chebMid_cos_zero {n:ℕ} (hn:0<n) (i:ℕ) :
    Real.cos ((n:ℝ)*chebMid n i)=0 := by
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have he : (n:ℝ)*chebMid n i=Real.pi/2+(i:ℝ)*Real.pi := by
    unfold chebMid chebH
    field_simp [hn0] <;> ring
  rw [he,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]

theorem chebCot_cancel {n:ℕ} (hn:0<n) (i:ℕ) (θ:ℝ) :
    |Real.cos ((n:ℝ)*θ)*tailCot (chebMid n i-θ)|≤2*(n:ℝ) := by
  let s:=chebMid n i-θ
  have hc : |Real.cos ((n:ℝ)*θ)|≤(n:ℝ)*|Real.sin s| := by
    have hid : (n:ℝ)*θ=(n:ℝ)*chebMid n i-(n:ℝ)*s:=by dsimp [s]; ring
    rw [hid,Real.cos_sub,chebMid_cos_zero hn,zero_mul,zero_add,abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (abs_sin_nat_mul_le n s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  by_cases hzero : 1-Real.cos s=0
  · simp [s,tailCot,hzero]
  · have hpos : 0<1-Real.cos s:=lt_of_le_of_ne (sub_nonneg.mpr (Real.cos_le_one s)) (Ne.symm (show 1-Real.cos s≠0 from hzero))
    rw [abs_mul]
    change |Real.cos ((n:ℝ)*θ)| *|tailCot s|≤_
    apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
    unfold tailCot
    rw [abs_div,abs_of_pos hpos]
    have he : |Real.sin s|^2=(1-Real.cos s)*(1+Real.cos s) := by rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq s]
    calc
      _=(n:ℝ)*(|Real.sin s|^2/(1-Real.cos s)) := by ring
      _=(n:ℝ)*(1+Real.cos s) := by rw [he]; field_simp [hzero]
      _≤_:=by nlinarith [mul_nonneg (by positivity : 0≤(n:ℝ)) (sub_nonneg.mpr (Real.cos_le_one s))]

end Erdos1968Tail
