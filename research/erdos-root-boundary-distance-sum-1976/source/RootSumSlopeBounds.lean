module
public import RootSumHyperbolic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Set

/-- The log-sinh correction, its first and second derivatives on the positive line. -/
def hypG (x : ℝ) : ℝ := log (sinh x) - log x
def hypSlope (x : ℝ) : ℝ := cosh x/sinh x - x⁻¹
def hypCurv (x : ℝ) : ℝ := 1/x^2 - 1/(sinh x)^2

theorem hasDerivAt_hypG {x : ℝ} (hx : 0 < x) :
    HasDerivAt hypG (hypSlope x) x := by
  have h := ((Real.hasDerivAt_sinh x).log (Real.sinh_pos_iff.mpr hx).ne').sub
    (Real.hasDerivAt_log hx.ne')
  convert h using 1 <;> first | rfl | (funext y; simp only [hypG,Pi.sub_apply])

theorem hasDerivAt_hypSlope {x : ℝ} (hx : 0 < x) :
    HasDerivAt hypSlope (hypCurv x) x := by
  have hs : sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have h := ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs).sub
    (hasDerivAt_inv hx.ne')
  convert h using 1 <;> try rfl
  unfold hypCurv
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have he : sinh x*sinh x-cosh x*cosh x = -1 := by nlinarith
  rw [he]
  ring

private def h0 (x : ℝ) := x*cosh x-sinh x
private def j0 (x : ℝ) := (1+x^2/3)*sinh x-x*cosh x
private def l0 (x : ℝ) := x*(3+2*(sinh x)^2)-3*sinh x*cosh x
private def k0 (x : ℝ) := x^2-(1-x^2/3)*(sinh x)^2

private theorem h0_deriv (x : ℝ) : HasDerivAt h0 (x*sinh x) x := by
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
    (Real.hasDerivAt_sinh x)
  convert h using 1
  all_goals
    first
    | rfl
    | (funext y; simp [h0,id])
    | (simp only [h0,Pi.sub_apply,Pi.mul_apply,id_eq] <;> ring)

private theorem h0_pos {x : ℝ} (hx : 0 < x) : 0 < h0 x := by
  have hc : Continuous h0 := (show Differentiable ℝ h0 from
    fun t => (h0_deriv t).differentiableAt).continuous
  have hm : StrictMonoOn h0 (Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(h0_deriv t).deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h := hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx.le) hx
  simpa [h0] using h

private theorem h0_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ h0 x := by
  rcases hx.eq_or_lt with he|he
  · simp [h0,← he]
  · exact (h0_pos he).le

private theorem from_zero_nonneg (f f' : ℝ→ℝ)
    (hder : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0<x → 0≤f' x) (hzero : f 0=0) {x : ℝ} (hx : 0≤x) :
    0 ≤ f x := by
  have hd : Differentiable ℝ f := fun t => (hder t).differentiableAt
  have hm : MonotoneOn f (Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
      hd.differentiableOn
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(hder t).deriv]
    exact hpos t ht
  simpa [hzero] using hm (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hx) hx

private theorem j0_deriv (x : ℝ) : HasDerivAt j0 (x/3*h0 x) x := by
  have hA := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_pow 2 x).div_const 3)).mul
    (Real.hasDerivAt_sinh x)
  have hB := (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
  convert hA.sub hB using 1
  all_goals
    first
    | rfl
    | (funext y; simp [j0,h0,id])
    | (simp only [j0,h0,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,id_eq] <;> ring)

private theorem j0_nonneg {x : ℝ} (hx : 0≤x) : 0≤j0 x :=
  from_zero_nonneg j0 (fun t=>t/3*h0 t) j0_deriv
    (fun t ht => mul_nonneg (by positivity) (h0_nonneg ht.le)) (by simp [j0]) hx

private theorem l0_deriv (x : ℝ) : HasDerivAt l0 (4*sinh x*h0 x) x := by
  have hA := (hasDerivAt_id x).mul
    ((hasDerivAt_const x (3:ℝ)).add (((Real.hasDerivAt_sinh x).pow 2).const_mul 2))
  have hB := ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).const_mul (3:ℝ)
  convert hA.sub hB using 1
  all_goals
    first
    | rfl
    | (funext y; simp only [l0,h0,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,id_eq] <;> ring)
    | (simp only [l0,h0,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,id_eq] <;>
       norm_num <;> nlinarith [Real.cosh_sq_sub_sinh_sq x])

private theorem l0_nonneg {x : ℝ} (hx : 0≤x) : 0≤l0 x :=
  from_zero_nonneg l0 (fun t=>4*sinh t*h0 t) l0_deriv
    (fun t ht => mul_nonneg (by have := Real.sinh_pos_iff.mpr ht; positivity)
      (h0_nonneg ht.le)) (by simp [l0]) hx

private theorem k0_deriv (x : ℝ) :
    HasDerivAt k0 (2/3*(l0 x+x*sinh x*h0 x)) x := by
  have hA := hasDerivAt_pow 2 x
  have hB := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 3)).mul
    ((Real.hasDerivAt_sinh x).pow 2)
  convert hA.sub hB using 1
  all_goals
    first
    | rfl
    | (funext y; simp [k0,l0,h0,id])
    | (simp only [k0,l0,h0,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,id_eq] <;> ring)

private theorem k0_nonneg {x : ℝ} (hx : 0≤x) : 0≤k0 x :=
  from_zero_nonneg k0 (fun t=>2/3*(l0 t+t*sinh t*h0 t)) k0_deriv
    (fun t ht => by
      have h1 := l0_nonneg ht.le
      have h2 := h0_nonneg ht.le
      have h3 := (Real.sinh_pos_iff.mpr ht).le
      positivity) (by simp [k0]) hx

/-- Sharp elementary slope bounds, proved using derivatives of explicit
hyperbolic expressions, with no limiting power-series assumption. -/
theorem hypSlope_bounds {x : ℝ} (hx : 0<x) :
    0 < hypSlope x ∧ hypSlope x ≤ x/3 := by
  have hs := Real.sinh_pos_iff.mpr hx
  have he : hypSlope x = h0 x/(sinh x*x) := by
    unfold hypSlope h0
    field_simp [hs.ne',hx.ne'] <;> ring
  rw [he]
  refine ⟨div_pos (h0_pos hx) (mul_pos hs hx),?_⟩
  apply (div_le_iff₀ (mul_pos hs hx)).mpr
  have hj := j0_nonneg hx.le
  unfold j0 at hj
  unfold h0
  nlinarith

theorem hypCurv_bounds {x : ℝ} (hx : 0<x) :
    0≤hypCurv x ∧ hypCurv x≤1/3 := by
  have hs := Real.sinh_pos_iff.mpr hx
  have hxs : x≤sinh x := Real.self_le_sinh_iff.mpr hx.le
  have he : hypCurv x = ((sinh x)^2-x^2)/(x^2*(sinh x)^2) := by
    unfold hypCurv
    field_simp [hs.ne',hx.ne'] <;> ring
  have hd : 0<x^2*(sinh x)^2 := by positivity
  rw [he]
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxs 2)) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  have hk := k0_nonneg hx.le
  unfold k0 at hk
  nlinarith

theorem hypSlope_mono : MonotoneOn hypSlope (Ioi (0:ℝ)) := by
  have hd : DifferentiableOn ℝ hypSlope (Ioi (0:ℝ)) :=
    fun x hx => (hasDerivAt_hypSlope hx).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuousOn
  · rwa [interior_Ioi]
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_hypSlope hx).deriv]
    exact (hypCurv_bounds hx).1

/-- The estimate coth(x) ≤ 1+1/x on the positive line. -/
theorem coth_le_one_add_inv {x : ℝ} (hx : 0<x) :
    cosh x/sinh x ≤ 1+x⁻¹ := by
  have hs := Real.sinh_pos_iff.mpr hx
  have he : sinh x = exp (-x)*(exp (2*x)-1)/2 := by
    have h := Real.exp_add (-x) (2*x)
    rw [show -x+2*x=x by ring] at h
    rw [Real.sinh_eq]
    rw [mul_sub,←h]
    ring
  have hE := Real.add_one_le_exp (2*x)
  have hle : x*exp (-x) ≤ sinh x := by
    rw [he]
    have := mul_le_mul_of_nonneg_left (show 2*x≤exp (2*x)-1 by linarith)
      (Real.exp_pos (-x)).le
    linarith
  apply (div_le_iff₀ hs).mpr
  have hmain : cosh x = sinh x+exp (-x) := by
    have h := Real.cosh_sub_sinh (x:=x)
    linarith
  rw [hmain]
  have hdiv : exp (-x)≤sinh x/x := (le_div_iff₀ hx).mpr (by simpa [mul_comm] using hle)
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (by simpa [div_eq_mul_inv,mul_comm] using hdiv)

end Erdos1976RootSum
