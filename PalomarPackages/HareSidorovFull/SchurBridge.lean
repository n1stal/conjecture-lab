module

public import PisotDefs
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Polynomial Set Metric
namespace SchurPisot

noncomputable def DiskSchur (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1

private lemma mobius_den_nz {p : ℝ} (hp : |p| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1-(p:ℂ)*w) ≠ 0 := by
  intro H
  have h := congrArg norm (sub_eq_zero.mp H)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  nlinarith [abs_nonneg p, norm_nonneg w, mul_le_mul_of_nonneg_left hw (abs_nonneg p)]

private lemma mobius_norm_le {p : ℝ} (hp : |p| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(w-(p:ℂ))/(1-(p:ℂ)*w)‖ ≤ 1 := by
  have hd : 0 < ‖(1-(p:ℂ)*w)‖ := norm_pos_iff.mpr (mobius_den_nz hp hw)
  rw [norm_div, div_le_one hd]
  have h := Complex.sq_norm_sub_sq_re w
  have H : ‖w‖^2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hp2 : p^2 ≤ 1 := by
    rw [abs_lt] at hp
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1+p) (by linarith : 0 ≤ 1-p)]
  have E : ‖1-(p:ℂ)*w‖^2 - ‖w-(p:ℂ)‖^2 = (1-p^2)*(1-‖w‖^2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg (w.re), sq_nonneg (w.im)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr H),
    norm_nonneg (w-(p:ℂ)), norm_nonneg (1-(p:ℂ)*w)]

noncomputable def normalize (f : ℂ → ℂ) (p : ℝ) : ℂ → ℂ :=
  dslope (fun w : ℂ => (f w-(p:ℂ))/(1-(p:ℂ)*f w)) 0

theorem normalize_schur {f : ℂ → ℂ} {p : ℝ} (hf : DiskSchur f)
    (h0 : f 0 = p) (hp : |p| < 1) : DiskSchur (normalize f p) := by
  let g : ℂ → ℂ := fun w => (f w-(p:ℂ))/(1-(p:ℂ)*f w)
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    apply (hf.1.sub_const _).div ((differentiableOn_const (c := (1:ℂ))).sub (hf.1.const_mul _))
    intro z hz
    exact mobius_den_nz hp (hf.2 _ (mem_ball_zero_iff.mp hz))
  have hm : MapsTo g (ball 0 1) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.mpr (mobius_norm_le hp (hf.2 _ (mem_ball_zero_iff.mp hz)))
  have gz : g 0 = 0 := by simp [g,h0]
  refine ⟨(Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1)))).mpr hg, ?_⟩
  intro z hz
  have H := Complex.norm_dslope_le_div_of_mapsTo_ball hg
    (show MapsTo g (ball 0 1) (closedBall (g 0) 1) by rwa [gz]) (mem_ball_zero_iff.mpr hz)
  simpa [normalize,g] using H

theorem normalize_formula {f : ℂ → ℂ} {p : ℝ} {z : ℂ}
    (h0 : f 0 = p) (hz : z ≠ 0) :
    normalize f p z = (f z-(p:ℂ))/(z*(1-(p:ℂ)*f z)) := by
  simp [normalize, dslope_of_ne _ hz, slope_def_module,h0]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The rational Schur transform is represented by explicitly dividing its numerator by X. -/
theorem normalize_rat_zero {A B : ℂ[X]} {p : ℝ}
    (hA : A.coeff 0 = (p:ℂ) * B.coeff 0) (hB : B.coeff 0 ≠ 0)
    (hp : |p| < 1)  :
    normalize (fun w => A.eval w / B.eval w) p 0 =
      (A.coeff 1-(p:ℂ)*B.coeff 1) / (B.coeff 0-(p:ℂ)*A.coeff 0) := by

  have hAe : A.eval 0 = (p:ℂ)*B.eval 0 := by simp only [← coeff_zero_eq_eval_zero]; exact hA
  have hBe : B.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero]; exact hB
  have hpC : (1:ℂ) - (p:ℂ)^2 ≠ 0 := by
    have hpr : p^2 < 1 := by rw [abs_lt] at hp; nlinarith
    intro he
    have H := congrArg Complex.re he
    simp [pow_two, Complex.mul_re] at H
    nlinarith
  have hfrac : A.eval 0 / B.eval 0 = (p:ℂ) := by rw [hAe]; field_simp
  rw [normalize,dslope_same]
  change deriv (fun w => (A.eval w / B.eval w-(p:ℂ))/(1-(p:ℂ)*(A.eval w / B.eval w))) 0 = _
  have hdF := (A.hasDerivAt (x := (0:ℂ))).div (B.hasDerivAt (x := (0:ℂ))) hBe
  have hden : 1-(p:ℂ)*(A.eval 0 / B.eval 0) ≠ 0 := by rw [hfrac,←pow_two]; exact hpC
  have hd := (hdF.sub_const (p:ℂ)).div ((hasDerivAt_const (x := (0:ℂ)) (c := (1:ℂ))).sub
    (hdF.const_mul (p:ℂ))) hden
  have hd' := hd.deriv
  simp only [Pi.div_apply,Pi.sub_apply] at hd'
  change deriv ((fun x => A.eval x / B.eval x - (p:ℂ)) / ((fun _ => (1:ℂ)) - fun y => (p:ℂ)*(A.eval y/B.eval y))) 0 = _
  rw [hd']
  simp only [hfrac,sub_self,zero_mul,sub_zero,zero_sub,←pow_two]
  have H : A.derivative.eval 0 = A.coeff 1 := by rw [← coeff_zero_eq_eval_zero,coeff_derivative]; norm_num
  have J : B.derivative.eval 0 = B.coeff 1 := by rw [← coeff_zero_eq_eval_zero,coeff_derivative]; norm_num
  rw [H,J,hAe]
  simp only [← coeff_zero_eq_eval_zero]
  rw [hA]
  field_simp


/-- Rational representation of the Schur transform on the disk (including zero). -/
theorem normalize_rat {A B : ℂ[X]} {p : ℝ}
    (hA : A.coeff 0 = (p:ℂ) * B.coeff 0)
    (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0)
    (hsch : DiskSchur (fun w => A.eval w / B.eval w)) (hp : |p| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    normalize (fun w => A.eval w / B.eval w) p z =
      (A-C (p:ℂ)*B).divX.eval z / (B-C (p:ℂ)*A).eval z := by
  have hb : B.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hB 0 (by simp)
  have hF : (fun w => A.eval w / B.eval w) 0 = p := by
    simp only [← coeff_zero_eq_eval_zero,hA]
    field_simp
  by_cases z0 : z=0
  · subst z
    rw [normalize_rat_zero hA hb hp]
    simp [← coeff_zero_eq_eval_zero,coeff_divX,coeff_C_mul]
  · rw [normalize_formula hF z0]
    let D := A - C (p:ℂ)*B
    have hd0 : D.coeff 0=0 := by simp [D,hA]
    have hd : X*D.divX = D := by simpa [hd0] using X_mul_divX_add D
    have hh := congrArg (fun P : ℂ[X] => P.eval z) hd
    simp only [eval_mul,eval_X] at hh
    have hBz := hB z hz
    have hdz := mobius_den_nz hp (hsch.2 z hz)
    have hE : (B-C (p:ℂ)*A).eval z ≠ 0 := by
      simp only [eval_sub,eval_mul,eval_C]
      intro he
      apply hdz
      field_simp
      simpa using he
    change _ = D.divX.eval z / (B-C (p:ℂ)*A).eval z
    simp only [eval_sub,eval_mul,eval_C] at hE ⊢
    have eqn : z * D.divX.eval z = A.eval z - (p:ℂ)*B.eval z := by
      calc _ = D.eval z := hh
           _ = _ := by simp [D]
    calc _ = (A.eval z - (p:ℂ)*B.eval z)/(z*(B.eval z-(p:ℂ)*A.eval z)) := by
          field_simp
       _ = _ := by rw [← eqn]; field_simp



theorem normalize_rat_preserved {A B : ℂ[X]} {p : ℝ}
    (hA : A.coeff 0 = (p:ℂ) * B.coeff 0)
    (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0)
    (hsch : DiskSchur (fun w => A.eval w / B.eval w)) (hp : |p| < 1) :
    DiskSchur (fun z => (A-C (p:ℂ)*B).divX.eval z / (B-C (p:ℂ)*A).eval z) ∧
    (∀ z : ℂ, ‖z‖ < 1 → (B-C (p:ℂ)*A).eval z ≠ 0) := by
  have hb : B.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hB 0 (by simp)
  have h0 : (fun w => A.eval w / B.eval w) 0 = p := by
    simp only [← coeff_zero_eq_eval_zero,hA]
    field_simp
  have hn := normalize_schur hsch h0 hp
  have e : EqOn (fun z => (A-C (p:ℂ)*B).divX.eval z / (B-C (p:ℂ)*A).eval z)
    (normalize (fun w => A.eval w / B.eval w) p) (ball 0 1) :=
    fun z hz => (normalize_rat hA hB hsch hp (mem_ball_zero_iff.mp hz)).symm
  refine ⟨⟨hn.1.congr e, fun z hz => ?_⟩, ?_⟩
  · rw [e (mem_ball_zero_iff.mpr hz)]; exact hn.2 z hz
  · intro z hz
    have hBz := hB z hz
    have hdz := mobius_den_nz hp (hsch.2 z hz)
    simp only [eval_sub,eval_mul,eval_C]
    intro he
    apply hdz
    field_simp
    simpa using he

theorem schur_eq_const {f : ℂ → ℂ} (h : DiskSchur f) (h0 : ‖f 0‖ = 1)
    {z : ℂ} (hz : ‖z‖ < 1) : f z = f 0 := by
  apply Complex.eq_const_of_exists_max h.1 (mem_ball_self (by norm_num : (0:ℝ)<1)) ?_
    (mem_ball_zero_iff.mpr hz)
  apply isMaxOn_iff.mpr
  intro w hw
  simpa [Function.comp,h0] using h.2 w (mem_ball_zero_iff.mp hw)

/-- The inverse Schur transform at nonzero points; useful for real interpolation. -/
theorem inverse_normalize {f : ℂ → ℂ} {p : ℝ} (hf : DiskSchur f)
    (h0 : f 0 = p) (hp : |p| < 1) {z : ℂ} (hnz : z ≠ 0) (hz : ‖z‖ < 1) :
    f z = ((p:ℂ)+z*normalize f p z)/(1+(p:ℂ)*z*normalize f p z) := by
  have hden : 1-(p:ℂ)*f z ≠ 0 := mobius_den_nz hp (hf.2 z hz)
  have H := normalize_formula h0 hnz
  have E : 1 + (p:ℂ)*z*normalize f p z ≠ 0 := by
    intro he
    have h := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_one] at h
    have hN := (normalize_schur hf h0 hp).2 z hz
    have ha : |p| * ‖z‖ < 1 := by nlinarith [abs_nonneg p,norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (abs_nonneg p) (norm_nonneg z))]
  have rel : z * normalize f p z * (1-(p:ℂ)*f z) = f z-(p:ℂ) := by
    rw [H]
    field_simp
    have nz : 1-f z*(p:ℂ) ≠ 0 := by simpa [mul_comm] using hden
    exact mul_div_cancel_right₀ _ nz
  apply (eq_div_iff E).mpr
  linear_combination -rel

end SchurPisot

#print axioms SchurPisot.normalize_schur
