module
public import BernoulliOdd
@[expose] public section
open Polynomial Set
namespace FMPOrderRoots

theorem eval_deriv2 (p : ℝ[X]) (x : ℝ) :
    (deriv^[2] (fun y => p.eval y)) x = p.derivative.derivative.eval x := by
  rw [Function.iterate_succ_apply',Function.iterate_one]
  have h : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := funext (fun x => p.deriv)
  rw [h,p.derivative.deriv]

theorem concave_nonneg_endpoints (p : ℝ[X])
    (h0 : 0≤p.eval 0) (h1 : 0≤p.eval (1/2))
    (h2 : ∀ x∈Ioo (0:ℝ) (1/2), p.derivative.derivative.eval x≤0) :
    ∀ x∈Icc (0:ℝ) (1/2), 0≤p.eval x := by
  have hc : ConcaveOn ℝ (Icc (0:ℝ) (1/2)) (fun x=>p.eval x) := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) p.differentiable.continuous.continuousOn p.differentiable.differentiableOn
    · apply Differentiable.differentiableOn
      have h : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := funext (fun x => p.deriv)
      rw [h]
      exact p.derivative.differentiable
    · intro x hx
      rw [interior_Icc] at hx
      simpa [eval_deriv2] using h2 x hx
  intro x hx
  obtain ⟨_,hconc⟩:=hc
  have h:=hconc (show (0:ℝ)∈Icc 0 (1/2) by norm_num)
    (show (1/2:ℝ)∈Icc 0 (1/2) by norm_num)
    (a:=(1-2*x:ℝ)) (b:=(2*x:ℝ)) (by linarith [hx.2]) (by linarith [hx.1]) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-2*x)*0+(2*x)*(1/2)=x by ring] at h
  have hnon : 0≤(1-2*x)*p.eval 0+2*x*p.eval (1/2) :=
    add_nonneg (mul_nonneg (by linarith [hx.2]) h0) (mul_nonneg (by linarith [hx.1]) h1)
  exact hnon.trans h

noncomputable def Q : ℝ[X] := C (1/2)*X-X^2
noncomputable def G : ℝ[X] := C (1/96)*X-C (1/12)*X^3+C (1/12)*X^4

theorem G_deriv2 : G.derivative.derivative=-Q := by
  unfold G Q
  rw [derivative_add,derivative_sub,derivative_C_mul_X,
      derivative_C_mul_X_pow,derivative_C_mul_X_pow,
      derivative_add,derivative_sub,derivative_C,
      derivative_C_mul_X_pow,derivative_C_mul_X_pow]
  norm_num
  ring

theorem Q_eval (x : ℝ) : Q.eval x=x*(1/2-x) := by simp [Q]; ring
theorem G_eval (x : ℝ) : G.eval x=(1/12)*(x*(1/2-x))*(1/4+x/2-x^2) := by
  simp only [G,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem G_lower (x : ℝ) (hx : x∈Icc (0:ℝ) (1/2)) : Q.eval x/48 ≤ G.eval x := by
  rw [Q_eval,G_eval]
  have h : 0≤x*(1/2-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hquad : 0≤x/2-x^2 := by nlinarith
  nlinarith [mul_nonneg h hquad]

theorem F_lower (n : ℕ) (x : ℝ) (hx:x∈Icc (0:ℝ) (1/2)) :
    (2/(48:ℝ)^n)*Q.eval x≤(F n).eval x := by
  induction n generalizing x with
  | zero =>
    simp [F,Q_eval]
    have hp := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.2)
    nlinarith
  | succ n ih =>
    let c : ℝ:=2/(48:ℝ)^n
    have hc : 0≤c := by positivity
    let p:=F (n+1)-C c*G
    have h0 : 0≤p.eval 0 := by simp [p,G_eval]
    have h1 : 0≤p.eval (1/2) := by
      simp only [p,eval_sub,eval_mul,eval_C,F_eval_half,G_eval]
      ring_nf
      exact le_rfl
    have h2 (z : ℝ) (hz : z∈Ioo (0:ℝ) (1/2)) : p.derivative.derivative.eval z≤0 := by
      dsimp [p]
      rw [derivative_sub,derivative_sub,derivative_C_mul,derivative_C_mul,
        F_succ_derivative2,G_deriv2]
      simp only [eval_sub,eval_neg,eval_mul,eval_C]
      have hh := ih z ⟨hz.1.le,hz.2.le⟩
      dsimp [c] at *
      linarith
    have hp := concave_nonneg_endpoints p h0 h1 h2 x hx
    simp only [p,eval_sub,eval_mul,eval_C] at hp
    have hG := mul_le_mul_of_nonneg_left (G_lower x hx) hc
    have hcoef : (2/(48:ℝ)^(n+1))*Q.eval x=c*(Q.eval x/48) := by
      dsimp [c]
      rw [pow_succ]; ring
    rw [hcoef]
    linarith

theorem F_positive (n : ℕ) {x : ℝ} (hx:x∈Ioo (0:ℝ) (1/2)) : 0<(F n).eval x := by
  have h:=F_lower n x ⟨hx.1.le,hx.2.le⟩
  rw [Q_eval] at h
  exact lt_of_lt_of_le (mul_pos (by positivity) (mul_pos hx.1 (sub_pos.mpr hx.2))) h

theorem F_nonpos_after_half (n : ℕ) {x : ℝ} (hx:x∈Icc (1/2:ℝ) 1) :
    (F n).eval x≤0 := by
  have h:=F_lower n (1-x) (show 1-x∈Icc (0:ℝ) (1/2) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  rw [Q_eval,F_symm_eval] at h
  have hz : 0≤(2/(48:ℝ)^n)*(1-x)*(1/2-(1-x)) := by
    have : 0≤1-x := by linarith [hx.2]
    have : 0≤1/2-(1-x) := by linarith [hx.1]
    positivity
  nlinarith

end FMPOrderRoots
