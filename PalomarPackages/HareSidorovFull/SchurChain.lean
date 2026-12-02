module

public import SchurPrefix

@[expose] public section
set_option maxHeartbeats 1000000
open Polynomial
namespace SchurPisot

structure RatDisk (A B : ℂ[X]) : Prop where
  schur : DiskSchur (fun z => A.eval z / B.eval z)
  den : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0
  areal : ∀ n, star (A.coeff n) = A.coeff n
  breal : ∀ n, star (B.coeff n) = B.coeff n

theorem RatDisk.next {A B : ℂ[X]} (h : RatDisk A B) (p : ℝ)
    (hp : |p|<1) (h0 : A.coeff 0 = (p:ℂ)*B.coeff 0) :
    RatDisk (stepA A B (p:ℂ)) (stepB A B (p:ℂ)) := by
  obtain ⟨hs,hden⟩ := normalize_rat_preserved h0 h.den h.schur hp
  exact ⟨hs,hden,coeff_real_stepA p h.areal h.breal,coeff_real_stepB p h.areal h.breal⟩

noncomputable def rval (A B : ℂ[X]) (t : ℝ) : ℝ := (A.eval (t:ℂ)/B.eval (t:ℂ)).re

theorem RatDisk.rval_cast {A B : ℂ[X]} (h : RatDisk A B) (t : ℝ) :
    ((rval A B t:ℝ):ℂ) = A.eval (t:ℂ)/B.eval (t:ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  change star (A.eval (t:ℂ)/B.eval (t:ℂ))=A.eval (t:ℂ)/B.eval (t:ℂ)
  change (starRingEnd ℂ) (A.eval (t:ℂ)/B.eval (t:ℂ)) = _
  rw [map_div₀]
  exact congrArg₂ (· / ·) (coeff_real_eval h.areal t) (coeff_real_eval h.breal t)

theorem RatDisk.rval_bound {A B : ℂ[X]} (h : RatDisk A B) {t : ℝ} (ht : |t|<1) :
    |rval A B t|≤1 := by
  have H := h.schur.2 (t:ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  change ‖A.eval (t:ℂ)/B.eval (t:ℂ)‖ ≤ 1 at H
  rwa [← h.rval_cast t, Complex.norm_real, Real.norm_eq_abs] at H

theorem RatDisk.rval_zero {A B : ℂ[X]} (h : RatDisk A B) {p : ℝ}
    (h0 : A.coeff 0 = (p:ℂ)*B.coeff 0) :
    rval A B 0 = p := by
  have hb := h.den 0 (by simp)
  simp only [rval,Complex.ofReal_zero,← coeff_zero_eq_eval_zero] at *
  rw [h0]
  rw [mul_div_cancel_right₀ _ hb,Complex.ofReal_re]

theorem RatDisk.recurrence {A B : ℂ[X]} (h : RatDisk A B) {p : ℝ}
    (hp : |p|<1) (h0 : A.coeff 0 = (p:ℂ)*B.coeff 0)
    {t : ℝ} (ht : |t|<1) (ht0 : t≠0) :
    rval A B t =
      (p+t*rval (stepA A B (p:ℂ)) (stepB A B (p:ℂ)) t) /
      (1+p*t*rval (stepA A B (p:ℂ)) (stepB A B (p:ℂ)) t) := by
  have hz : ‖(t:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hz0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht0
  have hp0 : (fun z => A.eval z / B.eval z) 0 = (p:ℂ) := by
    change A.eval 0/B.eval 0 = (p:ℂ)
    rw [← Complex.ofReal_zero,← h.rval_cast 0,h.rval_zero h0]
  have he := inverse_normalize h.schur hp0 hp hz0 hz
  have heN := normalize_rat h0 h.den h.schur hp hz
  change normalize (fun w => A.eval w/B.eval w) p (t:ℂ) =
    (stepA A B (p:ℂ)).eval (t:ℂ)/(stepB A B (p:ℂ)).eval (t:ℂ) at heN
  rw [heN] at he
  have hnext := h.next p hp h0
  change A.eval (t:ℂ)/B.eval (t:ℂ) = _ at he
  rw [← h.rval_cast t, ← hnext.rval_cast t] at he
  exact_mod_cast he

theorem RatDisk.param_bound {A B : ℂ[X]} (h : RatDisk A B) {p : ℝ}
    (h0 : A.coeff 0 = (p:ℂ)*B.coeff 0) : |p|≤1 := by
  simpa [h.rval_zero h0] using h.rval_bound (t:=0) (by norm_num)

theorem RatDisk.lastValue {A B : ℂ[X]} (h : RatDisk A B) {p : ℝ}
    (h0 : A.coeff 0 = (p:ℂ)*B.coeff 0) {t : ℝ} (ht : |t|<1) (ht0 : t≠0) :
    ∃ r : ℝ, |r|≤1 ∧ rval A B t=(p+t*r)/(1+p*t*r) := by
  have hpb := h.param_bound h0
  by_cases hp : |p|<1
  · exact ⟨_,(h.next p hp h0).rval_bound ht,h.recurrence hp h0 ht ht0⟩
  · have heq : |p|=1 := le_antisymm hpb (le_of_not_gt hp)
    refine ⟨0,by norm_num,?_⟩
    have hP : (fun z => A.eval z / B.eval z) 0 = (p:ℂ) := by
      change A.eval 0/B.eval 0 = (p:ℂ)
      rw [← Complex.ofReal_zero,← h.rval_cast 0,h.rval_zero h0]
    have ht' : ‖(t:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
    have H := schur_eq_const h.schur (by simpa [hP,Complex.norm_real,Real.norm_eq_abs] using heq) ht'
    have hpval : rval A B t=p := by
      apply Complex.ofReal_inj.mp
      rw [h.rval_cast t]
      exact H.trans hP
    simpa using hpval

end SchurPisot
