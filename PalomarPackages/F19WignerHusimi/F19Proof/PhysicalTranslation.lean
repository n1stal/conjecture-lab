module
public import F19Proof.TensorGaussian
public import Mathlib.MeasureTheory.Group.Integral
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ENNReal ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

instance phasePairVolumeInvariant : (volume : Measure (ℝ×ℝ)).IsAddRightInvariant := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  infer_instance

def waveTranslate {m:ℕ}(u:Pos m)(f:Wave m):Wave m:=fun y=>f (y-u)
def phaseShift {m:ℕ}(u:Pos m):Phase m:=phaseOf u 0
def center {m:ℕ}(u v:Pos m):Pos m:=(1/2:ℝ) • (u+v)
def halfDiff {m:ℕ}(u v:Pos m):Pos m:=(1/2:ℝ) • (u-v)
def oscillation {m:ℕ}(p u:Pos m):ℂ:=Complex.exp (Complex.I*(realDot p u:ℂ))

theorem realDot_add {m:ℕ}(p u v:Pos m):
    realDot p (u+v)=realDot p u+realDot p v:=by
  unfold realDot; simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem realDot_sub {m:ℕ}(p u v:Pos m):
    realDot p (u-v)=realDot p u-realDot p v:=by
  unfold realDot; simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem realDot_smul {m:ℕ}(p u:Pos m)(a:ℝ):
    realDot p (a • u)=a*realDot p u:=by
  unfold realDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi; simp [Pi.smul_apply,smul_eq_mul]; ring

theorem pos_phase_sub {m:ℕ}(r:Phase m)(u:Pos m):
    position (r-phaseShift u)=position r-u:=rfl
theorem mom_phase_sub {m:ℕ}(r:Phase m)(u:Pos m):
    momentum (r-phaseShift u)=momentum r:=by
  funext i; simp [momentum,phaseShift,phaseOf]
theorem phaseShift_continuous {m:ℕ}:Continuous (phaseShift : Pos m→Phase m):=by
  unfold phaseShift phaseOf; fun_prop

theorem oscillation_norm {m:ℕ}(p u:Pos m):‖oscillation p u‖=1:=by
  simp [oscillation,Complex.norm_exp,Complex.mul_re]

theorem cross_translate {m:ℕ}(f g:Wave m)(u v:Pos m)(r:Phase m):
    crossWigner (waveTranslate u f) (waveTranslate v g) r=
      oscillation (momentum r) (u-v)*crossWigner f g (r-phaseShift (center u v)):=by
  let h:=halfDiff u v
  let c:=center u v
  have h1 (y:Pos m):position r+(y+h)-u=position r-c+y:=by
    funext i
    simp [h,c,halfDiff,center,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h2 (y:Pos m):position r-(y+h)-v=position r-c-y:=by
    funext i
    simp [h,c,halfDiff,center,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have he (y:Pos m):
      Complex.exp (2*Complex.I*(realDot (momentum r) (y+h):ℂ))=
        oscillation (momentum r) (u-v)*
          Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ)):=by
    unfold oscillation
    rw [realDot_add,show realDot (momentum r) h=(1/2:ℝ)*realDot (momentum r) (u-v) from
      realDot_smul _ _ _]
    rw [←Complex.exp_add]
    congr 1; push_cast; ring
  unfold crossWigner waveTranslate
  rw [show (∫ y:Pos m,Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
      star (f (position r+y-u))*g (position r-y-v)) =
      ∫ y:Pos m,Complex.exp (2*Complex.I*(realDot (momentum r) (y+h):ℂ))*
       star (f (position r+(y+h)-u))*g (position r-(y+h)-v) from
        (integral_add_right_eq_self (fun y:Pos m=>Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
          star (f (position r+y-u))*g (position r-y-v)) h).symm]
  simp_rw [h1,h2,he,mom_phase_sub,pos_phase_sub]
  have he' : (∫ y:Pos m,(oscillation (momentum r) (u-v)*
      Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))) *
      star (f (position r-c+y))*g (position r-c-y)) =
      oscillation (momentum r) (u-v)*(∫ y:Pos m,
        Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (f (position r-c+y))*g (position r-c-y)):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y=>by ring
  rw [he']; ring

theorem coherent_translate_point {m:ℕ}(u:Pos m)(r:Phase m)(y:Pos m):
    coherent r (y+u)=oscillation (momentum r) ((1/2:ℝ) • u)*
        coherent (r-phaseShift u) y:=by
  unfold coherent oscillation
  rw [pos_phase_sub,mom_phase_sub]
  have h1:y+u-position r=y-(position r-u):=by
    funext i; simp [Pi.add_apply,Pi.sub_apply]; ring
  have h2:y+u-(1/2:ℝ) • position r=(1/2:ℝ) • u+
      (y-(1/2:ℝ) • (position r-u)):=by
    funext i; simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [h1,h2,realDot_add]
  push_cast
  rw [mul_add,Complex.exp_add]
  ring

theorem amp_translate {m:ℕ}(f:Wave m)(u:Pos m)(r:Phase m):
    coherentAmp (waveTranslate u f) r=
      star (oscillation (momentum r) ((1/2:ℝ) • u))*
        coherentAmp f (r-phaseShift u):=by
  unfold coherentAmp waveTranslate
  rw [show (∫ y:Pos m,star (coherent r y)*f (y-u))=
      ∫ y:Pos m,star (coherent r (y+u))*f (y+u-u) from
        (integral_add_right_eq_self (fun y:Pos m=>star (coherent r y)*f (y-u)) u).symm]
  simp_rw [add_sub_cancel_right,coherent_translate_point u r,star_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae; exact Filter.Eventually.of_forall fun y=>by ring

theorem amp_translate_abs {m:ℕ}(f:Wave m)(u:Pos m)(r:Phase m):
    ‖coherentAmp (waveTranslate u f) r‖=‖coherentAmp f (r-phaseShift u)‖:=by
  rw [amp_translate,norm_mul]
  simp [Complex.star_def,oscillation_norm]
theorem cross_translate_abs {m:ℕ}(f g:Wave m)(u v:Pos m)(r:Phase m):
    ‖crossWigner (waveTranslate u f) (waveTranslate v g) r‖=
      ‖crossWigner f g (r-phaseShift (center u v))‖:=by
  rw [cross_translate,norm_mul,oscillation_norm,one_mul]

theorem translate_coherentNorm {m:ℕ}(f:Wave m)(u:Pos m):
    coherentNorm (waveTranslate u f)=coherentNorm f:=by
  unfold coherentNorm
  simp_rw [amp_translate_abs,sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun r:Phase m=>‖coherentAmp f r‖)]
theorem translate_crossNorm {m:ℕ}(f g:Wave m)(u v:Pos m):
    crossNorm (waveTranslate u f) (waveTranslate v g)=crossNorm f g:=by
  unfold crossNorm
  simp_rw [cross_translate_abs,sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun r:Phase m=>‖crossWigner f g r‖)]

theorem cross_conj {m:ℕ}(f g:Wave m)(r:Phase m):
    star (crossWigner f g r)=crossWigner g f r:=by
  let C:ℂ:=((Real.pi:ℂ)^m)⁻¹
  let K (y:Pos m):ℂ:=Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))
  have hp:star C=C:=by
    unfold C; simp [Complex.star_def,map_inv₀,map_pow]
  have hd (y:Pos m):realDot (momentum r) (-y)= -realDot (momentum r) y:=by
    unfold realDot
    simp [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have hk (y:Pos m):star (K y)=K (-y):=by
    unfold K
    rw [Complex.star_def,←Complex.exp_conj,hd]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,
      show (starRingEnd ℂ) (2:ℂ)=2 from star_ofNat 2]
    congr 1; push_cast; ring
  change star (C*∫ y:Pos m,K y*star (f (position r+y))*g (position r-y)) =
    C*∫ y:Pos m,K y*star (g (position r+y))*f (position r-y)
  rw [star_mul,hp,mul_comm]
  have hi : star (∫ y:Pos m,K y*star (f (position r+y))*g (position r-y)) =
      ∫ y:Pos m, star (K y*star (f (position r+y))*g (position r-y)) := by
    exact (integral_conj).symm
  rw [hi]
  congr 1
  calc
    _ = ∫ y:Pos m,(K (-y)*star (g (position r+(-y)))*f (position r-(-y))) :=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y=>by
        simp only [star_mul,star_star,hk,sub_neg_eq_add,←sub_eq_add_neg]
        ring
    _ = _ := integral_neg_eq_self (fun y:Pos m=>K y*star (g (position r+y))*f (position r-y)) volume

theorem cross_self_real {m:ℕ}(f:Wave m)(r:Phase m):(crossWigner f f r).im=0:=by
  have he:=congrArg Complex.im (cross_conj f f r)
  simp [Complex.star_def] at he; linarith

end
end F19
