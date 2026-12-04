module
public import F19Proof.Gaussian2D

@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

theorem fourthRoot_nonneg (x:ℝ):0≤fourthRoot x:=Real.sqrt_nonneg _
theorem fourthRoot_sq (x:ℝ):fourthRoot x^2=Real.sqrt x:=
  Real.sq_sqrt (Real.sqrt_nonneg _)
theorem fourthRoot_pow4 (x:ℝ) (hx:0≤x):fourthRoot x^4=x:=by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,fourthRoot_sq,Real.sq_sqrt hx]
theorem fourthRoot_pos {x:ℝ}(hx:0<x):0<fourthRoot x:=by
  unfold fourthRoot; positivity
theorem norm_half_cpow (z:ℂ):‖z^(1/2:ℂ)‖=Real.sqrt ‖z‖ := by
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,←Real.sqrt_eq_rpow]

theorem meanZ_ne (z w:ℂ)(hz:0<z.re)(hw:0<w.re):meanZ z w≠0 := by
  intro he
  have h:=meanZ_pos z w hz hw
  rw [he,Complex.zero_re] at h
  exact (lt_irrefl _ h)
theorem meanZ_D_pos (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    0<Complex.normSq (meanZ z w):=Complex.normSq_pos.mpr (meanZ_ne z w hz hw)

theorem h11_re_eq (z w:ℂ)(hz:0<z.re)(hw:0<w.re):(h11 z w).re=p11 z w:=by
  have hd:=(meanZ_D_pos z w hz hw).ne'
  unfold h11 p11
  rw [Complex.div_re]
  field_simp [hd]
  simp [meanZ,Complex.star_def,Complex.normSq_apply,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  <;> ring

theorem h12_re_eq (z w:ℂ)(hz:0<z.re)(hw:0<w.re):(h12 z w).re=p12 z w:=by
  have hd:=(meanZ_D_pos z w hz hw).ne'
  unfold h12 p12
  have hmul:Complex.normSq (2*meanZ z w)=4*Complex.normSq (meanZ z w):=by
    rw [Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  rw [Complex.div_re,hmul]
  field_simp [hd]
  simp [meanZ,Complex.star_def,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  <;> ring

theorem h22_re_eq (z w:ℂ):(h22 z w).re=p22 z w:=by
  simp [h22,p22,Complex.inv_re]

theorem crossExponent_re (z w:ℂ)(hz:0<z.re)(hw:0<w.re)(x p:ℝ):
    (crossExponent z w x p).re=p11 z w*x^2+2*p12 z w*x*p+p22 z w*p^2:=by
  rw [crossExponent_split z w hz hw]
  simp [Complex.add_re,Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow,
    h11_re_eq z w hz hw,h12_re_eq z w hz hw,h22_re_eq]
  <;> ring

def crossCoeff (z w:ℂ):ℝ :=
    Real.pi⁻¹*(chirpAmp z*chirpAmp w)*Real.sqrt (Real.pi/‖meanZ z w‖)

theorem crossCoeff_pos (z w:ℂ)(hz:0<z.re)(hw:0<w.re):0<crossCoeff z w:=by
  unfold crossCoeff
  have h1:=chirpAmp_pos z hz
  have h2:=chirpAmp_pos w hw
  have h3:=norm_pos_iff.mpr (meanZ_ne z w hz hw)
  positivity

theorem cross_norm_point (z w:ℂ)(hz:0<z.re)(hw:0<w.re)(x p:ℝ):
    ‖oneCross (chirp z) (chirp w) x p‖ =
      crossCoeff z w * gauss2 (p11 z w) (p12 z w) (p22 z w) (x,p) :=by
  rw [oneCross_chirp z w hz hw]
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (mul_nonneg (chirpAmp_nonneg z) (chirpAmp_nonneg w)),
    norm_half_cpow,norm_div,Complex.norm_exp,Complex.neg_re,crossExponent_re z w hz hw]
  rfl

theorem p22_pos (z w:ℂ)(hz:0<z.re)(hw:0<w.re):0<p22 z w:=
  div_pos (meanZ_pos z w hz hw) (meanZ_D_pos z w hz hw)

theorem cross_gauss_det_pos (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    0<gaussDet (p11 z w) (p12 z w) (p22 z w):=by
  unfold gaussDet
  rw [precision_det z w hz hw]
  exact div_pos (mul_pos hz hw) (meanZ_D_pos z w hz hw)

theorem oneCross_abs_integrable (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    Integrable (fun r:ℝ×ℝ=>‖oneCross (chirp z) (chirp w) r.1 r.2‖) :=by
  simp_rw [cross_norm_point z w hz hw]
  exact (gauss2_integrable _ _ _ (p22_pos z w hz hw) (cross_gauss_det_pos z w hz hw)).const_mul _

def oneCrossNorm (z w:ℂ):ℝ:=∫ r:ℝ×ℝ,‖oneCross (chirp z) (chirp w) r.1 r.2‖

theorem oneCrossNorm_eval (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    oneCrossNorm z w=crossCoeff z w*(Real.pi/Real.sqrt (gaussDet (p11 z w) (p12 z w) (p22 z w))):=by
  unfold oneCrossNorm
  simp_rw [cross_norm_point z w hz hw,integral_const_mul]
  rw [gauss2_integral _ _ _ (p22_pos z w hz hw) (cross_gauss_det_pos z w hz hw)]

theorem crossCoeff_pow4 (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    crossCoeff z w^4=z.re*w.re/(Real.pi^4*Complex.normSq (meanZ z w)):=by
  have hd:=meanZ_D_pos z w hz hw
  have hn:=norm_pos_iff.mpr (meanZ_ne z w hz hw)
  unfold crossCoeff chirpAmp
  rw [mul_pow,mul_pow,mul_pow,inv_pow,
    fourthRoot_pow4 _ (div_pos hz Real.pi_pos).le,
    fourthRoot_pow4 _ (div_pos hw Real.pi_pos).le]
  rw [show Real.sqrt (Real.pi/‖meanZ z w‖)^4 =
      (Real.pi/‖meanZ z w‖)^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (div_pos Real.pi_pos hn).le]]
  rw [div_pow,Complex.sq_norm]
  field_simp [Real.pi_ne_zero,hd.ne']
  <;> ring

/-- Exact absolute cross-Wigner integral, obtained from physical wavefunctions
rather than a prescribed phase-space envelope. -/
theorem oneCrossNorm_exact (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    oneCrossNorm z w=fourthRoot (Complex.normSq (meanZ z w)/(z.re*w.re)):=by
  have hd:=meanZ_D_pos z w hz hw
  have hdet:=cross_gauss_det_pos z w hz hw
  have hnr:0≤oneCrossNorm z w:=integral_nonneg fun _=>norm_nonneg _
  apply (pow_left_inj₀ hnr (fourthRoot_nonneg _) (by decide:4≠0)).mp
  rw [fourthRoot_pow4 _ (div_pos hd (mul_pos hz hw)).le,oneCrossNorm_eval z w hz hw,
      mul_pow,crossCoeff_pow4 z w hz hw,div_pow,
      show Real.sqrt (gaussDet (p11 z w) (p12 z w) (p22 z w))^4 =
        (gaussDet (p11 z w) (p12 z w) (p22 z w))^2 by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hdet.le]]
  unfold gaussDet
  rw [precision_det z w hz hw]
  field_simp [hz.ne',hw.ne',hd.ne',Real.pi_ne_zero]
  <;> ring

theorem oneCross_continuous (z w:ℂ)(hz:0<z.re)(hw:0<w.re):
    Continuous (fun r:ℝ×ℝ=>oneCross (chirp z) (chirp w) r.1 r.2):=by
  simp_rw [oneCross_chirp z w hz hw]
  unfold crossExponent linearZ
  fun_prop

end
end F19
