module
public import F19Proof.CrossEnvelope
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

def coherentOne (r:ℝ×ℝ)(y:ℝ):ℂ :=
  ((fourthRoot Real.pi)⁻¹:ℂ)*
    Complex.exp (-((y-r.1:ℝ):ℂ)^2/2+Complex.I*(r.2:ℂ)*((y:ℂ)-(r.1:ℂ)/2))

def oneAmp (z:ℂ)(r:ℝ×ℝ):ℂ:=∫ y:ℝ, star (coherentOne r y)*chirp z y
def cohA (z:ℂ):ℂ:=(1+z)/2
def cohEx (z:ℂ)(r:ℝ×ℝ):ℂ:=
    ((r.1:ℂ)^2)/2-Complex.I*(r.2:ℂ)*(r.1:ℂ)/2-
      ((r.1:ℂ)-Complex.I*(r.2:ℂ))^2/(4*cohA z)

theorem cohA_re (z:ℂ):(cohA z).re=(1+z.re)/2:=by
  simp [cohA,Complex.div_re,Complex.add_re]
theorem cohA_pos (z:ℂ)(hz:0<z.re):0<(cohA z).re:=by rw [cohA_re]; positivity
theorem cohA_ne (z:ℂ)(hz:0<z.re):cohA z≠0:=by
  intro h; have hp:=cohA_pos z hz; rw [h,Complex.zero_re] at hp; exact (lt_irrefl _ hp)
theorem cohD_pos (z:ℂ)(hz:0<z.re):0<Complex.normSq (cohA z):=
  Complex.normSq_pos.mpr (cohA_ne z hz)

theorem oneAmp_integrand (z:ℂ)(r:ℝ×ℝ)(y:ℝ):
    star (coherentOne r y)*chirp z y =
      ((((fourthRoot Real.pi)⁻¹*chirpAmp z):ℝ):ℂ) *
      Complex.exp (-(cohA z)*(y:ℂ)^2+
        ((r.1:ℂ)-Complex.I*(r.2:ℂ))*(y:ℂ)-
        (r.1:ℂ)^2/2+Complex.I*(r.2:ℂ)*(r.1:ℂ)/2) :=by
  have h2 : (starRingEnd ℂ) (2:ℂ)=2 := star_ofNat 2
  unfold coherentOne chirp cohA
  simp only [star_mul,Complex.star_def,←Complex.exp_conj,map_add,map_sub,map_neg,map_mul,
    map_pow,map_div₀,map_inv₀,Complex.conj_ofReal,Complex.conj_I,h2]
  push_cast
  let E : ℂ := -((y:ℂ)-(r.1:ℂ))^2/2-Complex.I*(r.2:ℂ)*((y:ℂ)-(r.1:ℂ)/2)
  let F : ℂ := -z*(y:ℂ)^2/2
  have he : -((y:ℂ)-(r.1:ℂ))^2/2 + -Complex.I*(r.2:ℂ)*((y:ℂ)-(r.1:ℂ)/2)=E:=by
    unfold E; ring
  rw [he]
  change Complex.exp E * (fourthRoot Real.pi:ℂ)⁻¹ * ((chirpAmp z:ℂ)*Complex.exp F)=_
  calc
    _=(fourthRoot Real.pi:ℂ)⁻¹*(chirpAmp z:ℂ)*Complex.exp (E+F):=by
      rw [Complex.exp_add]; ring
    _=_:=by congr 1; congr 1; unfold E F; ring

theorem oneAmp_exact (z:ℂ)(hz:0<z.re)(r:ℝ×ℝ):
    oneAmp z r=(((fourthRoot Real.pi)⁻¹*chirpAmp z:ℝ):ℂ)*
      ((Real.pi:ℂ)/cohA z)^(1/2:ℂ)*Complex.exp (-cohEx z r) :=by
  have hneg:(-cohA z).re<0:=by simpa using neg_lt_zero.mpr (cohA_pos z hz)
  unfold oneAmp
  simp_rw [oneAmp_integrand,integral_const_mul]
  have he:=integral_cexp_quadratic hneg ((r.1:ℂ)-Complex.I*(r.2:ℂ))
      (-(r.1:ℂ)^2/2+Complex.I*(r.2:ℂ)*(r.1:ℂ)/2)
  have hi : (∫ y:ℝ,Complex.exp (-(cohA z)*(y:ℂ)^2+
        ((r.1:ℂ)-Complex.I*(r.2:ℂ))*(y:ℂ)-
        (r.1:ℂ)^2/2+Complex.I*(r.2:ℂ)*(r.1:ℂ)/2)) =
    ((Real.pi:ℂ)/cohA z)^(1/2:ℂ)*Complex.exp (-cohEx z r) :=by
    calc
      _ = (∫ y:ℝ,Complex.exp ((-cohA z)*(y:ℂ)^2+
        ((r.1:ℂ)-Complex.I*(r.2:ℂ))*(y:ℂ)+
        (-(r.1:ℂ)^2/2+Complex.I*(r.2:ℂ)*(r.1:ℂ)/2))) :=by
          apply integral_congr_ae; exact Filter.Eventually.of_forall fun y=>by congr 1; ring
      _ = _ :=by
        rw [he]; simp only [neg_neg]; congr 1; unfold cohEx; congr 1; ring
  rw [hi]; ring

def e11 (z:ℂ):ℝ:=1/2-(cohA z).re/(4*Complex.normSq (cohA z))
def e12 (z:ℂ):ℝ:=(cohA z).im/(4*Complex.normSq (cohA z))
def e22 (z:ℂ):ℝ:=(cohA z).re/(4*Complex.normSq (cohA z))

theorem cohEx_re (z:ℂ)(hz:0<z.re)(r:ℝ×ℝ):
    (cohEx z r).re=e11 z*r.1^2+2*e12 z*r.1*r.2+e22 z*r.2^2:=by
  have hd:=(cohD_pos z hz).ne'
  unfold cohEx e11 e12 e22
  have h4:Complex.normSq (4*cohA z)=16*Complex.normSq (cohA z):=by
    rw [Complex.normSq_mul]; norm_num [Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    h4]
  -- Expanding the quadratic at finite complex coordinates gives the displayed real precision.
  simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.div_re,h4,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  field_simp [hd]
  <;> ring

theorem coh_det (z:ℂ)(hz:0<z.re):
    gaussDet (e11 z) (e12 z) (e22 z)=z.re/(16*Complex.normSq (cohA z)):=by
  have hd:=(cohD_pos z hz).ne'
  unfold gaussDet e11 e12 e22
  field_simp [hd]
  rw [Complex.normSq_apply,cohA_re]
  <;> ring

def cohCoeff (z:ℂ):ℝ:=(fourthRoot Real.pi)⁻¹*chirpAmp z*Real.sqrt (Real.pi/‖cohA z‖)

theorem oneAmp_abs (z:ℂ)(hz:0<z.re)(r:ℝ×ℝ):
    ‖oneAmp z r‖=cohCoeff z*gauss2 (e11 z) (e12 z) (e22 z) r:=by
  rw [oneAmp_exact z hz]
  simp only [norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (fourthRoot_nonneg _)) (chirpAmp_nonneg z)),
    norm_half_cpow,norm_div,Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_exp,
    Complex.neg_re,cohEx_re z hz]
  rfl

theorem coh_e22_pos (z:ℂ)(hz:0<z.re):0<e22 z:=by
  unfold e22; exact div_pos (cohA_pos z hz) (mul_pos (by norm_num) (cohD_pos z hz))
theorem coh_det_pos (z:ℂ)(hz:0<z.re):0<gaussDet (e11 z) (e12 z) (e22 z):=by
  rw [coh_det z hz]; positivity [cohD_pos z hz]

theorem oneAmp_abs_integrable (z:ℂ)(hz:0<z.re):Integrable (fun r:ℝ×ℝ=>‖oneAmp z r‖):=by
  simp_rw [oneAmp_abs z hz]
  exact (gauss2_integrable _ _ _ (coh_e22_pos z hz) (coh_det_pos z hz)).const_mul _

def oneN (z:ℂ):ℝ:=(2*Real.pi)⁻¹*∫ r:ℝ×ℝ,‖oneAmp z r‖

theorem oneN_eval (z:ℂ)(hz:0<z.re):
    oneN z=(2*Real.pi)⁻¹*(cohCoeff z*(Real.pi/Real.sqrt (gaussDet (e11 z) (e12 z) (e22 z)))):=by
  unfold oneN
  simp_rw [oneAmp_abs z hz,integral_const_mul]
  rw [gauss2_integral _ _ _ (coh_e22_pos z hz) (coh_det_pos z hz)]

theorem cohCoeff_pow4 (z:ℂ)(hz:0<z.re):
    cohCoeff z^4=z.re/Complex.normSq (cohA z):=by
  have hd:=cohD_pos z hz
  have hn:=norm_pos_iff.mpr (cohA_ne z hz)
  unfold cohCoeff chirpAmp
  rw [mul_pow,mul_pow,inv_pow,
    fourthRoot_pow4 _ Real.pi_pos.le,fourthRoot_pow4 _ (div_pos hz Real.pi_pos).le]
  rw [show Real.sqrt (Real.pi/‖cohA z‖)^4=(Real.pi/‖cohA z‖)^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (div_pos Real.pi_pos hn).le]]
  rw [div_pow,Complex.sq_norm]
  field_simp [Real.pi_ne_zero,hd.ne']
  <;> ring

theorem oneN_pow4 (z:ℂ)(hz:0<z.re):oneN z^4=16*Complex.normSq (cohA z)/z.re:=by
  have hd:=cohD_pos z hz
  have hc:=coh_det_pos z hz
  rw [oneN_eval z hz,mul_pow,mul_pow,inv_pow,cohCoeff_pow4 z hz,div_pow,
    show Real.sqrt (gaussDet (e11 z) (e12 z) (e22 z))^4=
      (gaussDet (e11 z) (e12 z) (e22 z))^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hc.le],coh_det z hz]
  field_simp [Real.pi_ne_zero,hd.ne',hz.ne']
  <;> ring

theorem oneN_sq (z:ℂ)(hz:0<z.re):
    oneN z^2=4*Real.sqrt (Complex.normSq (cohA z)/z.re):=by
  apply (pow_left_inj₀ (sq_nonneg _) (by positivity) (by decide:2≠0)).mp
  rw [←pow_mul,show (2*2:ℕ)=4 by decide,oneN_pow4 z hz,mul_pow,
    Real.sq_sqrt (div_pos (cohD_pos z hz) hz).le]
  ring

theorem oneAmp_continuous (z:ℂ)(hz:0<z.re):Continuous (oneAmp z):=by
  change Continuous (fun r:ℝ×ℝ=>oneAmp z r)
  simp_rw [oneAmp_exact z hz]
  unfold cohEx; fun_prop

end
end F19
