module
public import F19Proof.PhysicalModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-! Exact complex Gaussian integration.
No scalar Gaussian-envelope assumption is built into the physical model. -/
namespace F19
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ENNReal ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

def chirpAmp (z:ℂ):ℝ := fourthRoot (z.re/Real.pi)
def chirp (z:ℂ) (y:ℝ):ℂ :=
  (chirpAmp z:ℂ)*Complex.exp (-z*(y:ℂ)^2/2)

def meanZ (z w:ℂ):ℂ:=(star z+w)/2
def linearZ (z w:ℂ) (x p:ℝ):ℂ:=(w-star z)*(x:ℂ)+2*Complex.I*(p:ℂ)
def crossExponent (z w:ℂ) (x p:ℝ):ℂ:=
  meanZ z w*(x:ℂ)^2-(linearZ z w x p)^2/(4*meanZ z w)

def oneCross (f g:ℝ→ℂ) (x p:ℝ):ℂ :=
  (Real.pi:ℂ)⁻¹*∫ y:ℝ,
    Complex.exp (2*Complex.I*(p:ℂ)*(y:ℂ))*star (f (x+y))*g (x-y)

theorem meanZ_re (z w:ℂ):(meanZ z w).re=(z.re+w.re)/2 := by
  simp [meanZ,Complex.star_def,Complex.div_re,Complex.add_re]

theorem meanZ_pos (z w:ℂ) (hz:0 < z.re) (hw:0 < w.re):0 < (meanZ z w).re := by
  rw [meanZ_re]; positivity

theorem chirpAmp_nonneg (z:ℂ):0 ≤ chirpAmp z:=Real.sqrt_nonneg _
theorem chirpAmp_pos (z:ℂ) (hz:0 < z.re):0 < chirpAmp z:=by
  unfold chirpAmp fourthRoot; positivity

theorem chirpAmp_sq (z:ℂ) (hz:0 < z.re):
    chirpAmp z^2=Real.sqrt (z.re/Real.pi):=by
  unfold chirpAmp fourthRoot
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

theorem chirp_norm_sq (z:ℂ) (hz:0 < z.re) (y:ℝ):
    ‖chirp z y‖^2=Real.sqrt (z.re/Real.pi)*Real.exp (-z.re*y^2) := by
  unfold chirp
  rw [norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (chirpAmp_nonneg z),chirpAmp_sq z hz,Complex.norm_exp,←Real.exp_nat_mul]
  congr 1
  simp [Complex.div_re,Complex.mul_re,←Complex.ofReal_pow]
  <;> ring

theorem chirp_integrable_sq (z:ℂ) (hz:0 < z.re):
    Integrable (fun y:ℝ=>‖chirp z y‖^2) := by
  simp_rw [chirp_norm_sq z hz]
  exact (integrable_exp_neg_mul_sq hz).const_mul _

theorem chirp_normalized (z:ℂ) (hz:0 < z.re):
    ∫ y:ℝ,‖chirp z y‖^2=1 := by
  simp_rw [chirp_norm_sq z hz]
  rw [integral_const_mul,integral_gaussian]
  rw [←Real.sqrt_mul (div_nonneg hz.le Real.pi_pos.le)]
  have he : z.re/Real.pi*(Real.pi/z.re)=1:=by field_simp [hz.ne',Real.pi_ne_zero]
  rw [he,Real.sqrt_one]

theorem chirp_cross_integrand (z w:ℂ) (x p y:ℝ):
    Complex.exp (2*Complex.I*(p:ℂ)*(y:ℂ))*star (chirp z (x+y))*chirp w (x-y)=
    (chirpAmp z*chirpAmp w:ℝ) *
      Complex.exp (-(meanZ z w)*(y:ℂ)^2+linearZ z w x p*(y:ℂ)-
        meanZ z w*(x:ℂ)^2) := by
  have hc (t:ℝ):star (chirp z t)=(chirpAmp z:ℂ)*Complex.exp (-(star z)*(t:ℂ)^2/2) := by
    unfold chirp
    rw [star_mul]
    have he : star (Complex.exp (-z*(t:ℂ)^2/2))=
        Complex.exp (-(star z)*(t:ℂ)^2/2) := by
      simp only [Complex.star_def,←Complex.exp_conj]
      congr 1
      have h2 : (starRingEnd ℂ) (2:ℂ)=2 := star_ofNat 2
      simp [h2]
    rw [he]
    simp [Complex.star_def,mul_comm]
  rw [hc]
  unfold chirp meanZ linearZ
  push_cast
  have he : Complex.exp (2*Complex.I*(p:ℂ)*(y:ℂ))*
      ((chirpAmp z:ℂ)*Complex.exp (-star z*((x:ℂ)+(y:ℂ))^2/2))*
      ((chirpAmp w:ℂ)*Complex.exp (-w*((x:ℂ)-(y:ℂ))^2/2)) =
      (chirpAmp z:ℂ)*(chirpAmp w:ℂ)*
      (Complex.exp (2*Complex.I*(p:ℂ)*(y:ℂ))*
        Complex.exp (-star z*((x:ℂ)+(y:ℂ))^2/2)*
        Complex.exp (-w*((x:ℂ)-(y:ℂ))^2/2)) := by ring
  rw [he,←Complex.exp_add,←Complex.exp_add]
  congr 1
  ring

/-- The exact complex square-root Gaussian formula, with the branch fixed by
Mathlib's integral_cexp_quadratic on the right half-plane. -/
theorem oneCross_chirp (z w:ℂ) (hz:0 < z.re) (hw:0 < w.re) (x p:ℝ):
    oneCross (chirp z) (chirp w) x p =
      (Real.pi:ℂ)⁻¹*(chirpAmp z*chirpAmp w:ℝ)*
        ((Real.pi:ℂ)/meanZ z w)^(1/2:ℂ)*Complex.exp (-crossExponent z w x p) := by
  have hA := meanZ_pos z w hz hw
  have hneg : (-(meanZ z w)).re < 0 := by simp [hA]
  have hi : (∫ y:ℝ,Complex.exp (-(meanZ z w)*(y:ℂ)^2+
      linearZ z w x p*(y:ℂ)-meanZ z w*(x:ℂ)^2)) =
      ((Real.pi:ℂ)/meanZ z w)^(1/2:ℂ)*Complex.exp (-crossExponent z w x p) := by
    have he:=integral_cexp_quadratic hneg (linearZ z w x p) (-(meanZ z w)*(x:ℂ)^2)
    calc
      _ = ∫ y:ℝ,Complex.exp ((-meanZ z w)*(y:ℂ)^2+
          linearZ z w x p*(y:ℂ)+(-(meanZ z w)*(x:ℂ)^2)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y=>by congr 1; ring
      _ = _ := by
        rw [he]
        simp only [neg_neg]
        congr 1
        unfold crossExponent
        congr 1
        ring
  unfold oneCross
  simp_rw [chirp_cross_integrand,integral_const_mul]
  rw [hi]
  ring

/-- Cross quadratic complex symmetric coefficients. -/
def h11 (z w:ℂ):ℂ:=star z*w/meanZ z w
def h12 (z w:ℂ):ℂ:=(-Complex.I)*(w-star z)/(2*meanZ z w)
def h22 (z w:ℂ):ℂ:=(meanZ z w)⁻¹

theorem crossExponent_split (z w:ℂ) (hz:0 < z.re) (hw:0 < w.re) (x p:ℝ):
    crossExponent z w x p=
      h11 z w*(x:ℂ)^2+2*h12 z w*(x:ℂ)*(p:ℂ)+h22 z w*(p:ℂ)^2 := by
  have hp:=meanZ_pos z w hz hw
  have hn:meanZ z w≠0:=by
    intro he; rw [he,Complex.zero_re] at hp; linarith
  unfold crossExponent h11 h12 h22 linearZ
  field_simp [hn]
  unfold meanZ
  ring_nf
  simp [Complex.I_sq]

/-- The real cross precision entries expressed directly via z and w. -/
def p11 (z w:ℂ):ℝ:=(w.re*Complex.normSq z+z.re*Complex.normSq w)/
  (2*Complex.normSq (meanZ z w))
def p12 (z w:ℂ):ℝ:=(z.re*w.im+w.re*z.im)/(2*Complex.normSq (meanZ z w))
def p22 (z w:ℂ):ℝ:=(meanZ z w).re/Complex.normSq (meanZ z w)

theorem precision_det (z w:ℂ) (hz:0 < z.re) (hw:0 < w.re):
    p11 z w*p22 z w-p12 z w^2=z.re*w.re/Complex.normSq (meanZ z w) := by
  have hA:=meanZ_pos z w hz hw
  have hd:Complex.normSq (meanZ z w)≠0:=by
    intro he
    rw [Complex.normSq_apply] at he
    nlinarith [sq_nonneg (meanZ z w).im]
  unfold p11 p12 p22
  field_simp [hd]
  simp [meanZ,Complex.normSq_apply,Complex.star_def,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im]
  <;> ring

end
end F19
