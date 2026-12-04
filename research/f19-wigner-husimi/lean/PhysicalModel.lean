module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! Exact F19 physical wavefunction model.
The definitions use actual position-space complex wavefunctions and their
physical Wigner and coherent-state integrals. -/
namespace F19
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ENNReal ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

abbrev Pos (m:ℕ) := Fin m → ℝ
/-- Phase space as the product of m physical (position,momentum) pairs.
Lebesgue measure is the product of the 2D Lebesgue measures. -/
abbrev Phase (m:ℕ) := Fin m → ℝ×ℝ

def position {m:ℕ} (r:Phase m):Pos m:=fun i=>(r i).1
def momentum {m:ℕ} (r:Phase m):Pos m:=fun i=>(r i).2
def phaseOf {m:ℕ} (x p:Pos m):Phase m:=fun i=>(x i,p i)

abbrev Wave (m:ℕ) := Pos m → ℂ

def realDot {m:ℕ} (x y:Pos m):ℝ:=∑ i,x i*y i

def posSq {m:ℕ} (x:Pos m):ℝ:=realDot x x

def fourthRoot (x:ℝ):ℝ:=Real.sqrt (Real.sqrt x)

def vacuum {m:ℕ} (y:Pos m):ℂ :=
  (((fourthRoot Real.pi)^m)⁻¹:ℂ)*Complex.exp (-(posSq y:ℂ)/2)

def coherent {m:ℕ} (r:Phase m) (y:Pos m):ℂ :=
  Complex.exp (Complex.I*(realDot (momentum r) (y-(1/2:ℝ) • position r):ℂ))*vacuum (y-position r)

def coherentAmp {m:ℕ} (f:Wave m) (r:Phase m):ℂ :=
  ∫ y:Pos m,star (coherent r y)*f y

/-- Physical $[x,p]=i$ convention, exactly Gagatsos Eq. (2) for f=g. -/
def crossWigner {m:ℕ} (f g:Wave m) (r:Phase m):ℂ :=
  ((Real.pi:ℂ)^m)⁻¹ * ∫ y:Pos m,
    Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*star (f (position r+y))*g (position r-y)

def husimi {m:ℕ} (f:Wave m) (r:Phase m):ℝ :=
  ((2*Real.pi)^m)⁻¹*‖coherentAmp f r‖^2

def coherentNorm {m:ℕ} (f:Wave m):ℝ :=
  ((2*Real.pi)^m)⁻¹*∫ r:Phase m,‖coherentAmp f r‖
def husimiMass {m:ℕ} (f:Wave m):ℝ :=
  ∫ r:Phase m,Real.sqrt (husimi f r)
def wignerNorm {m:ℕ} (f:Wave m):ℝ :=
  ∫ r:Phase m,‖crossWigner f f r‖
def crossNorm {m:ℕ} (f g:Wave m):ℝ :=
  ∫ r:Phase m,‖crossWigner f g r‖
def normSqWave {m:ℕ} (f:Wave m):ℝ := ∫ y:Pos m,‖f y‖^2

/-- Actual normalized pure wavefunction; explicit integrability avoids any
Bochner integral-undef issue in a physical counterexample. -/
def PhysicalWave {m:ℕ} (f:Wave m):Prop :=
  Measurable f ∧ Integrable (fun y=>‖f y‖^2) ∧ normSqWave f=1

def FiniteObservation {m:ℕ} (f:Wave m):Prop :=
  Integrable (fun r=>‖coherentAmp f r‖) ∧ Integrable (fun r=>‖crossWigner f f r‖)

def SharpMultimode (m:ℕ):Prop :=
  ∀ f:Wave m,PhysicalWave f→FiniteObservation f→
    wignerNorm f ≤ ((8*Real.pi)^m)⁻¹*husimiMass f^2

def ExplicitCounterexample (m:ℕ):Prop :=
  ∃ f:Wave m,PhysicalWave f ∧ FiniteObservation f ∧
    ((8*Real.pi)^m)⁻¹*husimiMass f^2 < wignerNorm f

theorem counterexample_false (m:ℕ) (h:ExplicitCounterexample m):¬SharpMultimode m := by
  rintro hs
  obtain ⟨f,hf,hfin,hn⟩:=h
  exact not_lt_of_ge (hs f hf hfin) hn

theorem coherentAmp_scale {m:ℕ} (f:Wave m) (a:ℂ) (r:Phase m):
    coherentAmp (fun y=>a*f y) r=a*coherentAmp f r := by
  unfold coherentAmp
  simp_rw [show ∀ y:Pos m,star (coherent r y)*(a*f y)=a*(star (coherent r y)*f y) by
    intro y; ring,integral_const_mul]

theorem crossWigner_scale {m:ℕ} (f g:Wave m) (a b:ℂ) (r:Phase m):
    crossWigner (fun y=>a*f y) (fun y=>b*g y) r=
      star a*b*crossWigner f g r := by
  unfold crossWigner
  have he : (∫ y:Pos m,
      Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (a*f (position r+y))*(b*g (position r-y))) =
      (star a*b)*(∫ y:Pos m,
        Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
        star (f (position r+y))*g (position r-y)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y=>by simp only [star_mul]; ring
  rw [he]
  ring

theorem coherentNorm_scale {m:ℕ} (f:Wave m) (a:ℂ):
    coherentNorm (fun y=>a*f y)=‖a‖*coherentNorm f := by
  unfold coherentNorm
  simp_rw [coherentAmp_scale,norm_mul,integral_const_mul]
  ring

theorem wignerNorm_scale {m:ℕ} (f:Wave m) (a:ℂ):
    wignerNorm (fun y=>a*f y)=‖a‖^2*wignerNorm f := by
  unfold wignerNorm
  have he (r:Phase m):‖crossWigner (fun y=>a*f y) (fun y=>a*f y) r‖ =
      ‖a‖^2*‖crossWigner f f r‖ := by
    rw [crossWigner_scale,norm_mul,norm_mul]
    simp [Complex.star_def,pow_two]
  simp_rw [he,integral_const_mul]

theorem husimi_sqrt {m:ℕ} (f:Wave m) (r:Phase m):
    Real.sqrt (husimi f r)=
      (Real.sqrt ((2*Real.pi)^m))⁻¹*‖coherentAmp f r‖ := by
  unfold husimi
  rw [Real.sqrt_mul (inv_nonneg.mpr (by positivity)),Real.sqrt_inv,
    Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem husimiMass_square {m:ℕ} (f:Wave m):
    husimiMass f^2=(2*Real.pi)^m*coherentNorm f^2 := by
  have hp : 0 < (2*Real.pi)^m := by positivity
  have hs : Real.sqrt ((2*Real.pi)^m) ≠ 0 := Real.sqrt_ne_zero'.mpr hp
  have hsq := Real.sq_sqrt hp.le
  unfold husimiMass coherentNorm
  simp_rw [husimi_sqrt,integral_const_mul]
  field_simp [hp.ne',hs]
  rw [hsq]
  <;> ring

theorem physical_ratio_identity {m:ℕ} (f:Wave m):
    ((8*Real.pi)^m)⁻¹*husimiMass f^2=((4:ℝ)^m)⁻¹*coherentNorm f^2 := by
  rw [husimiMass_square]
  have he : (8*Real.pi)^m=(4:ℝ)^m*(2*Real.pi)^m := by rw [←mul_pow]; congr 1; ring
  rw [he]
  field_simp [Real.pi_ne_zero]
  <;> ring

end
end F19
