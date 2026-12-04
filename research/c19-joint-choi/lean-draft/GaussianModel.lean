module
public import PhysicalJoint
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
/-! This is Yu–Kos's literal normalized-matrix Born law
on a two-dimensional retained system, for an arbitrary finite hidden Choi space. -/
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

abbrev Coordinates (I : Type) := Qubit × I × Fin 2
abbrev Noise (I : Type) := EuclideanSpace ℝ (Coordinates I)
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each real coordinate is N(0,1) under stdGaussian; dividing by sqrt 2
gives independent re,im variance 1/2 and E|G_ai|²=1. -/
def ginibre (g : Noise I) : Matrix Qubit I ℂ := fun a i =>
  ((g (a,i,0) : ℂ) + Complex.I * (g (a,i,1):ℂ)) / (Real.sqrt 2 : ℂ)

def gaussianLaw (I : Type) [Fintype I] [DecidableEq I] : Measure (Noise I) :=
  ProbabilityTheory.stdGaussian _

/-- Actual W=G M G*/2. M may be the full complex joint Choi matrix,
not only an abstract positive spectrum. -/
def rawState (M : Op I) (g : Noise I) : QOp :=
  (1/2:ℂ) • (ginibre g * M * (ginibre g)ᴴ)

def intensity (M : Op I) (g : Noise I) : ℝ := (rawState M g).trace.re

/-- The fallback occurs only at zero Born weight for PSD M. -/
def conditionalState (M : Op I) (g : Noise I) : QOp :=
  if 0 < intensity M g then ((intensity M g : ℂ)⁻¹) • rawState M g
  else (1/2:ℂ) • (1:QOp)

/-- Probability law after Born weighting by the unnormalized trace.
The normalization (mass one for trace-one PSD M) needs to be proved,
not assumed from this definition. -/
def bornLaw (M : Op I) : Measure QOp :=
  Measure.map (conditionalState M) ((gaussianLaw I).withDensity fun g =>
    ENNReal.ofReal (intensity M g))

theorem rawState_psd (M : Op I) (hM : M.PosSemidef) (g : Noise I) :
    (rawState M g).PosSemidef := by
  unfold rawState
  exact (hM.mul_mul_conjTranspose_same (ginibre g)).smul
    (by simpa using Complex.zero_le_real.mpr (by norm_num : (0:ℝ)≤1/2))

theorem intensity_nonneg (M : Op I) (hM : M.PosSemidef) (g : Noise I) :
    0 ≤ intensity M g :=
  (Complex.nonneg_iff.mp (rawState_psd M hM g).trace_nonneg).1

theorem raw_trace_real (M : Op I) (hM : M.PosSemidef) (g : Noise I) :
    (rawState M g).trace = (intensity M g : ℂ) := by
  have hh := Complex.nonneg_iff.mp (rawState_psd M hM g).trace_nonneg
  apply Complex.ext <;> simp [intensity, hh.2]

theorem conditionalState_psd (M : Op I) (hM : M.PosSemidef) (g : Noise I) :
    (conditionalState M g).PosSemidef := by
  by_cases hg : 0 < intensity M g
  · simp only [conditionalState, hg, ite_true]
    apply (rawState_psd M hM g).smul
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hg.le)
  · simp only [conditionalState, hg, ite_false]
    exact Matrix.PosSemidef.one.smul (by simpa using Complex.zero_le_real.mpr (by norm_num : (0:ℝ)≤1/2))

theorem conditionalState_trace (M : Op I) (hM : M.PosSemidef) (g : Noise I) :
    (conditionalState M g).trace = 1 := by
  by_cases hg : 0 < intensity M g
  · simp only [conditionalState, hg, ite_true, Matrix.trace_smul, raw_trace_real M hM g, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast hg.ne')
  · simp only [conditionalState, hg, ite_false, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    norm_num

/-- Coordinate map of the actual matrix; later use conjugation invariance
and characteristic uniqueness in EuclideanSpace ℝ (Fin 3). -/
def bloch (X : QOp) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j =>
    if j = 0 then 2*(X 0 1).re else
    if j = 1 then -2*(X 0 1).im else 2*(X 0 0).re-1)

/-- Affine inverse on trace-one Hermitian matrices. -/
def fromBloch (v : EuclideanSpace ℝ (Fin 3)) : QOp := fun a b =>
  if a = b then
    if a = 0 then ((1+v 2 : ℝ):ℂ)/2 else ((1-v 2 : ℝ):ℂ)/2
  else if a=0 then ((v 0:ℂ)-Complex.I*(v 1:ℂ))/2
  else ((v 0:ℂ)+Complex.I*(v 1:ℂ))/2

-- Further modules prove measurability, Gaussian unitary invariance, row
-- characteristic functions, signed hypoexponential expansion, probability
-- normalization, and equality of the complete physical matrix laws.

#print axioms rawState_psd
#print axioms conditionalState_trace
end
end C19
