module
public import GaussianCoords
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

@[fun_prop] theorem ginibre_measurable : Measurable (ginibre : Noise I→Matrix Qubit I ℂ) := by
  apply Measurable.of_eval_matrix
  intro a i
  unfold ginibre
  fun_prop

@[fun_prop] theorem rawState_measurable (M : Op I) : Measurable (rawState M) := by
  unfold rawState
  apply Measurable.of_eval_matrix
  intro a b
  simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,smul_eq_mul]
  fun_prop

@[fun_prop] theorem intensity_measurable (M : Op I) : Measurable (intensity M) := by
  unfold intensity
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum]
  apply Finset.measurable_sum
  intro a _
  exact Complex.measurable_re.comp (Measurable.eval_matrix (rawState_measurable M))

@[fun_prop] theorem conditionalState_measurable (M : Op I) : Measurable (conditionalState M) := by
  unfold conditionalState
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (intensity_measurable M)
  · apply Measurable.of_eval_matrix
    intro a b
    simp only [Matrix.smul_apply,smul_eq_mul]
    fun_prop
  · exact measurable_const

theorem map_with_weight {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α→β) (hf : Measurable f) (w : β→ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w∘f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),
    withDensity_apply _ hs,setLIntegral_map hs hw hf]
  rfl

theorem raw_hidden (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1)
    (M : Op J) (g : Noise I) :
    rawState (U*M*Uᴴ) g = rawState M (rightIso U hl hr g) := by
  simp only [rawState,ginibre_rightIso,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem born_hidden (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1)
    (M : Op J) :
    bornLaw (U*M*Uᴴ)=bornLaw M := by
  let f : Noise I→Noise J := rightIso U hl hr
  have hf : Measurable f := (rightIso U hl hr).continuous.measurable
  have hI : intensity (U*M*Uᴴ) = intensity M ∘ f := by
    funext g
    simp [intensity,f,raw_hidden U hl hr M g]
  have hX : conditionalState (U*M*Uᴴ)=conditionalState M∘f := by
    funext g
    simp only [conditionalState,hI,Function.comp_apply,f,raw_hidden U hl hr M g]
  unfold bornLaw
  rw [hX,hI,← Measure.map_map (conditionalState_measurable M) hf]
  have hw : Measurable (fun g : Noise J => ENNReal.ofReal (intensity M g)) :=
    ENNReal.measurable_ofReal.comp (intensity_measurable M)
  have hmap := map_with_weight (gaussianLaw I) f hf (fun g : Noise J => ENNReal.ofReal (intensity M g)) hw
  rw [show (gaussianLaw I).map f=gaussianLaw J from gaussian_right_map U hl hr] at hmap
  exact congrArg (Measure.map (conditionalState M)) hmap

def rotateState (U X : QOp) : QOp := U*X*Uᴴ

@[fun_prop] theorem rotateState_measurable (U : QOp) : Measurable (rotateState U) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp only [rotateState,Matrix.mul_apply]
  fun_prop

theorem raw_left (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) (M : Op I) (g : Noise I) :
    rawState M (leftIso U hl hr g) = rotateState U (rawState M g) := by
  simp only [rawState,rotateState,ginibre_leftIso,Matrix.conjTranspose_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem rotateState_trace (U X : QOp) (hl : Uᴴ*U=1) :
    (rotateState U X).trace=X.trace := by
  unfold rotateState
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hl,Matrix.one_mul]

theorem intensity_left (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) (M : Op I) (g : Noise I) :
    intensity M (leftIso U hl hr g)=intensity M g := by
  simp [intensity,raw_left U hl hr,rotateState_trace U _ hl]

theorem conditional_left (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1)
    (M : Op I) (g : Noise I) :
    conditionalState M (leftIso U hl hr g)=rotateState U (conditionalState M g) := by
  unfold conditionalState
  rw [intensity_left U hl hr]
  by_cases hg : 0 < intensity M g
  · simp [hg,raw_left U hl hr,rotateState,Matrix.mul_smul,Matrix.smul_mul]
  · simp [hg,rotateState,Matrix.mul_smul,Matrix.smul_mul,hr]

theorem born_left (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) (M : Op I) :
    (bornLaw M).map (rotateState U)=bornLaw M := by
  let f : Noise I→Noise I := leftIso U hl hr
  have hf : Measurable f := (leftIso (I:=I) U hl hr).continuous.measurable
  have hI : (fun g : Noise I => ENNReal.ofReal (intensity M g)) =
      (fun g : Noise I => ENNReal.ofReal (intensity M g))∘f := by
    funext g
    simp [f,intensity_left U hl hr]
  have hX : rotateState U∘conditionalState M=conditionalState M∘f := by
    funext g
    exact (conditional_left U hl hr M g).symm
  unfold bornLaw
  rw [Measure.map_map (rotateState_measurable U) (conditionalState_measurable M),hX,
    ← Measure.map_map (conditionalState_measurable M) hf]
  conv_lhs => rw [hI]
  have hmap := map_with_weight (gaussianLaw I) f hf (fun g : Noise I => ENNReal.ofReal (intensity M g))
    (ENNReal.measurable_ofReal.comp (intensity_measurable M))
  rw [show (gaussianLaw I).map f=gaussianLaw I from gaussian_left_map U hl hr] at hmap
  exact congrArg (Measure.map (conditionalState M)) hmap

theorem born_joint_diagonal {h : ℕ} (p : Fin h→PIdx→ℝ) :
    bornLaw (jointChoi p)=bornLaw (Matrix.diagonal (fun a=>(jointProb p a:ℂ))) := by
  rw [jointChoi_diagonal]
  exact born_hidden (jointBell h) (jointBell_left h) (jointBell_right h) _

#print axioms born_hidden
#print axioms born_left
#print axioms born_joint_diagonal
end
end C19
