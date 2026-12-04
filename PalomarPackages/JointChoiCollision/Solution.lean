module
public import RegistryModel
public import Proven

@[expose] public section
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-! Explicit extensional equality of the independently elaborated, literal
registry definitions and the original fully verified physical model.
None of the original 23 proof modules is changed. -/
theorem registry_pauli (j : PIdx) : Registry.pauli j = pauli j := rfl

theorem registry_fullProb (p : PIdx → ℝ) :
    Registry.FullProb4 p = FullProb4 p := rfl

theorem registry_channel (p : PIdx → ℝ) :
    Registry.pauliChannel p = pauliChannel p := by
  first
  | rfl
  | apply LinearMap.ext
    intro A
    change (∑ j : PIdx, (p j : ℂ) •
      (Registry.pauli j * A * (Registry.pauli j)ᴴ)) =
      ∑ j : PIdx, (p j : ℂ) • (pauli j * A * (pauli j)ᴴ)
    simp only [registry_pauli]

theorem registry_choi (N : QOp →ₗ[ℂ] QOp) :
    Registry.normalizedChoi N = normalizedChoi N := rfl

theorem registry_cptp (N : QOp →ₗ[ℂ] QOp) :
    Registry.IsCPTP N = IsCPTP N := by
  first
  | rfl
  | simp only [Registry.IsCPTP, IsCPTP, Registry.CP, CP,
      Registry.TP, TP, registry_choi]

theorem registry_joint {h : ℕ} (p : Fin h → PIdx → ℝ) :
    Registry.jointChoi p = jointChoi p := by
  first
  | rfl
  | ext u v
    simp only [Registry.jointChoi, jointChoi, registry_choi, registry_channel]

section
variable {R : Type} [Fintype R] [DecidableEq R]

theorem registry_block (X : Op (R×Qubit)) (r s : R) :
    Registry.block X r s = block X r s := rfl

theorem registry_amplification (N : QOp →ₗ[ℂ] QOp) (X : Op (R×Qubit)) :
    Registry.amplification N X = amplification N X := by
  first
  | rfl
  | ext u v
    simp only [Registry.amplification, amplification, registry_block]
end

theorem registry_actualCP (N : QOp →ₗ[ℂ] QOp) :
    Registry.ActualCP N = ActualCP N := by
  first
  | rfl
  | simp only [Registry.ActualCP, ActualCP, registry_amplification]

section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem registry_ginibre (g : Noise I) :
    Registry.ginibre g = ginibre g := rfl

theorem registry_gaussian (I : Type) [Fintype I] [DecidableEq I] :
    Registry.gaussianLaw I = gaussianLaw I := by
  first
  | rfl
  | simp only [Registry.gaussianLaw, gaussianLaw]

theorem registry_raw (M : Op I) (g : Noise I) :
    Registry.rawState M g = rawState M g := by
  first
  | rfl
  | simp only [Registry.rawState, rawState, registry_ginibre]
  | ext a b
    simp only [Registry.rawState, rawState, registry_ginibre,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem registry_intensity (M : Op I) (g : Noise I) :
    Registry.intensity M g = intensity M g := by
  simp only [Registry.intensity, intensity, registry_raw]

theorem registry_conditional (M : Op I) (g : Noise I) :
    Registry.conditionalState M g = conditionalState M g := by
  simp only [Registry.conditionalState, conditionalState, registry_intensity, registry_raw]

theorem registry_born (M : Op I) : Registry.bornLaw M = bornLaw M := by
  first
  | rfl
  | have hc : Registry.conditionalState M = conditionalState M :=
      funext (registry_conditional M)
    simp only [Registry.bornLaw, bornLaw, hc, registry_gaussian, registry_intensity]

end

theorem registry_statement (h : ℕ) :
    Registry.JointPhysicalCollision h = JointPhysicalCollision h := by
  first
  | rfl
  | simp only [Registry.JointPhysicalCollision, JointPhysicalCollision,
      registry_fullProb, registry_cptp, registry_channel, registry_actualCP,
      registry_choi, registry_joint, registry_born]

theorem palomar_main_result (h:ℕ) (hh:2 ≤ h) :
    Registry.JointPhysicalCollision h := by
  rw [registry_statement]
  exact joint_physical_collision_all_h h hh

#print axioms registry_statement
#print axioms palomar_main_result
end
end C19
