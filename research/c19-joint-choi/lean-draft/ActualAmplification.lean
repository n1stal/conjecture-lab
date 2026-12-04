module
public import PhysicalPauli
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
/-! Direct complete positivity of the actual local
Pauli mixture for every finite reference, in addition to normalized Choi PSD. -/
namespace C19
noncomputable section
open Matrix Finset
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {R : Type} [Fintype R] [DecidableEq R]

def block (X : Op (R×Qubit)) (r s : R) : QOp := fun a b => X (r,a) (s,b)
def amplification (N : QOp →ₗ[ℂ] QOp) (X : Op (R×Qubit)) : Op (R×Qubit) := fun u v =>
  N (block X u.1 v.1) u.2 v.2
def lifted (j : PIdx) : Op (R×Qubit) := (1:Op R) ⊗ₖ pauli j

theorem lifted_mul_block (j : PIdx) (X : Op (R×Qubit)) (r s : R) (a b : Qubit) :
    (lifted (R:=R) j * X) (r,a) (s,b) = (pauli j * block X r s) a b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, lifted, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, block]
  simp [Finset.sum_ite_irrel]

theorem lifted_adj_block (j : PIdx) (X : Op (R×Qubit)) (r s : R) (a b : Qubit) :
    (X * (lifted (R:=R) j)ᴴ) (r,a) (s,b) = (block X r s * (pauli j)ᴴ) a b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    lifted, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Complex.star_def, apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, block]
  simp [Finset.sum_ite_irrel, eq_comm]

theorem lifted_conjugation (j : PIdx) (X : Op (R×Qubit))
    (r s : R) (a b : Qubit) :
    (lifted (R:=R) j * X * (lifted (R:=R) j)ᴴ) (r,a) (s,b) =
      (pauli j * block X r s * (pauli j)ᴴ) a b := by
  rw [lifted_adj_block]
  have he : block (lifted (R:=R) j*X) r s = pauli j * block X r s := by
    ext a b
    exact lifted_mul_block j X r s a b
  rw [he]

theorem pauli_amplification (p : PIdx → ℝ) (X : Op (R×Qubit)) :
    amplification (pauliChannel p) X =
      ∑ j : PIdx, (p j:ℂ) • (lifted (R:=R) j * X * (lifted (R:=R) j)ᴴ) := by
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [amplification, pauliChannel_apply, Matrix.sum_apply,
    Matrix.smul_apply, lifted_conjugation]

def ActualCP (N : QOp →ₗ[ℂ] QOp) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Op (R×Qubit)),
    X.PosSemidef → (amplification N X).PosSemidef

theorem pauli_actual_CP (p : PIdx → ℝ) (hp : Prob4 p) : ActualCP (pauliChannel p) := by
  intro R _ _ X hX
  rw [pauli_amplification]
  exact Matrix.posSemidef_sum _ (fun j _ =>
    (hX.mul_mul_conjTranspose_same (lifted (R:=R) j)).smul (Complex.zero_le_real.mpr (hp.1 j)))

#print axioms pauli_actual_CP
end
end C19
