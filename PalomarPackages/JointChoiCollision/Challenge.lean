module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
namespace C19.Registry
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

abbrev Qubit := Fin 2
abbrev PIdx := Fin 4
abbrev Letter := Qubit × Qubit
abbrev Op (I : Type) := Matrix I I ℂ
abbrev QOp := Op Qubit

def pauli (j : PIdx) : QOp := fun a b =>
  if j = 0 then if a = b then 1 else 0
  else if j = 1 then if a = b then 0 else 1
  else if j = 2 then if a = b then 0 else if a = 0 then -Complex.I else Complex.I
  else if a = b then if a = 0 then 1 else -1 else 0

def Prob4 (p : PIdx → ℝ) : Prop := (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1
def FullProb4 (p : PIdx → ℝ) : Prop := Prob4 p ∧ ∀ j, 0 < p j

/-- Actual linear Pauli mixture on complex matrices. -/
def pauliChannel (p : PIdx → ℝ) : QOp →ₗ[ℂ] QOp where
  toFun A := ∑ j : PIdx, (p j : ℂ) • (pauli j * A * (pauli j)ᴴ)
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' t A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Finset.smul_sum,
      RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (p j : ℂ) t]

def normalizedChoi (N : QOp →ₗ[ℂ] QOp) : Op Letter := fun u v =>
  (1/2 : ℂ) * N (Matrix.single u.1 v.1 (1 : ℂ)) u.2 v.2

def CP (N : QOp →ₗ[ℂ] QOp) : Prop := (normalizedChoi N).PosSemidef
def TP (N : QOp →ₗ[ℂ] QOp) : Prop := ∀ A, (N A).trace = A.trace
def IsCPTP (N : QOp →ₗ[ℂ] QOp) : Prop := CP N ∧ TP N

abbrev Words (h : ℕ) := Fin h → Letter
abbrev Hidden (h : ℕ) := Fin h → PIdx

def jointChoi {h : ℕ} (p : Fin h → PIdx → ℝ) : Op (Words h) := fun u v =>
  ∏ i, normalizedChoi (pauliChannel (p i)) (u i) (v i)

section
variable {R : Type} [Fintype R] [DecidableEq R]

def block (X : Op (R×Qubit)) (r s : R) : QOp := fun a b => X (r,a) (s,b)
def amplification (N : QOp →ₗ[ℂ] QOp) (X : Op (R×Qubit)) : Op (R×Qubit) := fun u v =>
  N (block X u.1 v.1) u.2 v.2

def ActualCP (N : QOp →ₗ[ℂ] QOp) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Op (R×Qubit)),
    X.PosSemidef → (amplification N X).PosSemidef

end

section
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

end

/-- Literal original physical joint-collision statement. Every condition is
part of the result: local CPTP and arbitrary-reference CP, full-rank joint
normalized Choi states, unequal purity, and equality of complete Born laws. -/
def JointPhysicalCollision (h:ℕ) : Prop :=
  ∃ p p' : Fin h→PIdx→ℝ,
    (∀ i,FullProb4 (p i) ∧ FullProb4 (p' i)) ∧
    (∀ i,IsCPTP (pauliChannel (p i)) ∧ IsCPTP (pauliChannel (p' i))) ∧
    (∀ i,ActualCP (pauliChannel (p i)) ∧ ActualCP (pauliChannel (p' i))) ∧
    (∀ i,(normalizedChoi (pauliChannel (p i))).PosDef ∧
      (normalizedChoi (pauliChannel (p' i))).PosDef) ∧
    (∀ i, i.val≠0→p i=p' i) ∧
    (jointChoi p).PosDef ∧ (jointChoi p').PosDef ∧
    (jointChoi p).trace=1 ∧ (jointChoi p').trace=1 ∧
    bornLaw (jointChoi p) Set.univ=1 ∧ bornLaw (jointChoi p') Set.univ=1 ∧
    (jointChoi p*jointChoi p).trace.re < (jointChoi p'*jointChoi p').trace.re ∧
    bornLaw (jointChoi p)=bornLaw (jointChoi p')

end
end C19.Registry

namespace C19
theorem palomar_main_result (h:ℕ) (hh:2 ≤ h) :
    Registry.JointPhysicalCollision h := by
  sorry
end C19
