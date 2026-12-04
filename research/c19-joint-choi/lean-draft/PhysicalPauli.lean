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

@[expose] public section
/-! Actual local Pauli maps and their normalized Choi states. -/
namespace C19
noncomputable section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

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

theorem pauli_left (j : PIdx) : (pauli j)ᴴ * pauli j = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply, Complex.I_mul_I]

theorem pauli_right (j : PIdx) : pauli j * (pauli j)ᴴ = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply, Complex.I_mul_I]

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

@[simp] theorem pauliChannel_apply (p : PIdx → ℝ) (A : QOp) :
    pauliChannel p A = ∑ j : PIdx, (p j : ℂ) • (pauli j * A * (pauli j)ᴴ) := rfl

/-- Literal normalized Choi matrix from computational input/output matrix units. -/
def normalizedChoi (N : QOp →ₗ[ℂ] QOp) : Op Letter := fun u v =>
  (1/2 : ℂ) * N (Matrix.single u.1 v.1 (1 : ℂ)) u.2 v.2

def bellRaw : Matrix Letter PIdx ℂ := fun u j => pauli j u.2 u.1

theorem bellRaw_left : bellRawᴴ * bellRaw = (2:ℂ) • (1 : Op PIdx) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [bellRaw, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.I_mul_I]

theorem bellRaw_right : bellRaw * bellRawᴴ = (2:ℂ) • (1 : Op Letter) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [bellRaw, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_two, Complex.star_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.I_mul_I]

def bellScale : ℂ := (Real.sqrt 2 : ℂ) / 2
theorem bellScale_star : star bellScale = bellScale := by
  simp [bellScale, Complex.star_def]
theorem bellScale_sq : bellScale * bellScale = 1 / 2 := by
  have h : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h' : ((Real.sqrt 2 : ℂ))^2 = (2:ℂ) := by exact_mod_cast h
  calc
    bellScale * bellScale = ((Real.sqrt 2 : ℂ)^2)/4 := by unfold bellScale; ring
    _ = 1/2 := by rw [h']; norm_num

def bell : Matrix Letter PIdx ℂ := bellScale • bellRaw

theorem bell_left : bellᴴ * bell = 1 := by
  rw [bell, Matrix.conjTranspose_smul, bellScale_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, bellScale_sq, bellRaw_left, smul_smul]
  norm_num

theorem bell_right : bell * bellᴴ = 1 := by
  rw [bell, Matrix.conjTranspose_smul, bellScale_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, bellScale_sq, bellRaw_right, smul_smul]
  norm_num

theorem pauli_unit_entry (j : PIdx) (a b c d : Qubit) :
    (pauli j * Matrix.single a c (1:ℂ) * (pauli j)ᴴ) b d =
      pauli j b a * star (pauli j d c) := by
  fin_cases a <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
      Fin.sum_univ_two]

theorem mul_diag_adj_entry {I J : Type} [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) (d : J → ℂ) (u v : I) :
    (B * Matrix.diagonal d * Bᴴ) u v = ∑ j, B u j * d j * star (B v j) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

theorem choi_pauli (p : PIdx → ℝ) :
    normalizedChoi (pauliChannel p) =
      bell * Matrix.diagonal (fun j => (p j : ℂ)) * bellᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [normalizedChoi, pauliChannel_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, pauli_unit_entry,
    mul_diag_adj_entry, bell, bellRaw,
    star_mul, bellScale_star]
  apply Finset.sum_congr rfl
  intro j _
  change (1/2:ℂ) * ((p j:ℂ) * (pauli j b a * star (pauli j d c))) =
    (bellScale * pauli j b a * (p j:ℂ)) *
      (star (pauli j d c) * bellScale)
  rw [show (bellScale * pauli j b a * (p j:ℂ)) *
      (star (pauli j d c) * bellScale) =
      (bellScale * bellScale) * ((p j:ℂ)*(pauli j b a*star (pauli j d c))) by ring,
      bellScale_sq]

def CP (N : QOp →ₗ[ℂ] QOp) : Prop := (normalizedChoi N).PosSemidef
def TP (N : QOp →ₗ[ℂ] QOp) : Prop := ∀ A, (N A).trace = A.trace
def IsCPTP (N : QOp →ₗ[ℂ] QOp) : Prop := CP N ∧ TP N

theorem pauli_CP (p : PIdx → ℝ) (hp : Prob4 p) : CP (pauliChannel p) := by
  unfold CP
  rw [choi_pauli]
  exact (Matrix.PosSemidef.diagonal (fun j => Complex.zero_le_real.mpr (hp.1 j))).mul_mul_conjTranspose_same bell

theorem pauli_trace (j : PIdx) (A : QOp) :
    (pauli j * A * (pauli j)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli_left, Matrix.one_mul]

theorem pauli_TP (p : PIdx → ℝ) (hp : Prob4 p) : TP (pauliChannel p) := by
  intro A
  simp only [pauliChannel_apply, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, pauli_trace]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hp.2]
  norm_num

theorem pauli_CPTP (p : PIdx → ℝ) (hp : Prob4 p) : IsCPTP (pauliChannel p) :=
  ⟨pauli_CP p hp, pauli_TP p hp⟩

#print axioms choi_pauli
#print axioms pauli_CPTP
end
end C19
