module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix
namespace FiniteQuantumNoUnit
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- Actual Schmidt-diagonal pure bipartite ket.  All amplitudes are real
(the complex local bases absorb arbitrary phases).  It need not first
be normalized; the actual Born table divides by its squared norm. -/
def diagonalKet {I:Type} [DecidableEq I] (amp:I→ℝ) (i j:I) : ℂ :=
  if i=j then (amp i:ℂ) else 0

def diagBorn {I:Type} [Fintype I] [DecidableEq I]
    (amp:I→ℝ) (A B:Matrix I I ℂ) : ℝ :=
  (∑ i:I,∑ j:I,∑ k:I,∑ l:I,
    star (diagonalKet amp i j)*A i k*B j l*diagonalKet amp k l).re /
      (∑ i:I,(amp i)^2)

theorem diagKet_norm {I:Type} [Fintype I] [DecidableEq I] (amp:I→ℝ) :
    (∑ i:I,∑ j:I,Complex.normSq (diagonalKet amp i j)) =
      ∑ i:I,(amp i)^2 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [diagonalKet,Complex.normSq_apply,pow_two]
  · intro j hj hne
    simp [diagonalKet,Ne.symm hne]
  · simp

theorem diagBorn_contract {I:Type} [Fintype I] [DecidableEq I]
    (amp:I→ℝ) (A B:Matrix I I ℂ) :
    diagBorn amp A B =
      (∑ i:I,∑ k:I,(amp i:ℂ)*A i k*B i k*(amp k:ℂ)).re /
        (∑ i:I,(amp i)^2) := by
  unfold diagBorn
  have hl (i j k:I) :
      (∑ l:I,star (diagonalKet amp i j)*A i k*B j l*diagonalKet amp k l) =
      star (diagonalKet amp i j)*A i k*B j k*(amp k:ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp [diagonalKet]
    · intro l hmem hne
      simp [diagonalKet,Ne.symm hne]
    · simp
  have hj (i:I) :
      (∑ j:I,∑ k:I,star (diagonalKet amp i j)*A i k*B j k*(amp k:ℂ)) =
      ∑ k:I,(amp i:ℂ)*A i k*B i k*(amp k:ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [diagonalKet,Complex.star_def]
    · intro j hmem hne
      simp [diagonalKet,Ne.symm hne]
    · simp
  simp_rw [hl,hj]

#print axioms diagBorn_contract
end FiniteQuantumNoUnit
