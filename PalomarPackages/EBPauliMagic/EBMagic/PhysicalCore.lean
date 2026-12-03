module

public import EBMagic.Walsh
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace EBMagic
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
noncomputable def overlap (v w:Ket):ℂ := ∑ i,star (v i)*w i
noncomputable def tracePair (A B:Op):ℂ := ∑ i,∑ j,A i j*B j i
lemma tracePair_eq (A B:Op) : tracePair A B = Matrix.trace (A*B) := by
  simp [tracePair,Matrix.trace,Matrix.diag,Matrix.mul_apply]
end EBMagic
