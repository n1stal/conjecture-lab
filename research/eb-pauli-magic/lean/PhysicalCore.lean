import Walsh
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace EBMagic
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
abbrev Op := Matrix G G ℂ
abbrev Ket := G → ℂ
noncomputable def ketNorm (v:Ket) : ℝ := ∑ i, Complex.normSq (v i)
noncomputable def outer (v w:Ket) : Op := fun i j=>v i * star (w j)
noncomputable def pure (v:Ket) : Op := outer v v
noncomputable def overlap (v w:Ket):ℂ := ∑ i,star (v i)*w i
noncomputable def tracePair (A B:Op):ℂ := ∑ i,∑ j,A i j*B j i
lemma tracePair_eq (A B:Op) : tracePair A B = Matrix.trace (A*B) := by
  simp [tracePair,Matrix.trace,Matrix.diag,Matrix.mul_apply]
/-- The actual raw tensor Pauli X_x Z_z, with computational basis indexed by F₂⁷. -/
noncomputable def raw (x z:G) : Op := fun i j=> if i=j+x then (ch z j:ℂ) else 0
end EBMagic
