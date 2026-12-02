module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
namespace QHit
open scoped BigOperators
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
abbrev Rows {m:ℕ} (U:Fin m→Submodule K V) := ∀ i:Fin m, U i
noncomputable instance rowsFintype {m:ℕ} (U:Fin m→Submodule K V) : Fintype (Rows U) :=
  Fintype.ofFinite _
def spanRows {m:ℕ} {U:Fin m→Submodule K V} (a:Rows U) : Submodule K V :=
  Submodule.span K (Set.range (fun i => (a i:V)))
noncomputable def rowRank {m:ℕ} {U:Fin m→Submodule K V} (a:Rows U) : ℕ :=
  Module.finrank K (spanRows a)
end QHit
