module
public import MatrixCodeModel
public import QRepresentation
@[expose] public section
namespace PureMulti
noncomputable section
open Module
universe u
variable {F:Type u} [hFieldF:Field F] {n:ℕ}

/-- The rank-k almost-uniform q-matroid with exceptional k-dimensional space X. -/
def auRank (X:Submodule F (Fin n→F)) (k:ℕ) (U:Submodule F (Fin n→F)) : ℕ :=
  if U=X then k-1 else min k (finrank F U)

end
end PureMulti
