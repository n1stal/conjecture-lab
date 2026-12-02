module
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace Recski
open Set
noncomputable section
variable {E K V:Type*} [Field K] [AddCommGroup V] [Module K V]
def VectorRepresents (M:Matroid E) (v:E→V) : Prop :=
  M.E=Set.univ ∧ ∀X:Set E,M.Indep X ↔ LinearIndepOn K v X

def Binary (M:Matroid E):Prop :=
  ∃ r:ℕ,∃v:E→Fin r→ZMod 2,VectorRepresents (K:=ZMod 2) M v

def UnionOf (M M₁ M₂:Matroid E):Prop :=
  M.E=Set.univ ∧ ∀ X:Set E,M.Indep X ↔
    ∃ A B:Set E,Disjoint A B ∧ A∪B=X ∧ M₁.Indep A ∧ M₂.Indep B

end
end Recski
