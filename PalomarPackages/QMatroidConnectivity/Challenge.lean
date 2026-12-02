module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace QMatroidConnectivity
noncomputable section
open Module
variable {F V:Type*} [hF : Field F] [hA : AddCommGroup V] [hM : Module F V] [hD : FiniteDimensional F V]
abbrev dim (A:Submodule F V) : ℕ := Module.finrank F A
structure QRank (r:Submodule F V→ℕ) : Prop where
  bounded : ∀ A, r A ≤ dim A
  monotone : Monotone r
  submodular : ∀A B,r (A ⊔ B)+r (A ⊓ B) ≤ r A+r B

def QIndependent (r:Submodule F V→ℕ)(A:Submodule F V) : Prop := r A=dim A
def QCircuit (r:Submodule F V→ℕ)(C:Submodule F V) : Prop := r C<dim C ∧ ∀ A<C,QIndependent r A
def rel (r:Submodule F V→ℕ)(x y:{A:Submodule F V // dim A=1}) : Prop := x=y ∨ ∃ C,QCircuit r C ∧ x.val≤C ∧ y.val≤C

def dualRank (B:LinearMap.BilinForm F V)(r:Submodule F V→ℕ)(A:Submodule F V):ℕ :=
  dim A+r (B.orthogonal A)-r ⊤

end
section
noncomputable section
abbrev F := ZMod 2
abbrev V := Fin 4→F
def standardDot : LinearMap.BilinForm F V := dotProductBilin F F

theorem ceria_jurrius_conjecture54_false :
    ∃ r:Submodule F V→ℕ, QRank r ∧ QRank (dualRank standardDot r) ∧
      ¬ Equivalence (rel r) ∧ ¬ Equivalence (rel (dualRank standardDot r)) := by sorry
end
end
end QMatroidConnectivity
