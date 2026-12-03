module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def dyad (u v : J→ℂ) : Matrix J J ℂ := vecMulVec u (star v)
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def prodVec (x:A→ℂ) (y:B→ℂ) : A×B→ℂ := fun p=>x p.1*y p.2
def purity {K : Type*} [Fintype K] (X : Matrix K K ℂ) := (X*X).trace.re
end
end PPTBoundary
namespace QubitCollar
noncomputable section
variable {K:Type*} [Fintype K] [DecidableEq K]
def eFrob (X:Matrix K K ℂ):ℝ:=∑i,∑j,‖X i j‖^2
end
end QubitCollar
open PPTBoundary QubitCollar
namespace SchmidtTwo
noncomputable section
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]
abbrev Mat(A B:Type*):=Matrix (A×B) (A×B) ℂ
def rankK(k:ℕ)(z:A×B→ℂ):Prop:=
  ∃a:Fin k→A→ℂ,∃b:Fin k→B→ℂ,z=∑i,prodVec (a i) (b i)
end
end SchmidtTwo
open SchmidtTwo
namespace SchmidtK
noncomputable section
variable {A B : Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
def schmidtK (k:ℕ)(X:Mat A B):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃z:Fin N→A×B→ℂ,
    (∀i,0≤w i)∧(∀i,rankK k (z i))∧X=∑i,w i •dyad (z i) (z i)
end
end SchmidtK

namespace HildebrandPhysical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Transpose only the first physical factor, in the product basis. -/
def pt (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := fun p q => X (q.1,p.2) (p.1,q.2)
end
end HildebrandPhysical

namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def ses (H : Matrix J J ℂ) (x y : J→ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)
end
end PPTBoundary

namespace SchmidtTwo
noncomputable section
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]
def mass (x:K→ℂ):ℝ:=∑i,normSq (x i)
end
end SchmidtTwo
