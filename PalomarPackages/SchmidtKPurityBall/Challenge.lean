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

namespace SchmidtK
noncomputable section
variable {A B : Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- The large-k branch, including every finite index type. -/
theorem PSD_SNk_of_dim (X:Mat A B)(hx:X.PosSemidef)(k:ℕ)
    (hk:Fintype.card (A×B)≤k):schmidtK k X:=by sorry

/-- Universal PSD-relative squared Frobenius radius k. -/
theorem schmidtK_frobenius_radius (k:ℕ)(hk:1≤k)(X:Mat A B)
    (hx:X.PosSemidef)(hf:eFrob (X-1)≤(k:ℝ)):schmidtK k X:=by sorry

/-- Absolute Schmidt number at most k from purity 1/(D-k), D>k. -/
theorem absolute_schmidtK_purity_ball (k:ℕ)(hk:1≤k)(X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:(k:ℝ)<(Fintype.card (A×B):ℝ))
    (hp:purity X≤((Fintype.card (A×B):ℝ)-(k:ℝ))⁻¹):
    ∀U:unitary (Mat A B),schmidtK k ((U:Mat A B)*X*(U:Mat A B)ᴴ):=by sorry
end
end SchmidtK

open SchmidtK
namespace SchmidtCollar
noncomputable section

theorem strict_schmidt_radius(k:ℕ)(hk:2≤k):
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→
      eFrob (X-1)≤(k:ℝ)+e→schmidtK k X:=by sorry

theorem strict_absolute_schmidt_purity(k:ℕ)(hk:2≤k):
    ∃e:ℝ,0<e∧∀(m n:ℕ)(X:Mat (Fin m) (Fin n)),X.PosSemidef→X.trace=1→
      ((k:ℝ)+e)<(Fintype.card (Fin m×Fin n):ℝ)→
      purity X≤((Fintype.card (Fin m×Fin n):ℝ)-((k:ℝ)+e))⁻¹→
      ∀U:unitary (Mat (Fin m) (Fin n)),schmidtK k ((U:Mat (Fin m) (Fin n))*X*(U:Mat (Fin m) (Fin n))ᴴ):=by sorry

end
end SchmidtCollar
