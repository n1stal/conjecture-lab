module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
namespace QMatroidConnectivity
open Module Submodule Classical
noncomputable section
open Module Submodule Classical
variable {F V:Type*} [hF : Field F] [hA : AddCommGroup V] [hM : Module F V] [hD : FiniteDimensional F V]
abbrev dim (A:Submodule F V) : ℕ := Module.finrank F A
structure QRank (r:Submodule F V→ℕ) : Prop where
  bounded : ∀ A, r A ≤ dim A
  monotone : Monotone r
  submodular : ∀A B,r (A ⊔ B)+r (A ⊓ B) ≤ r A+r B

def QIndependent (r:Submodule F V→ℕ)(A:Submodule F V) : Prop := r A=dim A

end
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

def QBasis (r:Submodule F V→ℕ) (B:Submodule F V) : Prop := QIndependent r B ∧ dim B=r ⊤
def barNullity (r:Submodule F V→ℕ) (X:Submodule F V) : ℕ :=
  sInf {n:ℕ | ∃ B,QBasis r B ∧ dim (B⊓X)=n}


end
noncomputable section
variable {F V I:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V] [hI:Fintype I] [hDec:DecidableEq I]

def avoidIntersection (X:I→Submodule F V) (J:Finset I) : Submodule F V := J.inf X
def QTransversal (X:I→Submodule F V) (T:Submodule F V) : Prop :=
  dim T=Fintype.card I ∧
    ∀ b:Basis (Fin (Fintype.card I)) F T, ∃ f:I→Fin (Fintype.card I),
      Function.Injective f ∧ ∀ i,(b (f i)).val∉X i


end
noncomputable section
variable {F V I:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V] [hI:Fintype I]

/-- Saaltink's Conjecture 1 with the literal basis-intersection nullity and
every-basis avoiding transversal. -/
theorem saaltink_qrado {r:Submodule F V→ℕ}(hr:QRank r) (X:I→Submodule F V) :
    (∃ T,QTransversal X T ∧ QIndependent r T) ↔
      ∀ J:Finset I,barNullity r (avoidIntersection X J)+J.card≤barNullity r ⊤ := by
  sorry
end
end QMatroidConnectivity
