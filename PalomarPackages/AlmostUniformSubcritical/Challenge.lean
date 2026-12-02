module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Sum
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.TautoSet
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

end
end QMatroidConnectivity
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule Matrix
set_option linter.unusedSectionVars false
variable {E J F K:Type*}[hE:Fintype E][hDecE:DecidableEq E][hJ:Fintype J][hDecJ:DecidableEq J][hF:Field F][hK:Field K]
variable {r:ℕ}

/-- Actual image of a base-field vector under the extension-field matrix. -/
def representedVector (f:F→+*K)(a:E→Fin r→K)(u:E→F):Fin r→K :=
  (Matrix.of fun j i=>a i j) *ᵥ (f ∘ u)

def representedRank (f:F→+*K)(a:E→Fin r→K)(U:Submodule F (E→F)):ℕ :=
  finrank K (span K (representedVector f a '' (U:Set (E→F))))

end
end FulcherCoordinate

namespace PureMulti
noncomputable section
open Module
universe u
variable {F:Type u} [hFieldF:Field F] {n:ℕ}

def auRank (X:Submodule F (Fin n→F)) (k:ℕ) (U:Submodule F (Fin n→F)) : ℕ :=
  if U=X then k-1 else min k (finrank F U)
end
end PureMulti

namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F E B J:Type*} [hFieldF:Field F] [hFiniteE:Fintype E] [hFiniteB:Fintype B] [hFiniteJ:Fintype J]

def orthCode (U:Submodule F (E→F)):Submodule F (Matrix E B F) where
  carrier:= {M | ∀ u∈U,∀ b:B,∑e:E,u e*M e b=0}
  zero_mem':=by simp
  add_mem':=by
    intro M N hM hN u hu b
    change ∑ e:E,u e*(M e b+N e b)=0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,hM u hu b,hN u hu b,add_zero]
  smul_mem':=by
    intro a M hM u hu b
    change ∑ e:E,u e*(a*M e b)=0
    simp_rw [mul_left_comm (u _) a]
    rw [←Finset.mul_sum,hM u hu b,mul_zero]

def matrixCodeRank (C:Submodule F (Matrix E B F))(U:Submodule F (E→F)):ℕ:=
  finrank F C-finrank F ↥(C⊓orthCode U)
end
end PureMulti

namespace PureMulti
open Matrix Module Submodule Set
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [hFieldF:Field F] [hFieldK:Field K] {n:ℕ}

def auDotOrth (U:Submodule F (Fin n→F)):Submodule F (Fin n→F) :=
  U.dualAnnihilator.comap (dotProductEquiv F (Fin n)).toLinearMap

def auBaseSpan (f:F→+*K) (U:Submodule F (Fin n→F)) : Submodule K (Fin n→K) :=
  span K ((fun u:Fin n→F=>f∘u) '' (U:Set (Fin n→F)))

def auVectorRank (f:F→+*K) (C:Submodule K (Fin n→K)) (U:Submodule F (Fin n→F)):ℕ :=
  finrank K C-finrank K ↥(C⊓auDotOrth (auBaseSpan f U))
end
end PureMulti

namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u}[hF:Field F][hFinite:Finite F]{n m k:ℕ}

def auMatrixRepresentable (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  ∃ C:Submodule F (Matrix (Fin n) (Fin m) F),∀U,matrixCodeRank C U=m*auRank X k U

def auVectorRepresentableAt (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  ∃ (K:Type)(hK:Field K),letI _hField:Field K:=hK
  ∃ (hA:Algebra F K),letI _hAlgebra:Algebra F K:=hA
  ∃ (hD:FiniteDimensional F K),letI _hDim:FiniteDimensional F K:=hD
  finrank F K=m ∧ ∃ C:Submodule K (Fin n→K),∀U,auVectorRank (algebraMap F K) C U=auRank X k U

def auPurelyMultilinear (X:Submodule F (Fin n→F))(k m:ℕ):Prop:=
  1<m∧auMatrixRepresentable X k m∧¬auVectorRepresentableAt X k m

theorem alfarano_degen_open_question_c (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hk:0<k)(hk':k<n):
    QMatroidConnectivity.QRank (auRank X k) ∧
      (auMatrixRepresentable X k (n-1) ↔ k=1∨k=n-1) ∧
      ¬auPurelyMultilinear X k (n-1):= by sorry

theorem au_subcritical_classification (X:Submodule F (Fin n→F))(hX:finrank F X=k)
    (hk:0<k)(hk':k<n)(hm:0<m)(hmn:m<n):
    (auMatrixRepresentable X k m↔m=n-1∧(k=1∨k=n-1)) ∧
      ¬auPurelyMultilinear X k m:= by sorry


end
end PureMulti
