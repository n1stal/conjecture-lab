module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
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
def npBadSets : Finset (Finset (Fin 9)) :=
  {{0,1,2},{0,5,7},{0,4,6},{1,3,6},{1,5,8},{2,3,7},{2,4,8},{3,4,5}}
end PureMulti
namespace PureMulti
def npBad (s : Finset (Fin 9)) : Prop := s ∈ npBadSets
instance (s : Finset (Fin 9)) : Decidable (npBad s) := inferInstanceAs (Decidable (s ∈ npBadSets))
def npRank (s : Finset (Fin 9)) : ℕ := if npBad s then 2 else min s.card 3
end PureMulti

namespace PureMulti
open Set Submodule Module Matrix Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {F:Type*} [hFieldF:Field F]

def coordSpace (S:Finset (Fin 9)):Submodule F (Fin 9→F):=Pi.spanSubset F (S:Set (Fin 9))

def badSpace (U:Submodule F (Fin 9→F)):Prop:=∃ S:Finset (Fin 9),npBad S∧U=coordSpace S

def npQRank (U:Submodule F (Fin 9→F)):ℕ:=if badSpace U then 2 else min (finrank F U) 3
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
open Set Submodule Module Matrix
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [hFieldF:Field F] [hFieldK:Field K]

def vectorOrthCode (f:F→+*K) (U:Submodule F (Fin 9→F)) : Submodule K (Fin 9→K) where
  carrier := {x | ∀ u∈U,∑ i:Fin 9,f (u i)*x i=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u hu
    change (∑ i:Fin 9,f (u i)*(x i+y i))=0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,hx u hu,hy u hu,add_zero]
  smul_mem' := by
    intro a x hx u hu
    change (∑ i:Fin 9,f (u i)*(a*x i))=0
    simp_rw [mul_left_comm (f _) a]
    rw [←Finset.mul_sum,hx u hu,mul_zero]

def vectorCodeRank (f:F→+*K) (C:Submodule K (Fin 9→K)) (U:Submodule F (Fin 9→F)) : ℕ :=
  finrank K C-finrank K ↥(C⊓vectorOrthCode f U)
end
end PureMulti

namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u} [hF:Field F] [hFinite:Finite F]

def matrixMultilinear (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  ∃C:Submodule F (Matrix (Fin 9) (Fin m) F),∀U,matrixCodeRank C U=m*r U
end
end PureMulti

namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F:Type u} [hF:Field F] [hFinite:Finite F]

def vectorRepresentableAt (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  ∃ (K:Type u)(hK:Field K), letI _hField:Field K:=hK
  ∃ (f:F→+*K), letI _hAlgebra:Algebra F K:=f.toAlgebra
  ∃ (hDim:FiniteDimensional F K), letI _hFD:FiniteDimensional F K:=hDim
  finrank F K=m ∧ ∃ C:Submodule K (Fin 9→K),∀U,vectorCodeRank f C U=r U

def purelyMultilinear (r:Submodule F (Fin 9→F)→ℕ)(m:ℕ):Prop:=
  1<m ∧ matrixMultilinear r m ∧ ¬vectorRepresentableAt r m

theorem alfarano_degen_open_question_a :
    ∃ r:Submodule F (Fin 9→F)→ℕ,QMatroidConnectivity.QRank r ∧
      ∃ m:ℕ,purelyMultilinear r m:= by sorry

theorem alfarano_degen_open_question_b :
    QMatroidConnectivity.QRank (npQRank (F:=F)) ∧
    ∃m:ℕ,9≤m ∧ purelyMultilinear (npQRank (F:=F)) m := by sorry


theorem alfarano_degen_uniform_width_168 :
    QMatroidConnectivity.QRank (npQRank (F:=F)) ∧
    purelyMultilinear (npQRank (F:=F)) 168 := by sorry


end
end PureMulti
