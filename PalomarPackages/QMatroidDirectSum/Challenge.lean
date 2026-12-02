module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Sum
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Preorder.Finite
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

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity
universe u v w
variable {F:Type u} {E1:Type v} {E2:Type w}
variable [hF:Field F] [hE1:Fintype E1] [hE2:Fintype E2]
variable [hDec1:DecidableEq E1] [hDec2:DecidableEq E2]


def representedRank {K:Type u}[hK:Field K]{r:ℕ}(f:F→+*K)(a:E1→Fin r→K)
    (U:Submodule F (E1→F)):ℕ := FulcherCoordinate.representedRank f a U
end
end QFreeProduct

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u} [hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {r1 r2:ℕ}


def inputSplit : (E1⊕E2→F)≃ₗ[F] (E1→F)×(E2→F) :=
  LinearEquiv.sumArrowLequivProdArrow E1 E2 F F
end
end QFreeProduct

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F V W:Type*}[hFieldF:Field F][hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]


def firstProj (X:Submodule F (V×W)):Submodule F V:=X.map (LinearMap.fst F V W)

def secondProj (X:Submodule F (V×W)):Submodule F W:=X.map (LinearMap.snd F V W)

def candidate (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (U X:Submodule F (V×W)):ℕ :=
  dim U-dim X+r (firstProj X)+s (secondProj X)

def directRank (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)(U:Submodule F (V×W)):ℕ :=
  sInf {k:ℕ|∃X≤U,k=candidate r s U X}
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V : Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]


def LinearlyRich (X:Set V):Prop :=
  ∀ L:Finset (V→ₗ[K]K), (∀ l∈L,∃ x∈X,l x≠0) → ∃ x∈X,∀ l∈L,l x≠0
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V : Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]


def LinearComponentCover (X:Set V)(C:Finset (Submodule K V)):Prop :=
  (∀L∈C,span K (X∩(L:Set V))=L ∧ LinearlyRich (K:=K) (X∩(L:Set V))) ∧
  ∀x∈X,∃L∈C,x∈L
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V:Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]


def ReducedComponentCover (X:Set V)(C:Finset (Submodule K V)):Prop :=
  LinearComponentCover X C ∧ ∀L∈C,∀M∈C,L≤M→M≤L
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module Matrix QFreeProduct QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]
variable {f:F→+*K} {r s:ℕ}


abbrev RowFeature (K V:Type*) (r:ℕ) := (Fin r→V)→K

def rowFeature (A:V→ₛₗ[f](Fin r→K)):RowFeature K V r :=
  fun p=>∏i:Fin r,A (p i) i

abbrev RowIndex (r s:ℕ) := Fin r⊕Fin s

def leftTuple (v:RowIndex r s→V×W)(π:Equiv.Perm (RowIndex r s)):Fin r→V :=
  fun i=>(v (π (Sum.inl i))).1

def rightTuple (v:RowIndex r s→V×W)(π:Equiv.Perm (RowIndex r s)):Fin s→W :=
  fun i=>(v (π (Sum.inr i))).2

def mixedForm (v:RowIndex r s→V×W) :
    RowFeature K V r→ₗ[K]RowFeature K W s→ₗ[K]K :=
  LinearMap.mk₂ K
    (fun x y=>∑π:Equiv.Perm (RowIndex r s),
      ((Equiv.Perm.sign π:ℤˣ):ℤ) • (x (leftTuple v π)*y (rightTuple v π)))
    (by intro x x' y; simp [Pi.add_apply,add_mul,smul_add,Finset.sum_add_distrib])
    (by intro c x y; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,zsmul_eq_mul]; apply Finset.sum_congr rfl; intro i hi; ring)
    (by intro x y y'; simp [Pi.add_apply,mul_add,smul_add,Finset.sum_add_distrib])
    (by intro c x y; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,zsmul_eq_mul]; apply Finset.sum_congr rfl; intro i hi; ring)
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]
variable (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ)


abbrev BasisTest (r:Submodule F V→ℕ)(s:Submodule F W→ℕ):Type _ :=
  {v:RowIndex (r ⊤) (s ⊤)→V×W //
    directRank r s (span F (range v))=r ⊤+s ⊤}
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable {f:F→+*K} {n:ℕ}


def factorTestMatrix (A:V→ₛₗ[f](Fin n→K))(v:Fin n→V):Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j=>A (v i) j
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]


def equationFeatures (f:F→+*K)(r:Submodule F V→ℕ):Set (RowFeature K V (r ⊤)):=
  {x|∃A:V→ₛₗ[f](Fin (r ⊤)→K),
    (∀v:Fin (r ⊤)→V,(factorTestMatrix A v).det≠0 ↔ r (span F (range v))=r ⊤) ∧
    x=rowFeature A}
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {E E1 E2:Type*}[hFiniteE:Fintype E][hDecE:DecidableEq E]
variable [hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]
variable {f:F→+*K}{n:ℕ}

variable [hFiniteF:Fintype F]

def SourceMatrixRep (f:F→+*K)(r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ):Prop :=
  ∃n:ℕ,∃A:E1⊕E2→Fin n→K,
    ∀U:Submodule F ((E1→F)×(E2→F)),
      representedRank f A (U.comap inputSplit.toLinearMap)=directRank r s U
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]

variable [hFiniteF:Fintype F]
variable {E1 E2:Type*}[hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]

def FiniteSourceRep (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ):Prop :=
  ∃ (K:Type u) (hK:Field K), letI : Field K:=hK
    Finite K ∧ ∃ f:F→+*K,SourceMatrixRep f r s
end
end QDirectSum

namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K]
variable {V W:Type*}[hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]

def coverCompatible (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (C:Finset (Submodule K (RowFeature K V (r ⊤))))
    (D:Finset (Submodule K (RowFeature K W (s ⊤)))):Prop :=
  ∃L∈C,∃M∈D,∀v:BasisTest r s,∃x∈L,∃y∈M,mixedForm v.val x y≠0

variable [hFiniteF:Fintype F]
variable {E1 E2:Type*}[hFiniteE1:Fintype E1][hDecE1:DecidableEq E1][hFiniteE2:Fintype E2][hDecE2:DecidableEq E2]

theorem gluesing_luerssen_jany_open_problem_3_10a
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    ∃ (C:Finset (Submodule (AlgebraicClosure F)
      (RowFeature (AlgebraicClosure F) (E1→F) (r ⊤))))
      (D:Finset (Submodule (AlgebraicClosure F)
      (RowFeature (AlgebraicClosure F) (E2→F) (s ⊤)))),
      ReducedComponentCover (equationFeatures (algebraMap F (AlgebraicClosure F)) r) C ∧
      ReducedComponentCover (equationFeatures (algebraMap F (AlgebraicClosure F)) s) D ∧
      (FiniteSourceRep r s ↔ coverCompatible r s C D) := by sorry

theorem source_matrix_finite_cover_iff (f:F→+*K)
    (r:Submodule F (E1→F)→ℕ)(s:Submodule F (E2→F)→ℕ)(hr:QRank r)(hs:QRank s):
    ∃ (C:Finset (Submodule K (RowFeature K (E1→F) (r ⊤))))
      (D:Finset (Submodule K (RowFeature K (E2→F) (s ⊤)))),
      ReducedComponentCover (equationFeatures f r) C ∧
      ReducedComponentCover (equationFeatures f s) D ∧
      (SourceMatrixRep f r s ↔ coverCompatible r s C D) := by sorry


end
end QDirectSum
