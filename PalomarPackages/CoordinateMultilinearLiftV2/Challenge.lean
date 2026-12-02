module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card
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
def gap (A S:Submodule F V) : ℕ := dim A-dim (A⊓S)
end
end QMatroidConnectivity

namespace FulcherCoord
open Module Submodule QMatroidConnectivity Classical
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

def QFlat (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  ∀ L:Submodule F V, dim L=1 → ¬ L≤A → r A<r (A⊔L)

def QCyclic (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  ∀ B<A, dim B+1=dim A → r B=r A

def QCyclicFlat (r:Submodule F V→ℕ) (A:Submodule F V) : Prop :=
  QFlat r A ∧ QCyclic r A
end
end FulcherCoord

namespace FulcherCoord
open Matroid Set Classical
noncomputable section
variable {E:Type*} [hE:Finite E]

def MCyclic (M:Matroid E) (S:Set E) : Prop :=
    ∀ e∈S,∃ C⊆S,M.IsCircuit C ∧ e∈C

def MCyclicFlat (M:Matroid E) (S:Set E) : Prop :=
    M.IsFlat S ∧ MCyclic M S

abbrev mrank (M:Matroid E) (S:Set E) : ℕ := (M.eRk S).toNat
end
end FulcherCoord

namespace FulcherCoord
open Module Submodule Matroid Set Classical QMatroidConnectivity
noncomputable section
variable {F E:Type*} [hF:Field F] [hE:Fintype E]

def coord (S:Set E) : Submodule F (E→F) := Pi.spanSubset F S

def CoordinateCorresponds (r:Submodule F (E→F)→ℕ) (M:Matroid E) : Prop :=
  M.E=Set.univ ∧
    (∀ S,MCyclicFlat M S→QCyclicFlat r (coord (F:=F) S) ∧ r (coord S)=mrank M S) ∧
    (∀ A,QCyclicFlat r A→∃ S,MCyclicFlat M S ∧ A=coord (F:=F) S ∧ r A=mrank M S)
end
end FulcherCoord

namespace FulcherCoordinate
noncomputable section
open Set Matroid Module Submodule
set_option linter.unusedSectionVars false
variable {E K : Type*} [hE:Fintype E] [hDE:DecidableEq E] [hK:Field K]
def nrank (M:Matroid E)(X:Set E):ℕ := (M.eRk X).toNat
end
end FulcherCoordinate

namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F E B J:Type*} [hFieldF:Field F] [hFiniteE:Fintype E] [hFiniteB:Fintype B] [hFiniteJ:Fintype J]

/-- Matrices whose column space lies in the ordinary dot-product annihilator of U. -/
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
open Matrix Module Submodule Set Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J B R:Type*} [hK:Field K] [hE:Fintype E] [hJ:Fintype J] [hB:Fintype B] [hR:Fintype R]
variable [hDE:DecidableEq E] [hDB:DecidableEq B]

def blockCols (A:E→Matrix R B K)(S:Finset E):Matrix R (↥S×B) K:=fun i eb=>A eb.1 i eb.2
end
end PureMulti

namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti
set_option linter.unusedSectionVars false
variable {E B R K:Type*} [hE:Fintype E] [hDE:DecidableEq E] [hB:Fintype B] [hDB:DecidableEq B]
variable [hR:Fintype R] [hK:Field K]

def BlockRepresents (M:Matroid E)(A:E→Matrix R B K):Prop:=
  M.E=Set.univ ∧ ∀S:Finset E,(blockCols A S).rank=Fintype.card B*nrank M (S:Set E)
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

def ClassicalMultiRep (F:Type*) [hFF:Field F] (M:Matroid E):Prop :=
  ∃ m r:ℕ,0<m ∧ ∃ A:E→Matrix (Fin r) (Fin m) F,BlockRepresents M A

def QMultiRep (rQ:Submodule F (E→F)→ℕ):Prop:=
  ∃ m:ℕ,0<m ∧ ∃ C:Submodule F (Matrix E (Fin m) F),
    ∀ U:Submodule F (E→F),matrixCodeRank C U=m*rQ U
theorem coordinate_multilinear_iff [hFinite:Fintype F]
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M):
    QMultiRep rQ ↔ ClassicalMultiRep F M := by
  sorry
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E R B:Type*} [hF:Field F] [hE:Fintype E] [hDE:DecidableEq E]
variable [hR:Fintype R] [hB:Fintype B] [hDB:DecidableEq B]

def pavingRank (k:ℕ)(H:Finset (Finset E))(S:Finset E):ℕ :=
  if S∈H then k-1 else min k S.card

def qPavingRank (k:ℕ)(H:Finset (Finset E))(U:Submodule F (E→F)):ℕ :=
  if ∃ S∈H,U=coord (F:=F) (S:Set E) then k-1 else min k (finrank F U)
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
set_option linter.unusedSectionVars false
def vamosH:Finset (Finset (Fin 8)):=
  {{0,1,2,3},{0,3,4,5},{1,2,4,5},{0,3,6,7},{1,2,6,7}}
variable {K:Type*}[hK:Field K]
theorem vamos_q_not_multilinear (m:ℕ)(hm:0<m)(C:Submodule K (Matrix (Fin 8) (Fin m) K))
    (hC:∀U:Submodule K (Fin 8→K),matrixCodeRank C U=m*qPavingRank 4 vamosH U):False := by
  sorry
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
set_option linter.unusedSectionVars false
def fanoH:Finset (Finset (Fin 7)):=
  {{0,1,3},{1,2,4},{2,3,6},{0,4,6},{1,5,6},{3,4,5},{0,2,5}}
def nonfanoH:Finset (Finset (Fin 7)):=fanoH.erase {3,4,5}
variable {K:Type*}[hK:Field K]
theorem fano_q_not_multilinear (h2:(2:K)≠0)(m:ℕ)(hm:0<m)(C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 fanoH U):False := by
  sorry
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
variable {K:Type*}[hK:Field K]
theorem nonfano_q_not_multilinear_any_line (h2:(2:K)=0)(m:ℕ)(hm:0<m)
    (L:Finset (Fin 7))(hL:L∈fanoH)
    (C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 (fanoH.erase L) U):False := by
  sorry
end
end CoordinateMulti

namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

def liftRank (M:Matroid E)(U:Submodule F (E→F)):ℕ :=
  sInf (Set.range (fun S:Set E => mrank M S+gap U (coord (F:=F) S)))

theorem liftRank_qrank (M:Matroid E):QRank (liftRank (F:=F) M):=by sorry

theorem liftRank_coordinate (M:Matroid E)(S:Set E):
    liftRank (F:=F) M (coord S)=mrank M S:=by sorry

theorem liftRank_coordinateCorresponds (M:Matroid E)(hM:M.E=Set.univ):
    CoordinateCorresponds (liftRank (F:=F) M) M:=by sorry

theorem liftRank_multilinear_iff [hFinite:Fintype F](M:Matroid E)(hM:M.E=Set.univ):
    QMultiRep (liftRank (F:=F) M) ↔ ClassicalMultiRep F M :=by sorry
end
end CoordinateMulti
