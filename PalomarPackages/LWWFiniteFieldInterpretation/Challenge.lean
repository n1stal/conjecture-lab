module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace LWWFieldClaim
open Finset Submodule Module
open scoped BigOperators
noncomputable section
open Classical
set_option linter.unusedSectionVars false

abbrev NestedChain (E:Type*) (k:ℕ) := {C:Fin k→Finset E // Monotone C}
instance nestedChainFintype {E:Type*} [hE:Fintype E] (k:ℕ) : Fintype (NestedChain E k) := by
  exact Fintype.ofFinite _

variable {E F W:Type*} [hE:Fintype E] [hDec:DecidableEq E] [hFField:Field F] [hF:Fintype F]
variable [hAdd:AddCommGroup W] [hModule:Module F W] [hFin:Module.Finite F W]

def Represents (M:Matroid E)(v:E→W) : Prop :=
  M.E=Set.univ ∧ ∀ A:Set E, M.Indep A ↔ LinearIndepOn F v A

abbrev Core (v:E→W) := Submodule.span F (Set.range v)

def coreVec (v:E→W)(e:E) : Core (F:=F) v := ⟨v e,subset_span ⟨e,rfl⟩⟩

abbrev ArrangementSpace (v:E→W) := Module.Dual F (Core (F:=F) v)

def hyperplaneMembership (v:E→W)(e:E)(φ:ArrangementSpace (F:=F) v) : Prop :=
  φ (coreVec (F:=F) v e)=0

def terminalRunLength {X:Type*} (P:E→X→Prop){k:ℕ}(x:Fin k→X)(e:E) : ℕ :=
  ((range (k+1)).filter (fun l=>∀ i : Fin k, k ≤ i.val+l → P e (x i))).card-1

/-- Count ordered tuples of points in the dual of the representation span.
For every represented hyperplane the final run of tuple entries in it is even. -/
def terminalParityCount (v:E→W)(k:ℕ) : ℕ :=
  Nat.card {x:Fin k→ArrangementSpace (F:=F) v //
    ∀e:E,Even (terminalRunLength (hyperplaneMembership (F:=F) v) x e)}

/-- The source chain characteristic evaluation at (q,...,q), over all weakly nested subsets. -/
def matroidChainEvaluation (M:Matroid E)(q k:ℕ) : ℤ :=
  ∑ C : NestedChain E k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card) *
    ∏ i:Fin k,(q:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (C.val i:Set E)).toNat)

theorem lazzaro_wakefield_weiss_problem_4_3
    (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(k:ℕ) :
    matroidChainEvaluation M (Fintype.card F) k=(terminalParityCount (F:=F) v k:ℤ) := by
  sorry

end
end LWWFieldClaim
