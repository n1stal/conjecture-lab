module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace LWWRealClaim
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {E V:Type*} [hE:Fintype E] [hDec:DecidableEq E]
variable [hAdd:AddCommGroup V] [hModule:Module ℝ V] [hFin:Module.Finite ℝ V]

def sign3 (x:ℝ):Fin 3 := if x<0 then 0 else if x=0 then 1 else 2
def zeros (A:Finset E)(f:E→Fin 3):Finset E := A.filter (fun e=>f e=1)

def realized (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3):Prop :=
  (∀e∉A,f e=1) ∧ ∃x∈S,∀e∈A,sign3 (L e x)=f e

def faces (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E):Finset (E→Fin 3) :=
  univ.filter (realized L S A)

/-- At each two-coordinate step choose a face and restrict to its incident
hyperplanes. The terminal one-coordinate step chooses an avoiding chamber. -/
def towerPair (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V):ℕ→((Finset E→ℕ)×(Finset E→ℕ)) :=
  @Nat.rec (fun _step : ℕ => (Finset E→ℕ)×(Finset E→ℕ))
    ((fun _set=>1),fun A=>((faces L S A).filter (fun f=>zeros A f=∅)).card)
    (fun _step p=>(p.2,fun A=>∑ f∈faces L S A,p.1 (zeros A f)))

def towerCount (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(k:ℕ):ℕ :=
  (towerPair L S k).1 A

abbrev ChainsWithin (A:Finset E)(k:ℕ) := {C:Fin k→Finset E // Monotone C ∧ ∀i,C i⊆A}
instance chainWithinFintype (A:Finset E)(k:ℕ):Fintype (ChainsWithin A k):=Fintype.ofFinite _

def Represents (M:Matroid E)(v:E→V) : Prop :=
  M.E=Set.univ ∧ ∀ A:Set E, M.Indep A ↔ LinearIndepOn ℝ v A

abbrev Core (v:E→V) := Submodule.span ℝ (Set.range v)
def coreVec (v:E→V)(e:E) : Core v := ⟨v e,subset_span ⟨e,rfl⟩⟩
abbrev RealArrangement (v:E→V) := Module.Dual ℝ (Core v)

def forms (v:E→V)(e:E):RealArrangement v→ₗ[ℝ]ℝ :=
  { toFun := fun x=>x (coreVec v e)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

/-- The source chain characteristic evaluation at (-1,...,-1). -/
def realChainEvaluation (M:Matroid E)(k:ℕ):ℤ :=
  ∑ C:ChainsWithin (univ:Finset E) k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card)*
    ∏i:Fin k,(-1:ℤ)^((M.eRk Set.univ).toNat-(M.eRk (C.val i:Set E)).toNat)


theorem lazzaro_wakefield_weiss_problem_4_1
    (M:Matroid E)(v:E→V)(h:Represents M v)(k:ℕ) :
    realChainEvaluation M k=(-1:ℤ)^(k*(M.eRk Set.univ).toNat)*(towerCount (forms v) ⊤ univ k:ℤ) := by
  sorry

end
end LWWRealClaim
