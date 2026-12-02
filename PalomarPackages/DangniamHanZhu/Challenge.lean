module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
open LinearMap
set_option linter.unusedSectionVars false

universe u

abbrev K := ZMod 2
instance primeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem canonicalIdSurj : RingHomSurjective (RingHom.id K) := inferInstance
theorem canonicalIdComp : RingHomCompTriple (RingHom.id K) (RingHom.id K) (RingHom.id K) := inferInstance
theorem canonicalSMulComm : SMulCommClass K K K := inferInstance
attribute [local instance 10000] canonicalIdSurj canonicalIdComp canonicalSMulComm
abbrev Vec (V : Type u) := V → K
abbrev Site (d : ℕ) := Fin 3 × Fin d
abbrev Setting (V : Type u) := V → Fin 3

theorem axisZeroLtThree : 0 < 3 := by decide
def axisZero : Fin 3 := ⟨0,axisZeroLtThree⟩
theorem axisOneLtThree : 1 < 3 := by decide
def axisOne : Fin 3 := ⟨1,axisOneLtThree⟩
@[simp] theorem axisOne_eq : axisOne=(1:Fin 3) := rfl
@[simp] theorem axisZero_eq : axisZero=(0:Fin 3) := rfl

variable {V : Type u} [fV : Fintype V] [dV : DecidableEq V]

def extendLin (S : Finset V) : Vec S →ₗ[K] Vec V :=
  LinearMap.pi (fun v=>if h:v∈S then LinearMap.proj ⟨v,h⟩ else 0)

def supportSpace (S : Finset V) : Submodule K (Vec V) :=
  LinearMap.range (extendLin S)

abbrev EndVec (V:Type u) := Vec V→ₗ[K] Vec V

def axis (m:Fin 3) (x z:K):K := if m=axisZero then z else if m=axisOne then x else x+z

def pairTestMap (X Z:EndVec V) (m:Setting V):EndVec V :=
  LinearMap.pi (fun v=>
    if m v=axisZero then (LinearMap.proj v).comp Z
    else if m v=axisOne then (LinearMap.proj v).comp X
    else (LinearMap.proj v).comp (X+Z))

def pairTest (X Z:EndVec V) (m:Setting V):Submodule K (Vec V) :=
  LinearMap.ker (pairTestMap X Z m)

def adjWeight (G:SimpleGraph V) (v w:V):K:=
  @ite K (G.Adj v w) (Classical.propDecidable _) 1 0

def graphAction (G:SimpleGraph V):EndVec V :=
  LinearMap.pi (fun v=>∑ w:V,adjWeight G v w • LinearMap.proj w)


def graphTest (G:SimpleGraph V) (m:Setting V):Submodule K (Vec V) :=
  pairTest (LinearMap.id) (graphAction G) m

def graphCovers (G:SimpleGraph V) (a b c:Setting V):Prop :=
  graphTest G a⊔graphTest G b⊔graphTest G c=⊤

variable {d:ℕ}

def TwoBasis (a b c:Setting (Site d)) : Prop :=
  ∀ v,a v=b v ∨ a v=c v ∨ b v=c v

abbrev PartialSetting (V:Type u) := V→Option (Fin 3)

def inactive (m:PartialSetting V):Finset V := univ.filter fun v=>m v=none

def fillDefault (m:PartialSetting V):Setting V := fun v=>(m v).getD axisZero

-- At inactive sites the stabilizer must be identity (both binary components
-- vanish). At active sites precisely the selected Pauli axis is allowed.
def partialTest (G:SimpleGraph V) (m:PartialSetting V):Submodule K (Vec V) :=
  graphTest G (fillDefault m)⊓supportSpace (inactive m)ᶜ⊓
    (supportSpace (inactive m)ᶜ).comap (graphAction G)

def PartialTwoBasis (a b c:PartialSetting V):Prop :=
  ∀ v,∃ i j:Fin 3,∀ t,a v=some t ∨ b v=some t ∨ c v=some t→t=i∨t=j

def PartialCovers (G:SimpleGraph V) (a b c:PartialSetting V):Prop :=
  partialTest G a⊔partialTest G b⊔partialTest G c=⊤

def coverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→PartialSetting V, (⨆ i, partialTest G (m i))=⊤

def twoFamily {k:ℕ} (m:Fin k→PartialSetting V):Prop :=
  ∀ v,∃ a b:Fin 3,∀ i t,m i v=some t→t=a∨t=b

def twoCoverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→PartialSetting V,(⨆ i,partialTest G (m i))=⊤ ∧ twoFamily m

def localCoverNumber (G:SimpleGraph V):ℕ:=sInf {k|coverN G k}
def localTwoCoverNumber (G:SimpleGraph V):ℕ:=sInf {k|twoCoverN G k}

theorem counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d), (∃ a b c,graphCovers G a b c) ∧
      ∀ a b c,TwoBasis a b c→¬ graphCovers G a b c := by sorry

theorem not_conjecture1 :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), (∃ a b c,graphCovers G a b c) →
      ∃ a b c,TwoBasis a b c ∧ graphCovers G a b c := by sorry

theorem partial_counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d), (∃ a b c,PartialCovers G a b c) ∧
      (∀ a b,partialTest G a⊔partialTest G b≠⊤) ∧
      ∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c := by sorry

theorem not_conjecture1_partial :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), (∃ a b c,PartialCovers G a b c) →
      ∃ a b c,PartialTwoBasis a b c ∧ PartialCovers G a b c := by sorry

theorem numeric_counterexample_family (d:ℕ) (hd:24000000≤d) :
    ∃ G:SimpleGraph (Site d),localCoverNumber G=3 ∧ 4≤localTwoCoverNumber G := by sorry

theorem source_conjecture1_false :
    ¬ ∀ (d:ℕ) (G:SimpleGraph (Site d)), localCoverNumber G=localTwoCoverNumber G := by sorry

def gapT (k:ℕ):ℕ:=2*k+4
def gapE (k:ℕ):ℕ:=3000*(gapT k)^2
def gapD (k:ℕ):ℕ:=100*(gapT k)^2*gapE k
def gapL (k:ℕ):ℕ:=100*(gapT k)*gapE k

theorem unbounded_local_cover_gap_explicit (k:ℕ) (hk:3≤k) :
    ∃ G:SimpleGraph (Site (gapD k)),localCoverNumber G=3 ∧ k<localTwoCoverNumber G := by sorry

theorem unbounded_local_cover_gap (k:ℕ) :
    ∃ n:ℕ,∃ G:SimpleGraph (Site n),localCoverNumber G=3 ∧ k<localTwoCoverNumber G := by sorry

end
end QuantumCover
