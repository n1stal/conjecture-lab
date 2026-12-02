module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
namespace DK
open Finset BigOperators PowerSeries
def nxt {n:ℕ} : Fin n ≃ Fin n := finRotate n
def prv {n:ℕ} : Fin n ≃ Fin n := (nxt (n:=n)).symm
def natLift {n:ℕ} (x:Fin n→ℕ) : Fin n→ℝ := fun i=>x i
def Match {n:ℕ} (M:Finset (Fin n)) : Prop := ∀ i∈M,nxt i∉M
def Matching (N:ℕ) := {M:Finset (Fin N) // Match M}
noncomputable instance matchingFintype (N:ℕ) : Fintype (Matching N) := by
  classical
  unfold Matching
  exact Fintype.ofFinite _
def cover {N:ℕ} (M:Finset (Fin N)) : Finset (Fin N) := M ∪ M.image nxt
def PerfectlyMatchable {N:ℕ} (S:Finset (Fin N)) : Prop :=
  ∃ M:Finset (Fin N), Match M ∧ cover M=S
def PerfectSets (N:ℕ) := {S:Finset (Fin N) // PerfectlyMatchable S}
noncomputable instance perfectFintype (N:ℕ) : Fintype (PerfectSets N) := by
  classical
  unfold PerfectSets
  exact Fintype.ofFinite _
def ind {N:ℕ} (M:Finset (Fin N)) (i:Fin N) : ℝ := if i∈M then 1 else 0
noncomputable def pSeries (N:ℕ) : PowerSeries ℤ :=
  ∑ S:PerfectSets N,X^(S.1.card/2)
def Stable {N:ℕ} (S:Finset (Fin N)) : Prop :=
  ∀ i∈S,∀ j∈S,i≠j→nxt i=j ∨ nxt j=i
def StableSets (N:ℕ) := {S:Finset (Fin N) // Stable S}
noncomputable instance stableFintype (N:ℕ) : Fintype (StableSets N) := by
  classical
  unfold StableSets
  exact Fintype.ofFinite _
def stableFeasible {N:ℕ} (t:ℝ) (x:Fin N→ℝ) : Prop :=
  ∃ w:StableSets N→ℝ, (∀ S,0≤w S) ∧ (∑ S,w S)=t ∧
    ∀ i,x i=∑ S,w S*ind S.1 i
def StableLattice (N t:ℕ) := {x:Fin N→ℕ // stableFeasible (t:ℝ) (natLift x)}
noncomputable def stableLatticeCount (N t:ℕ) := Nat.card (StableLattice N t)
noncomputable def stableHStar (N:ℕ) : PowerSeries ℤ :=
  (PowerSeries.mk fun t=>(stableLatticeCount N t:ℤ))*(1-X)^(N+1)
theorem davis_kohl_conjecture_odd {n:ℕ} (hN:4≤n+1) (hn:Even n) :
    stableHStar (n+1)=pSeries (n+1)+X^(n/2+1) := by sorry
end DK
