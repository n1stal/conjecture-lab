module
public import VeroneseOdd
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

/-- Actual lattice-point cone over a finite integral vertex set. The last
homogenizing coordinate is supplied separately. -/
def actualCone {d:ℕ}(V:Finset (Fin d→ℤ))(z:Fin d→ℤ):Prop :=
  ∃ a:V→ℝ,(∀v,0≤a v) ∧
    ∀ i,(z i:ℝ)=∑ v:V,a v*((v.val i:ℤ):ℝ)

def pointsAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(k:ℕ) :=
  {z:Fin d→ℤ // actualCone V z ∧ z height=(k:ℤ)}

def fixedAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(k:ℕ) :=
  {z:pointsAt V height k // σ.mulVec z.val=z.val}

def actualCount {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(m:ℕ):Series :=
  PowerSeries.mk fun k=>(Nat.card (pointsAt V height (m*k)):ℤ)

def actualFixedSeries {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ):Series :=
  PowerSeries.mk fun k=>(Nat.card (fixedAt V height σ (m*k)):ℤ)

def plusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):ℕ :=
  d-((σ.map (fun x:ℤ=>(x:ℝ)))-1).rank

def minusMultiplicity {d:ℕ}(σ:Matrix (Fin d) (Fin d) ℤ):ℕ :=
  d-((σ.map (fun x:ℤ=>(x:ℝ)))+1).rank

def actualEffective {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ):Prop :=
  dominates (dimNum (plusMultiplicity σ) (minusMultiplicity σ) (actualCount V height m))
    (involNum (plusMultiplicity σ) (minusMultiplicity σ) (actualFixedSeries V height σ m))

theorem actualCount_select {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)(m:ℕ):
    select m (actualCount V height 1)=actualCount V height m := by
  ext k
  simp [select_coeff,actualCount]

theorem actualFixed_select {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ):
    select m (actualFixedSeries V height σ 1)=actualFixedSeries V height σ m := by
  ext k
  simp [select_coeff,actualFixedSeries]

/-- Remaining (odd-dilation) case of Clarke Conjecture 8.7, directly for
finite integral vertex sets and actual lattice-point and fixed-point counts.
No geometric hypotheses are needed for the universal algebraic implication. -/
theorem clarke_odd_dilates {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(m:ℕ)(hm:0<m)(ho:Odd m)
    (h:actualEffective V height σ 1):actualEffective V height σ m := by
  unfold actualEffective at h ⊢
  rw [←actualCount_select V height m,←actualFixed_select V height σ m]
  exact odd_veronese_effective _ _ m hm ho _ _ h

#print axioms clarke_odd_dilates
end
end ClarkeDilates
