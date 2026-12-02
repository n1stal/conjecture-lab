module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset
namespace GridCayley
universe u
abbrev Point := ℤ×ℤ

def grid (r : ℕ) : Finset Point := (Finset.Ico (0:ℤ) (r:ℤ)).product (Finset.Ico 0 (r:ℤ))

def Adj (u v : Point) : Prop :=
  (v.1=u.1+1 ∧ v.2=u.2) ∨ (v.1=u.1-1 ∧ v.2=u.2) ∨
  (v.1=u.1 ∧ v.2=u.2+1) ∨ (v.1=u.1 ∧ v.2=u.2-1)

section Model
variable {Γ:Type u} [hGroup:AddCommGroup Γ] [hEq:DecidableEq Γ]

structure Embeds (r:ℕ) (S:Finset Γ) (f:Point→Γ) : Prop where
  inj : Set.InjOn f ↑(grid r)
  adj : ∀ u∈grid r, ∀ v∈grid r, f v-f u∈S ↔ Adj u v
  sym : ∀ s∈S, -s∈S
  zero : 0 ∉ S


end Model

/-- Full previously open range of Fokam Souop–Bitjoka, Problem 6, r ≥ 5.
The cases r=3,4 were already proved in the source. -/
theorem square_grid_minimum (r:ℕ) (hr:5≤r) :
 (∀ (Γ:Type u) [hGroup:AddCommGroup Γ] [hEq:DecidableEq Γ] [hFin:Fintype Γ]
   (S:Finset Γ) (f:Point→Γ), Embeds r S f → r*(r+2)≤Fintype.card Γ) ∧
 (∃ (S:Finset (ZMod (r*(r+2)))) (f:Point→ZMod (r*(r+2))), Embeds r S f) := by
  sorry
end GridCayley

