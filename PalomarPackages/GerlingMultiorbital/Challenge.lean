module
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Gerling
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false

abbrev Graph (n:ℕ) := Fin n→Fin n→Bool
abbrev Colour (y z:ℕ) := Fin y ⊕ Fin z

/-- The y distinguished colours may not occur equally on endpoints of an edge. -/
def Proper {n y z:ℕ}(G:Graph n)(f:Fin n→Colour y z):Prop :=
  ∀ i j,G i j=true→∀ c:Fin y,¬(f i=Sum.inl c∧f j=Sum.inl c)

def Colourings {n:ℕ}(G:Graph n)(y z:ℕ) := {f:Fin n→Colour y z // Proper G f}
def colourCount {n:ℕ}(G:Graph n)(y z:ℕ):ℕ := Nat.card (Colourings G y z)

/-- Colourings fixed under the action of the generator of C2. -/
def FixedColourings {n:ℕ}(G:Graph n)(τ:Equiv.Perm (Fin n))(y z:ℕ) :=
  {f:Colourings G y z // ∀ i,f.val (τ i)=f.val i}
def fixedCount {n:ℕ}(G:Graph n)(τ:Equiv.Perm (Fin n))(y z:ℕ):ℕ := Nat.card (FixedColourings G τ y z)

/-- Twice the multiorbital count for C2, whose two subgroups are {1} and C2. -/
def multiTwice {n:ℕ}(G:Graph n)(τ:Equiv.Perm (Fin n))(y z:ℕ):ℕ :=
  3*colourCount G y z + fixedCount G τ y z

/-- Twice the ordinary orbital count for C2, by Burnside. -/
def orbitalTwice {n:ℕ}(G:Graph n)(τ:Equiv.Perm (Fin n))(y z:ℕ):ℕ :=
  colourCount G y z + fixedCount G τ y z

end
end Gerling

namespace Gerling
theorem gerling_multiorbital_converse_false :
    ∃ (G H:Graph 8)(τ:Equiv.Perm (Fin 8)),
      (∀ i,G i i=false) ∧ (∀i,H i i=false) ∧
      (∀i j,G i j=G j i) ∧ (∀i j,H i j=H j i) ∧
      Function.Involutive τ ∧ τ≠Equiv.refl (Fin 8) ∧
      (∀i j,G (τ i) (τ j)=G i j) ∧ (∀i j,H (τ i) (τ j)=H i j) ∧
      (¬∃ e:Equiv.Perm (Fin 8),∀i j,G i j=H (e i) (e j)) ∧
      (∀y z,multiTwice G τ y z=multiTwice H τ y z) ∧
      orbitalTwice G τ 1 1≠orbitalTwice H τ 1 1 := by
  sorry
end Gerling
