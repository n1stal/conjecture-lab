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

def EarlierClique {n:ℕ}(G:Graph n):Prop :=
  ∀ i j k : Fin n, j < i → k < i → j ≠ k → G i j = true → G i k = true → G j k = true

def earlierCount {n:ℕ}(G:Graph n)(S:Finset (Fin n))(v:Fin n):ℕ :=
  (S.filter (fun u=>u<v ∧ G v u=true)).card

def LoopfreeOn {n:ℕ}(G:Graph n)(S:Finset (Fin n)):Prop := ∀i∈S,G i i=false

def SpecialProper {n y:ℕ}(G:Graph n)(S:Finset (Fin n))(f:S→Fin y):Prop :=
  ∀ i j:S,G i.val j.val=true→f i≠f j

def Special {n:ℕ}(G:Graph n)(S:Finset (Fin n))(y:ℕ):= {f:S→Fin y // SpecialProper G S f}
def specialCount {n:ℕ}(G:Graph n)(S:Finset (Fin n))(y:ℕ):ℕ:=Nat.card (Special G S y)

end
end Gerling
