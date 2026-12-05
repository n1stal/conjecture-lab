module
public import LicensedPriorTrace

@[expose] public section

/-! Literal finite integer-family domain for the Simonovits–T. Sós bound. -/
namespace SimonovitsSos
open Finset
open scoped Classical

abbrev IsProg (S : Finset ℕ) : Prop := ∃ l : ℕ∞, (S : Set ℕ).IsAPOfLength l

def Admissible (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  Erdos272.IsArithInterSet n F ∧ (∀ S ∈ F, ¬IsProg S) ∧
  (∀ S ∈ F, ∀ T ∈ F, S ≠ T → 2 ≤ (S ∩ T).card)

def Longest (S P : Finset ℕ) : Prop :=
  P ⊆ S ∧ IsProg P ∧ ∀ Q ⊆ S, IsProg Q → Q.card ≤ P.card

def NearCount (n : ℕ) (R S : Finset ℕ) : Prop :=
  ∃ P : Finset ℕ, Longest S P ∧ 9*S.card < 10*P.card ∧
    (n.sqrt ≤ S.card ∨ (P∩R).Nonempty)

/-- Precisely the historical all-family assertion, written in integer growth units. -/
def SimonovitsSosBound : Prop := ∃ C : ℕ, ∀ n (F : Finset (Finset ℕ)),
  Admissible n F → F.card ≤ C*(n+1)*(n.sqrt+1)

theorem subfamily {n : ℕ} {F G : Finset (Finset ℕ)}
    (hF : Admissible n F) (hG : G⊆F) : Admissible n G :=
  ⟨Erdos272Prior.admissible_subfamily hF.1 hG,
    fun S hS => hF.2.1 S (hG hS),
    fun S hS T hT => hF.2.2 S (hG hS) T (hG hT)⟩

end SimonovitsSos
