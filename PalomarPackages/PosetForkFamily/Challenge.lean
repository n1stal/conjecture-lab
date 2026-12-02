module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Push
@[expose] public section

namespace ForkFamily

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
def comp {n : ℕ} (A B : Finset (Fin n)) : Prop := A ⊆ B ∨ B ⊆ A

def forkFree {n : ℕ} (F : Fam n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, comp A B → comp B C → comp A C

def saturated {n : ℕ} (F : Fam n) : Prop :=
  forkFree F ∧ ∀ X, X ∉ F → ¬ forkFree (insert X F)

/-- Exclusion of the two three-point dual forks, with strict containments implicit. -/
def hasFork {n : ℕ} (F : Fam n) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F,
    ¬ comp A C ∧ ((A ⊆ B ∧ C ⊆ B) ∨ (B ⊆ A ∧ B ⊆ C))

theorem forkFree_iff {n : ℕ} (F : Fam n) : forkFree F ↔ ¬ hasFork F := by
  sorry

theorem counterexample :
    (¬ ∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ F : Fam n, saturated F ∧ F.card = n) := by
  sorry

theorem family_dichotomy_false :
    ¬ ((∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∨
       (∀ n : ℕ, ∀ F : Fam n, saturated F → n+1 ≤ F.card)) := by
  sorry

theorem eventual_dichotomy_false :
    ¬ ((∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∨
       (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Fam n, saturated F → n+1 ≤ F.card)) := by
  sorry

end ForkFamily
