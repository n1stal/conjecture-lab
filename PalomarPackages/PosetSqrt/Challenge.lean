module
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
@[expose] public section
namespace SatSquare

abbrev Fam (α : Type*) := Finset (Finset α)

def isPoset {α : Type*} (R : α→α→Prop) : Prop :=
  (∀ a, R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, R a b → R b a → a=b)

abbrev Code := Σ k : Fin 46, Fin k.val → Fin k.val → Bool

def codeRel (p : Code) (a b : Fin p.1.val) : Prop := p.2 a b = true

def containsCode {α : Type*} (p : Code) (F : Fam α) : Prop :=
  ∃ f : Fin p.1.val → Finset α, Function.Injective f ∧
    (∀ a, f a∈F) ∧ ∀ a b, codeRel p a b ↔ f a ⊆ f b

def codeFree {α : Type*} (P : Finset Code) (F : Fam α) : Prop :=
  ∀ p∈P, ¬ containsCode p F

def codeSat {α : Type*} [instDecEq : DecidableEq α] (P : Finset Code) (F : Fam α) : Prop :=
  codeFree P F ∧ ∀ X, X∉F → ¬codeFree P (insert X F)

theorem result :
    ∃ P : Finset Code,
      (∀ p∈P, isPoset (codeRel p)) ∧
      (∀ (n : ℕ) (F : Fam (Fin n)), codeSat P F → n≤F.card^2) ∧
      (∀ n : ℕ, 9≤n → ∃ F : Fam (Fin n), codeSat P F ∧ F.card≤8*Nat.sqrt n+2) := by
  sorry

theorem dichotomy_false :
    ∃ P : Finset Code,
      (∀ p∈P, isPoset (codeRel p)) ∧
      (¬ ∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam (Fin n), codeSat P F ∧ F.card≤K) ∧
      (¬ ∃ c N : ℕ, ∀ n : ℕ, N≤n → ∀ F : Fam (Fin n), codeSat P F → n≤c*F.card) := by
  sorry

end SatSquare
