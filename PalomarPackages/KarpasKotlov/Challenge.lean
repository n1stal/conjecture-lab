module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation

@[expose] public section

open Finset
namespace KotlovOrientation

abbrev Vertex (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (x : Vertex n) (i : Fin n) : Vertex n :=
  fun j => if j = i then !x j else x j

def flipSet {n : ℕ} (J : Finset (Fin n)) (x : Vertex n) : Vertex n :=
  fun i => if i ∈ J then !x i else x i

def Adj {n : ℕ} (x y : Vertex n) : Prop := ∃ i : Fin n, y = flip x i

def Link {n : ℕ} (G : Finset (Vertex n)) (x y : Vertex n) : Prop :=
  x ∈ G ∧ y ∈ G ∧ Adj x y

def Reach {n : ℕ} (G : Finset (Vertex n)) (x y : Vertex n) : Prop :=
  Relation.ReflTransGen (Link G) x y

noncomputable def component {n : ℕ} (G : Finset (Vertex n)) (a : Vertex n) :
    Finset (Vertex n) := by
  classical
  exact G.filter (Reach G a)

/-- Ilan Karpas, MathOverflow question 285963 (13 November 2017), first
conjecture. Every orientation appears as a literal face in the same
ordinary graph component of the surviving Boolean cube. -/
theorem palomar_main_result (n k : ℕ)
    (hn : k<n) (hk : 1≤k) (S : Finset (Vertex n))
    (hS : S.card < 2^(n-k)) :
    ∃ x∈Sᶜ, ∀ J : Finset (Fin n), J.card=k →
      ∃ z : Vertex n, ∀ I : Finset (Fin n), I⊆J →
        flipSet I z ∈ component Sᶜ x := by sorry

end KotlovOrientation
