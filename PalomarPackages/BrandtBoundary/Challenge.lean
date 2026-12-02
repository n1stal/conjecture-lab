module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Prod
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace BrandtBoundary

def IsBlowup {α : Type*} (G : SimpleGraph α) {β : Type*} (H : SimpleGraph β) : Prop :=
  ∃ f : α → β, Function.Surjective f ∧ ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)

abbrev FamilyVertices (t : ℕ) := Fin 6 ⊕ (Fin 3 × Fin t)


theorem brandt_thomasse_boundary_false :
    ∃ G : SimpleGraph (Fin 9), ∃ _inst : DecidableRel G.Adj,
      Maximal (fun H : SimpleGraph (Fin 9) => H.CliqueFree 3) G ∧
      (∀ v, 9 ≤ 3 * G.degree v) ∧
      (∃ v, 9 < 3 * G.degree v) ∧
      (∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin (3*k-1)), ¬ IsBlowup G H) ∧
      (∀ i m n, 2 ≤ i → m ≤ 1 → n ≤ 1 →
        ∀ H : SimpleGraph (Fin (3*i+7-m-n)), ¬ IsBlowup G H) := by sorry

theorem all_multiples (t : ℕ) (ht : 0 < t) :
    ∃ G : SimpleGraph (FamilyVertices t), ∃ _inst : DecidableRel G.Adj,
      Maximal (fun H : SimpleGraph (FamilyVertices t) => H.CliqueFree 3) G ∧
      Fintype.card (FamilyVertices t) = 3*(t+2) ∧
      (∀ v, Fintype.card (FamilyVertices t) ≤ 3*G.degree v) ∧
      (∃ v, Fintype.card (FamilyVertices t) < 3*G.degree v) ∧
      (∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin (3*k-1)),
        (∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) → ¬ IsBlowup G H) ∧
      (∀ i m n, 2 ≤ i → m ≤ 1 → n ≤ 1 →
        ∀ H : SimpleGraph (Fin (3*i+7-m-n)),
        (∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) → ¬ IsBlowup G H) := by sorry

end BrandtBoundary
