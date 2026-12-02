module

public import BrandtBoundary
public import BrandtFamily

@[expose] public section

namespace BrandtBoundary

theorem brandt_thomasse_boundary_false :
    ∃ G : SimpleGraph (Fin 9), ∃ _inst : DecidableRel G.Adj,
      Maximal (fun H : SimpleGraph (Fin 9) => H.CliqueFree 3) G ∧
      (∀ v, 9 ≤ 3 * G.degree v) ∧
      (∃ v, 9 < 3 * G.degree v) ∧
      (∀ k, 1 ≤ k → ∀ H : SimpleGraph (Fin (3*k-1)), ¬ IsBlowup G H) ∧
      (∀ i m n, 2 ≤ i → m ≤ 1 → n ≤ 1 →
        ∀ H : SimpleGraph (Fin (3*i+7-m-n)), ¬ IsBlowup G H) := boundary_witness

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
        (∀ u v, (∀ w, H.Adj u w ↔ H.Adj v w) → u = v) → ¬ IsBlowup G H) := family_witness t ht

#print axioms brandt_thomasse_boundary_false
#print axioms all_multiples

end BrandtBoundary
