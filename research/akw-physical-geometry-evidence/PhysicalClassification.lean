import PhysicalSorting
import CoreNecessity
namespace HildebrandPhysical
noncomputable section
open AKW

/-- Ahiable–Kothakonda–Winter Theorem 5.13, together with the converse they ask
for: the complete ordered rectangular classification, all complex dimensions.
The selected square spectrum is renormalized by its own retained mass. -/
theorem physicalAKW_padding_iff {m n : ℕ} (hm : 2 ≤ m) (hd : m ≤ n)
    {x : Split m (m*(n-m)) → ℝ} (hx : x ∈ realPhysicalRectangle m n hd) :
    x ∈ (realPhysicalRectangle m n hd).extremePoints ℝ ↔
      normed (core x) ∈ (realPhysicalSquare m).extremePoints ℝ ∧
      ∀ j, mid x j = core x (lastHead hm) ∨ mid x j = core x (firstTail hm) := by
  rw [← orderedRectangle_eq_realPhysical hm hd] at hx ⊢
  rw [← orderedSquare_eq_realPhysical]
  have hg (u : HT m → ℝ) (hu : u ∈ orderedCoreCone m) :
      u (firstTail hm) ≤ u (lastHead hm) := hu.2.2.2.1 _ _
  have h := fibre_extreme_iff (orderedCore_scale m) (fun _ h => h.1) hg hx
  constructor
  · intro ex
    have hx' := h.mp ex
    exact ⟨hx'.1,fun j => (hx'.2 j).symm⟩
  · intro ⟨hc,he⟩
    exact h.mpr ⟨hc,fun j => (he j).symm⟩

#print axioms physicalAKW_padding_iff
#print axioms physicalAKW_sorting_extreme_classification
#print axioms physicalAKW_mixed_not_unrestricted_extreme
end
end HildebrandPhysical
