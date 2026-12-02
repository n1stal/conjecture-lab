module
public import CapeCodim
public import CapeParams
public import CapeWordExist
public import CapeLocalAlgebra
public import CapeCubic

@[expose] public section
namespace CapeZemel

/-- Cape–Zemel Conjecture 6.2, with both its ascent and adjacency
requirements removed. The source coefficient is the actual two-column
Demazure word coefficient subtracted from the allowed presentation count. -/
theorem source_conjecture62 {n : ℕ} (w : Equiv.Perm (Fin n))
    (word : List (Fin n × Fin n)) (k l : ℕ) (hr : ReducedWord w word)
    (hkl : k ≤ l) (hl : l ≤ n) (η : Fin n → ℕ) (hη : ∀ x, η x ≤ 2)
    (i j : Fin n) (hij : i < j) (hlt : η i < η j) :
    sourceMultiplicity w word k l η ≤
      sourceMultiplicity w word k l (η ∘ Equiv.swap i j) := by
  have hη' : ∀ x, (η ∘ Equiv.swap i j) x ≤ 2 := fun x => hη _
  unfold sourceMultiplicity
  rw [← matchingCoeff_eq_source w word k l hr hkl hl η hη,
    ← matchingCoeff_eq_source w word k l hr hkl hl (η ∘ Equiv.swap i j) hη']
  by_cases hV : ValidParams η k l
  · obtain ⟨r,hk,hlr,hr⟩ := hV
    exact source_count_mono w η r k l i j hij hlt hη hkl hk hlr hr
  · have hV' : ¬ ValidParams (η ∘ Equiv.swap i j) k l := fun h =>
      hV ((validParams_swap η k l i j).mp h)
    rw [allowedWeight_invalid w k l η hkl hV,
      allowedWeight_invalid w k l (η ∘ Equiv.swap i j) hkl hV',
      matchingCoeff_invalid w k l η hV,
      matchingCoeff_invalid w k l (η ∘ Equiv.swap i j) hV']

/-- The exact source coefficient does not depend on the chosen reduced word. -/
theorem sourceMultiplicity_independent {n : ℕ} (w : Equiv.Perm (Fin n))
    (word word' : List (Fin n × Fin n)) (k l : ℕ) (hr : ReducedWord w word)
    (hr' : ReducedWord w word') (hkl : k ≤ l) (hl : l ≤ n)
    (η : Fin n → ℕ) (hη : ∀ x, η x ≤ 2) :
    sourceMultiplicity w word k l η = sourceMultiplicity w word' k l η := by
  unfold sourceMultiplicity
  rw [← matchingCoeff_eq_source w word k l hr hkl hl η hη,
    ← matchingCoeff_eq_source w word' k l hr' hkl hl η hη]

end CapeZemel
#print axioms CapeZemel.source_conjecture62
#print axioms CapeZemel.sourceMultiplicity_independent
