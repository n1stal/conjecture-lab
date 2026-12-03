module

public import FRCritical

@[expose] public section

open Finset Filter
open scoped Topology

namespace FalgasRavry

/-- Falgas-Ravry (2011), Conjecture 2 (p.9) and Conjecture 4 (p.13),
grouped as a single result: a finite lower bound, its uniform asymptotic,
then the literal fixed-c specialization and the full varying-c generalization.
The statement uses only Mathlib's finite sets, union, binomial coefficient,
real logarithm, and limits. No assumption that the staircase-deleted family
is union-closed, no boundedness assumption on c(m), and no imported theorem
about special kinds of union-closed families appear in the statement. -/
theorem palomar_main_result :
   (∀ (k n : ℕ) (F : Finset (Finset (Fin n))),
     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i j, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) → 0 < F.card →
     let m : ℝ := F.card
     let d : ℝ := Real.log m / Real.log 2
     let L := d/2
     ((k+1).factorial:ℝ)*(n.choose (k+2):ℝ) + m*L^(k+1) -
       ((k:ℝ)+1)*L^k*((k:ℝ)*m + ((n-1:ℕ):ℝ)*(d + 1/Real.log 2))
       ≤ ((k+1).factorial:ℝ) * ((∑ A ∈ F, A.card.choose (k+1)) : ℝ)) ∧
   (∀ (l : ℕ), 1 ≤ l → ∀ (ε : ℝ), 0 < ε →
     ∀ᶠ m : ℕ in atTop, ∀ n (F : Finset (Finset (Fin n))), F.card=m →
     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i j, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
     (1-ε)*((m:ℝ)*((Real.log (m:ℝ) / Real.log 2)/2)^l/l.factorial+(n:ℝ)^(l+1)/(l+1).factorial)
        ≤ ((∑ A ∈ F, A.card.choose (l)) : ℝ)) ∧
   (∀ (n : ℕ → ℕ) (c : ℝ), 0 < c →
     Tendsto (fun m:ℕ => (n m:ℝ) / Real.sqrt ((m:ℝ)*(Real.log (m:ℝ) / Real.log 2))) atTop (𝓝 c) →
     ∀ ε:ℝ, 0 < ε → ∀ᶠ m:ℕ in atTop, ∀ (F : Finset (Finset (Fin (n m)))), F.card=m →
     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i j, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
     ((1+c^2)/2-ε)*((m:ℝ)*(Real.log (m:ℝ) / Real.log 2)) ≤ ((∑ A ∈ F, A.card):ℝ)) ∧
   (∀ (l : ℕ), 1 ≤ l → ∀ (n : ℕ → ℕ) (c u : ℕ → ℝ),
     Tendsto u atTop (𝓝 1) →
     (∀ᶠ m:ℕ in atTop, (n m:ℝ) = c m *
         ((m:ℝ)^(1/((l:ℝ)+1))*(Real.log (m:ℝ) / Real.log 2)^(1-1/((l:ℝ)+1))) * u m) →
     ∀ ε:ℝ, 0 < ε → ∀ᶠ m:ℕ in atTop, ∀ (F : Finset (Finset (Fin (n m)))), F.card=m →
     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i j, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
     (1-ε)*((m:ℝ)*(Real.log (m:ℝ) / Real.log 2)^l*(1/((l.factorial:ℝ)*(2:ℝ)^l) +
         (c m)^(l+1)/(l+1).factorial)) ≤ ((∑ A ∈ F, A.card.choose (l)) : ℝ)) :=
  by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k n F hU hS hm
      simpa only [Fintype.card_fin, logTwo, weight, Nat.cast_sum] using
        (finite_weight (α := Fin n) (F:=F) hU hS hm k)
    · simpa only [Family, UnionClosed, Separating, leading, logTwo, weight, Nat.cast_sum] using
        conjecture_four_uniform
    · simpa only [Family, UnionClosed, Separating, logTwo, total, Nat.cast_sum] using
        paper_conjecture_two
    · simpa only [Family, UnionClosed, Separating, criticalScale, statedLeading, logTwo, weight,
        Nat.cast_sum] using paper_conjecture_four

#print axioms palomar_main_result

end FalgasRavry
