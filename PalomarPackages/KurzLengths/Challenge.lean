module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace KurzLengths
open Module
noncomputable section
open Classical

/-- The exact hyperplane definition of divisibility in Kurz Section 2. -/
def RealizesHyperplanes (F : Type*) [Field F] [Finite F] (v h Δ n : ℕ) : Prop :=
  ∃ blocks : Multiset (Submodule F (Fin v → F)), blocks.card=n ∧
    (∀ U∈blocks, 1≤finrank F U ∧ finrank F U≤h) ∧
    ∀ H : Submodule F (Fin v → F), finrank F H+1=v →
      Δ ∣ n-(blocks.filter fun U => U≤H).card

variable (p e : ℕ) [Fact p.Prime]

theorem characteristic_power_hyperplane_characterization (F : Type*) [Field F] [Finite F] [CharP F p]
    (k h n : ℕ) (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h) (hn : 0<n) :
    (∃ v, 2≤v ∧ RealizesHyperplanes F v h (p^k) n) ↔
      n%(p^k)=0 ∨ Nat.card F*(n%(p^k))<n := by
  sorry

end
end KurzLengths
