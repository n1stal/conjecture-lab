module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace KurzLengths
open Module
noncomputable section
open Classical
universe u

/-- The exact hyperplane definition of divisibility in Kurz Section 2. -/
def RealizesHyperplanes (F : Type u) [hF : Field F] [hFin : Finite F] (v h Δ n : ℕ) : Prop :=
  ∃ blocks : Multiset (Submodule F (Fin v → F)), blocks.card=n ∧
    (∀ U∈blocks, 1≤finrank F U ∧ finrank F U≤h) ∧
    ∀ H : Submodule F (Fin v → F), finrank F H+1=v →
      Δ ∣ n-(blocks.filter fun U => U≤H).card

end
end KurzLengths

namespace KurzLengths
universe u

theorem characteristic_power_hyperplane_characterization
    (p e : ℕ) [hPrime : Fact p.Prime] (F : Type u)
    [hF : Field F] [hFin : Finite F] [hChar : CharP F p]
    (k h n : ℕ) (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h) (hn : 0<n) :
    (∃ v, 2≤v ∧ RealizesHyperplanes F v h (p^k) n) ↔
      n%(p^k)=0 ∨ Nat.card F*(n%(p^k))<n := by
  sorry

end KurzLengths
