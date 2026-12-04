module

public import KotlovFinal

@[expose] public section

open Finset
namespace KotlovOrientation

/-- Ilan Karpas, MathOverflow question 285963 (13 November 2017), first
conjecture. Every orientation appears as a literal face in the same
ordinary graph component of the surviving Boolean cube. -/
theorem palomar_main_result (n k : ℕ)
    (hn : k<n) (hk : 1≤k) (S : Finset (Vertex n))
    (hS : S.card < 2^(n-k)) :
    ∃ x∈Sᶜ, ∀ J : Finset (Fin n), J.card=k →
      ∃ z : Vertex n, ∀ I : Finset (Fin n), I⊆J →
        flipSet I z ∈ component Sᶜ x :=
  karpas_first_kotlov_generalization n k hn hk S hS

#print axioms palomar_main_result

end KotlovOrientation
