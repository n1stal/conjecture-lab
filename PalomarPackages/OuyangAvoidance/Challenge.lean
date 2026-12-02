module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OuyangAvoidance
open Finset

def restricted {p : ℕ} (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)) :
    Finset (ZMod p) := ((A.product B).filter (fun z => z ∉ R)).image (fun z => z.1+z.2)

def Matching {p : ℕ} (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)) : Prop :=
    R ⊆ A.product B ∧
    (∀ a b₁ b₂, (a,b₁) ∈ R → (a,b₂) ∈ R → b₁=b₂) ∧
    (∀ a₁ a₂ b, (a₁,b) ∈ R → (a₂,b) ∈ R → a₁=a₂) ∧
    (∀ b ∈ B, ∃ a ∈ A, (a,b) ∈ R)

theorem logarithmic_avoidance (p k : ℕ) (hp : 4*(3^k)^2 ≤ p) :
    ∃ A B F : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
      A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
      F.card=k+1 ∧ Disjoint F (restricted A B R) := by
  sorry

theorem unbounded_avoidance (m : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P≤p → Nat.Prime p →
      ∃ A B F : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
        A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
        m≤F.card ∧ Disjoint F (restricted A B R) := by
  sorry

theorem restricted_bound (p k : ℕ) (hp : 4*(3^k)^2 ≤ p) :
    ∃ A B : Finset (ZMod p), ∃ R : Finset (ZMod p × ZMod p),
      A.card=B.card ∧ p<A.card+B.card ∧ Matching A B R ∧
      (restricted A B R).card+(k+1)≤p := by
  sorry

theorem periodic_private (k : ℕ) :
    ∃ q : ℕ, 0<q ∧ ∃ F : Finset ℕ, ∃ S : ℕ → Prop,
      F.card=k+1 ∧ (∀ a, S (a+q) ↔ S a) ∧
      (∃ C : Finset ℕ, (∀ a, a∈C ↔ a<q ∧ S a) ∧ 2*C.card=q+1) ∧
      (∀ a, S a → ∃ t f : ℕ, t+f=a ∧ f∈F ∧
        ∀ g∈F, S (t+g) → t+g=a) := by
  sorry

end OuyangAvoidance
