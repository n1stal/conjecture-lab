module
public import Codes
public import ForkIllustration
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SatSquare

theorem result :
    ∃ P : Finset Code,
      (∀ p∈P, isPoset (codeRel p)) ∧
      (∀ (n : ℕ) (F : Fam (Fin n)), codeSat P F → n≤F.card^2) ∧
      (∀ n : ℕ, 9≤n → ∃ F : Fam (Fin n), codeSat P F ∧ F.card≤8*Nat.sqrt n+2) :=
  square_result

/-- Even the bounded-or-linear growth dichotomy fails for forbidden families. -/
theorem dichotomy_false :
    ∃ P : Finset Code,
      (∀ p∈P, isPoset (codeRel p)) ∧
      (¬ ∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam (Fin n), codeSat P F ∧ F.card≤K) ∧
      (¬ ∃ c N : ℕ, ∀ n : ℕ, N≤n → ∀ F : Fam (Fin n), codeSat P F → n≤c*F.card) := by
  obtain ⟨P,hP,hl,hu⟩ := result
  refine ⟨P,hP,?_,?_⟩
  · rintro ⟨K,hK⟩
    obtain ⟨F,hF,hFK⟩ := hK (K^2+1)
    have h1 := hl _ _ hF
    have h2 : F.card^2 ≤ K^2 := Nat.pow_le_pow_left hFK 2
    omega
  · rintro ⟨c,N,h⟩
    let t := N+8*c+10
    have ht : 3≤t := by dsimp [t]; omega
    have hN : N≤t^2 := by
      have hNt : N≤t := by dsimp [t]; omega
      exact hNt.trans ((Nat.le_mul_self t).trans (le_of_eq (pow_two t).symm))
    have h9 : 9≤t^2 := by
      exact Nat.pow_le_pow_left ht 2
    obtain ⟨F,hF,hcard⟩ := hu (t^2) h9
    rw [Nat.sqrt_eq'] at hcard
    have h1 := h (t^2) hN F hF
    have h2 : c*F.card≤c*(8*t+2) := Nat.mul_le_mul_left _ hcard
    have h3 : (8*c+1)*t≤t*t := Nat.mul_le_mul_right t (by dsimp [t];omega)
    have h4 : c*(8*t+2) < (8*c+1)*t := by
      have ht' : 2*c<t := by dsimp [t];omega
      calc
        c*(8*t+2) = 8*c*t+2*c := by ring
        _ < 8*c*t+t := Nat.add_lt_add_left ht' _
        _ = (8*c+1)*t := by ring
    have h1' : t*t ≤ c*F.card := (le_of_eq (pow_two t).symm).trans h1
    omega

end SatSquare
#print axioms SatSquare.result
#print axioms SatSquare.dichotomy_false
