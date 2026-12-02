module

public import PisotDefs

@[expose] public section

open Polynomial
namespace HareSidorov

theorem conj_1_1_full :
    (∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 1<q → q<2 →
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        (Real.sqrt 5-1)/2 ≤ ‖z‖) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 2<q → q<3 →
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 → c₂≤‖z‖) ∧
    (∀ m : ℕ, 3≤m → ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q →
      (m:ℝ)<q → q<(m:ℝ)+1 → ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        ((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2 ≤ ‖z‖) := by
  sorry

theorem sharpness_all_intervals :
    (∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 1<q ∧ q<2 ∧
      ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=(Real.sqrt 5-1)/2) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 2<q ∧ q<3 ∧
        ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=c₂) ∧
    (∀ m : ℕ, 3≤m → ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧
      (m:ℝ)<q ∧ q<(m:ℝ)+1 ∧ ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧
        ‖z‖=((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2) := by
  sorry

end HareSidorov
