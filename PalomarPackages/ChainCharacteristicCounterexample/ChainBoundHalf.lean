module
public import ChainRankFour
public import SpreadAlgebra
@[expose] public section
namespace ChainChar
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem disproof_from_half_flag_bounds (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4)
    (hHlo : (q:ℤ)^8 ≤ 3*flatCount M 3)
    (hHhi : flatCount M 3 ≤ 2*(q:ℤ)^8)
    (hLhi : flatCount M 2 ≤ 3*(q:ℤ)^8)
    (hI12 : flagCount M 1 2 ≤ 3*(q:ℤ)^7)
    (hI23 : flagCount M 2 3 ≤ 8*(q:ℤ)^8)
    (hI123 : (q:ℤ)^9 ≤ 2*(flagCount3 M 1 2 3 - flagCount M 1 3)) :
    chainCoeff M 2 ^ 2 < chainCoeff M 1 * chainCoeff M 3 := by
  have ⟨h3,h2,h1⟩ := rank_four_coefficients M hE hr
  have hN : 0 ≤ flatCount M 1 := Int.natCast_nonneg _
  have hL : 0 ≤ flatCount M 2 := Int.natCast_nonneg _
  have hH : 0 ≤ flatCount M 3 := Int.natCast_nonneg _
  have hf23 : 0 ≤ flagCount M 2 3 := by
    unfold flagCount
    exact sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hc3 : (q:ℤ)^9 ≤ 3*(-chainCoeff M 3) := by
    simp only [q] at *
    norm_num at hI123 hI12 ⊢
    omega
  have hc2a : -(10*(q:ℤ)^8) ≤ chainCoeff M 2 := by
    omega
  have hc2b : chainCoeff M 2 ≤ 10*(q:ℤ)^8 := by
    omega
  have hprod : (q:ℤ)^17 ≤ 9*(chainCoeff M 1*chainCoeff M 3) := by
    have hh : (q:ℤ)^8 ≤ 3*(-chainCoeff M 1) := by omega
    have hz : 0≤3*(-chainCoeff M 1) := by
      have hp : 0≤(q:ℤ)^8 := by positivity
      omega
    have h := mul_le_mul hh hc3 (by positivity : 0≤(q:ℤ)^9) hz
    calc
      (q:ℤ)^17 = (q:ℤ)^8 * (q:ℤ)^9 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hs : chainCoeff M 2 ^ 2 ≤ (10*(q:ℤ)^8)^2 := by
    have h := mul_nonneg (show 0≤10*(q:ℤ)^8-chainCoeff M 2 by omega) (show 0≤10*(q:ℤ)^8+chainCoeff M 2 by omega)
    nlinarith
  have hstrict : 9*(10*(q:ℤ)^8)^2 < (q:ℤ)^17 := by norm_num [q]
  omega

#print axioms disproof_from_half_flag_bounds
end ChainChar
