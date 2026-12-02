module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace HegartyOgnissanti

/-- Hegarty–Ognissanti, Remark 5.2 (arXiv:2611.41617v1):
    the one-sided deficit is bounded by an absolute constant. -/
theorem remark_5_2 : ∃ C : ℕ, ∀ A : Finset ℤ,
    0 ∈ A → (∀ a ∈ A, 0 ≤ a) →
    4 * (A.card : ℤ) ≤
      ((((A.product A).image (fun z => 4*z.1-z.2)).filter (fun z => 0 < z)).card : ℤ)
      + (C : ℤ) := by
  sorry

/-- A quantitative version of the same statement. -/
theorem explicit_uniform_bound (A : Finset ℤ) (hzero : 0 ∈ A)
    (hmin : ∀ a ∈ A, 0 ≤ a) :
    4 * (A.card : ℤ) ≤
      ((((A.product A).image (fun z => 4*z.1-z.2)).filter (fun z => 0 < z)).card : ℤ)
      + 18433 := by
  sorry

end HegartyOgnissanti
