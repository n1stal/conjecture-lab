module

public import HegartyUniform
public import HegartySharper
public import HegartyStability

@[expose] public section

namespace HegartyOgnissanti

/-- Hegarty–Ognissanti, Remark 5.2 (arXiv:2611.41617v1):
    the one-sided deficit is bounded by an absolute constant. -/
theorem remark_5_2 : ∃ C : ℕ, ∀ A : Finset ℤ,
    0 ∈ A → (∀ a ∈ A, 0 ≤ a) →
    4 * (A.card : ℤ) ≤
      ((((A.product A).image (fun z => 4*z.1-z.2)).filter (fun z => 0 < z)).card : ℤ)
      + (C : ℤ) := by
  refine ⟨18433, ?_⟩
  intro A hzero hmin
  exact HegartySharper.uniform_one_sided_sharper A hzero hmin

/-- A quantitative version of the same statement. -/
theorem explicit_uniform_bound (A : Finset ℤ) (hzero : 0 ∈ A)
    (hmin : ∀ a ∈ A, 0 ≤ a) :
    4 * (A.card : ℤ) ≤
      ((((A.product A).image (fun z => 4*z.1-z.2)).filter (fun z => 0 < z)).card : ℤ)
      + 18433 := HegartySharper.uniform_one_sided_sharper A hzero hmin

/-- Additional corollary: the entire new quantitative upgrade to Conjecture
    1.3 from an explicit consequence of the source's established Theorem 1.2.
    The latter is not formalized in this package. This is not a comparator target. -/
theorem conjecture_1_3_from_prior_asymptotic
    (h : HegartyAsymptotic.AsymptoticInput) : HegartyAsymptotic.Conjecture13 :=
  HegartyStability.conjecture13_from_asymptotic h

#print axioms remark_5_2
#print axioms explicit_uniform_bound
#print axioms conjecture_1_3_from_prior_asymptotic

end HegartyOgnissanti
