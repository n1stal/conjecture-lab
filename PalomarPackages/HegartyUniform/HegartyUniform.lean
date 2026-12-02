module

public import HegartyMixed
public import HegartyOneSided

@[expose] public section

namespace HegartyUniform

/-- Hegarty–Ognissanti's one-sided dilate deficit (Remark 5.2), uniformly bounded.
    Both prior mixed-dilate input and the new window induction are proved here. -/
theorem uniform_one_sided (A : Finset ℤ) (hzero : 0 ∈ A)
    (hmin : ∀ a ∈ A, 0 ≤ a) :
    4 * (A.card : ℤ) ≤
      ((((A.product A).image (fun z => 4*z.1-z.2)).filter (fun z => 0 < z)).card : ℤ) + 24576 := by
  have hM : HegartyOneSided.MixedBound 6144 := HegartyMixed.mixed_bound
  have h := HegartyOneSided.one_sided_from_mixed 6144 hM (by decide) A hzero hmin
  unfold HegartyOneSided.deficit HegartyOneSided.positive HegartyOneSided.dilate at h
  omega

/-- Exact threshold bound for an arbitrary integer set, translated from its minimum. -/
theorem uniform_threshold (Z : Finset ℤ) (u : ℤ) (hu : u ∈ Z)
    (humin : ∀ z ∈ Z, u ≤ z) (K : ℤ) :
    4 * (Z.card : ℤ) ≤
      ((((Z.product Z).image (fun z => 4*z.1-z.2)).filter (fun z => K < z)).card : ℤ)
      + 24576 + max (K-3*u) 0 := by
  have hM : HegartyOneSided.MixedBound 6144 := HegartyMixed.mixed_bound
  exact HegartyOneSided.threshold_shift_from_mixed 6144 hM (by decide) Z u hu humin K

#print axioms uniform_one_sided
#print axioms uniform_threshold
end HegartyUniform
