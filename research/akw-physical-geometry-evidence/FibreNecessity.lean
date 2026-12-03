import EndpointFibre
open scoped BigOperators
namespace AKW
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]

omit [LinearOrder J] in
theorem sum_elim_mass (u : I → ℝ) (v : J → ℝ) :
    mass (Sum.elim u v) = mass u + mass v := by
  simp [mass, Fintype.sum_sum_type]

omit [LinearOrder J] in
theorem sum_elim_mass_pos {u : I → ℝ} {v : J → ℝ}
    (hu : 0 < mass u) (hv : ∀ j, 0 ≤ v j) : 0 < mass (Sum.elim u v) := by
  rw [sum_elim_mass]
  exact add_pos_of_pos_of_nonneg hu (Finset.sum_nonneg (fun j _ => hv j))

/-- Every extremal filling is a plateau of the upper endpoint followed by the lower
endpoint: move all strictly interior coordinates at once using two monotone clips. -/
theorem fibre_extreme_endpoints {C : Set (I → ℝ)} {lo hi : I}
    (hC : PosScale C) (hn : ∀ u ∈ C, ∀ i, 0 ≤ u i)
    {x : I ⊕ J → ℝ} (he : x ∈ (slice (fibreCone C lo hi)).extremePoints ℝ) :
    Endpoint lo hi x := by
  have hx := he.1
  obtain ⟨hc,hm,hb⟩ := hx.1
  let u := core x
  let l := u lo
  let h := u hi
  let q := mid x
  let f := fun j => max l (2*q j-h)
  let g := fun j => min h (2*q j-l)
  have hq (j) : l ≤ q j ∧ q j ≤ h := hb j
  have ma : 0 < mass u := core_mass_pos hn hx
  have hf (j) : l ≤ f j ∧ f j ≤ h := by
    obtain ⟨hl,hu⟩ := hq j
    exact ⟨le_max_left _ _,max_le (hl.trans hu) (by linarith)⟩
  have hg (j) : l ≤ g j ∧ g j ≤ h := by
    obtain ⟨hl,hu⟩ := hq j
    exact ⟨le_min (hl.trans hu) (by linarith),min_le_left _ _⟩
  have fcone : Sum.elim u f ∈ fibreCone C lo hi := by
    refine ⟨hc,?_,hf⟩
    intro i j hij
    have hij' : q j ≤ q i := hm hij
    exact max_le_max_left _ (by linarith)
  have gcone : Sum.elim u g ∈ fibreCone C lo hi := by
    refine ⟨hc,?_,hg⟩
    intro i j hij
    have hij' : q j ≤ q i := hm hij
    exact min_le_min_left _ (by linarith)
  have my := sum_elim_mass_pos ma (fun j => (hn _ hc lo).trans (hf j).1)
  have mz := sum_elim_mass_pos ma (fun j => (hn _ hc lo).trans (hg j).1)
  have mx : 0 < mass x := by rw [hx.2]; norm_num
  have chc (i) : (1/2 : ℝ) * Sum.elim u f i + (1/2 : ℝ) * Sum.elim u g i = x i := by
    cases i with
    | inl i => change 1/2 * u i + 1/2 * u i = u i; ring
    | inr j =>
      change 1/2 * max l (2*q j-h) + 1/2 * min h (2*q j-l) = q j
      by_cases ht : 2*q j ≤ l+h
      · rw [max_eq_left (by linarith),min_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith),min_eq_left (by linarith)]; ring
  have rat := eq_scale_of_normed_eq mx my (extreme_normalized_chord (fibre_scale hC)
    fcone gcone mx my mz (by norm_num : (0 : ℝ)<1/2) (by norm_num : (0 : ℝ)<1/2) chc
    (by rwa [normed_of_mass_one hx.2])).1
  let t := mass (Sum.elim u f) / mass x
  have hyp : u = (fun i => t*u i) := funext (fun i => rat (.inl i))
  have teq : t = 1 := by
    have hmass := congrArg mass hyp
    rw [mass_smul] at hmass
    nlinarith
  intro j
  have hfj : f j = t*q j := rat (.inr j)
  rw [teq,one_mul] at hfj
  change max l (2*q j-h) = q j at hfj
  by_cases hbnd : 2*q j-h ≤ l
  · rw [max_eq_left hbnd] at hfj
    exact Or.inl hfj.symm
  · rw [max_eq_right (le_of_not_ge hbnd)] at hfj
    right; change q j = h; linarith

#print axioms fibre_extreme_endpoints
end
end AKW
