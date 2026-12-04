module
public import NegativeRenyiComparison
public import NegativeFifthSign

/-! Actual sorted Schmidt spectra that are strictly improved by the
one-pair permutation, as well as the exact fifth-power witness. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

lemma circuit_permute_perturbed {n} (A : ℝ) (hn : 2 ≤ n) (p : Fin n) (t : ℝ) :
    perturbed (liftWith (bankU (circuitV A)) (circuitFlip A p)) t =
      perturbed (liftSorted (circuitV A)) t ∘ flipPairPerm (axis p) := by
  rw [liftCircuit_permute A hn p, perturbed_permute]

/-- A negative circuit difference at r=2α, α>1, gives a strict violation
of sorted computational-basis optimality by literal local permutations. -/
theorem circuit_lift_counterexample_high {n} (hn : 4 ≤ n) (A : ℝ) (hA : 0 ≤ A)
    (p : Fin n) (α : ℝ) (hα : 1 < α)
    (hdiff : diffN (n+1) (fun x : ℝ => |x|^(2*α)) A < 0) :
    ∃ f : H (n+1) → ℝ, ∃ π : Equiv.Perm (H (n+1)),
      (∀ x, 0 < f x) ∧ sortedCB f ∧
      stabilizerRenyi (f ∘ π) α < stabilizerRenyi f α := by
  let v : H n → ℝ := circuitV A
  let vp : H n → ℝ := circuitFlip A p
  let u := bankU v
  have hv : ∀ a, autoCorr vp a = autoCorr v a ∨ autoCorr vp a = -autoCorr v a :=
    circuit_autocorr_sign hn A p
  have hr : 0 < 2*α := by linarith
  have hW : (∑ h : H n, |vectorWalsh v h|^(2*α)) <
      ∑ h : H n, |vectorWalsh vp h|^(2*α) := by
    apply sub_neg.mp
    change (∑ h : H n, |vectorWalsh (circuitV A) h|^(2*α)) -
      (∑ h : H n, |vectorWalsh (circuitFlip A p) h|^(2*α)) < 0
    rw [circuit_difference A p (fun x : ℝ => |x|^(2*α))]
    exact hdiff
  obtain ⟨δ, hδ, hs⟩ := absWalshMoment_lift_lt_near u v vp hv (2*α) hr hW
  let t : ℝ := δ/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htd : t < δ := by dsimp [t]; linarith
  let f : H (n+1) → ℝ := perturbed (liftSorted v) t
  let π := flipPairPerm (axis p)
  have hp : ∀ x, 0 < f x :=
    perturbed_pos _ (liftSorted_nonneg v (circuitV_nonneg A hA)) t ht.le
  have hsort : sortedCB f :=
    perturbed_sorted _ (liftSorted_sorted v (circuitV_nonneg A hA)) t ht.le
  have hnorm : 0 < normSq f := normSq_pos f ⟨0, (hp 0).ne'⟩
  have hperm : perturbed (liftWith u vp) t = f ∘ π :=
    circuit_permute_perturbed A (by omega) p t
  have hm := hs t ht htd
  change absWalshMoment f (2*α) < absWalshMoment (perturbed (liftWith u vp) t) (2*α) at hm
  rw [hperm] at hm
  exact ⟨f, π, hp, hsort, renyi_lt_of_absWalshMoment_permute f hnorm π hα hm⟩

/-- At 0<α<1 the sign needed for strict improvement is reversed. -/
theorem circuit_lift_counterexample_low {n} (hn : 4 ≤ n) (A : ℝ) (hA : 0 ≤ A)
    (p : Fin n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hdiff : 0 < diffN (n+1) (fun x : ℝ => |x|^(2*α)) A) :
    ∃ f : H (n+1) → ℝ, ∃ π : Equiv.Perm (H (n+1)),
      (∀ x, 0 < f x) ∧ sortedCB f ∧
      stabilizerRenyi (f ∘ π) α < stabilizerRenyi f α := by
  let v : H n → ℝ := circuitV A
  let vp : H n → ℝ := circuitFlip A p
  let u := bankU v
  have hv : ∀ a, autoCorr vp a = autoCorr v a ∨ autoCorr vp a = -autoCorr v a :=
    circuit_autocorr_sign hn A p
  have hr : 0 < 2*α := by linarith
  have hW : (∑ h : H n, |vectorWalsh vp h|^(2*α)) <
      ∑ h : H n, |vectorWalsh v h|^(2*α) := by
    apply sub_pos.mp
    change 0 < (∑ h : H n, |vectorWalsh (circuitV A) h|^(2*α)) -
      (∑ h : H n, |vectorWalsh (circuitFlip A p) h|^(2*α))
    rw [circuit_difference A p (fun x : ℝ => |x|^(2*α))]
    exact hdiff
  obtain ⟨δ, hδ, hs⟩ := absWalshMoment_lift_gt_near u v vp hv (2*α) hr hW
  let t : ℝ := δ/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htd : t < δ := by dsimp [t]; linarith
  let f : H (n+1) → ℝ := perturbed (liftSorted v) t
  let π := flipPairPerm (axis p)
  have hp : ∀ x, 0 < f x :=
    perturbed_pos _ (liftSorted_nonneg v (circuitV_nonneg A hA)) t ht.le
  have hsort : sortedCB f :=
    perturbed_sorted _ (liftSorted_sorted v (circuitV_nonneg A hA)) t ht.le
  have hnorm : 0 < normSq f := normSq_pos f ⟨0, (hp 0).ne'⟩
  have hperm : perturbed (liftWith u vp) t = f ∘ π :=
    circuit_permute_perturbed A (by omega) p t
  have hm := hs t ht htd
  change absWalshMoment (perturbed (liftWith u vp) t) (2*α) < absWalshMoment f (2*α) at hm
  rw [hperm] at hm
  exact ⟨f, π, hp, hsort, renyi_lt_of_absWalshMoment_permute_low f hnorm π hα0 hα1 hm⟩

/-- A seven-bit full-support sorted spectrum, on two actual seven-qubit
systems, violates the all-orders CB claim at the Rényi order 5/2. -/
theorem fifth_counterexample :
    ∃ f : H 7 → ℝ, ∃ π : Equiv.Perm (H 7),
      (∀ x, 0 < f x) ∧ sortedCB f ∧
      stabilizerRenyi (f ∘ π) (5/2) < stabilizerRenyi f (5/2) := by
  apply circuit_lift_counterexample_high (n:=6) (by decide) 6 (by norm_num)
    (0:Fin 6) (5/2) (by norm_num)
  have he : (2:ℝ)*(5/2) = 5 := by norm_num
  rw [he, diffN_fifth_rpow]
  norm_num

/-- The same strict entropy inequality on literal normalized physical
wavefunctions, with the second obtained by paired local label permutations. -/
theorem fifth_physical_counterexample :
    ∃ f : H 7 → ℝ, ∃ π : Equiv.Perm (H 7),
      (∀ x, 0 < f x) ∧ sortedCB f ∧
      (∑ x : H 7 × H 7, ‖correlated f x‖^2 = 1) ∧
      (∑ x : H 7 × H 7, ‖correlated (f ∘ π) x‖^2 = 1) ∧
      (∀ x : H 7 × H 7, correlated (f ∘ π) x = correlated f (π x.1, π x.2)) ∧
      stabilizerRenyi (f ∘ π) (5/2) < stabilizerRenyi f (5/2) := by
  obtain ⟨f, π, hp, hsort, hlt⟩ := fifth_counterexample
  have hf : 0 < normSq f := normSq_pos f ⟨0, (hp 0).ne'⟩
  have hfp : 0 < normSq (f ∘ π) := by rw [normSq_permute]; exact hf
  exact ⟨f, π, hp, hsort, correlated_norm_one f hf, correlated_norm_one _ hfp,
    correlated_permute f π, hlt⟩

#print axioms circuit_lift_counterexample_high
#print axioms circuit_lift_counterexample_low
#print axioms fifth_counterexample
#print axioms fifth_physical_counterexample
end E27
end
