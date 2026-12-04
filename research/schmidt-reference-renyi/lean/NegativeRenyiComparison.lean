module
public import NegativeMomentContinuity

/-! Strict comparison of the literal physical Pauli stabilizer Rényi
entropy, with exact normalization and the sign of the denominator. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

lemma actualMoment_lt_same_norm {n} {f g : H n → ℝ} {r : ℝ}
    (hf : 0 < normSq f) (hfg : normSq f = normSq g) (hr : 0 < r)
    (hW : absWalshMoment f r < absWalshMoment g r) :
    actualMoment f r < actualMoment g r := by
  have hg : 0 < normSq g := by rw [← hfg]; exact hf
  have hd : 0 < (Fintype.card (H n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  rw [actualMoment_walsh _ hf _ hr, actualMoment_walsh _ hg _ hr, ← hfg]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hW hd)
    (Real.rpow_pos_of_pos hf _)

lemma normalized_actualMoment_pos {n} (f : H n → ℝ) (hf : 0 < normSq f)
    (r : ℝ) (hr : 0 < r) :
    0 < actualMoment f r / (Fintype.card (H n):ℝ)^2 := by
  have hd : 0 < (Fintype.card (H n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  rw [actualMoment_walsh _ hf _ hr]
  exact div_pos (div_pos (mul_pos hd (absWalshMoment_pos f hf r))
    (Real.rpow_pos_of_pos hf r)) (sq_pos_of_pos hd)

/-- On the same positive norm, larger absolute moment strictly lowers
the physical entropy at orders bigger than one. -/
theorem renyi_lt_of_absWalshMoment_lt_same_norm {n} {f g : H n → ℝ} {α : ℝ}
    (hf : 0 < normSq f) (hfg : normSq f = normSq g) (hα : 1 < α)
    (hW : absWalshMoment f (2*α) < absWalshMoment g (2*α)) :
    stabilizerRenyi g α < stabilizerRenyi f α := by
  have hr : 0 < 2*α := by linarith
  have hm := actualMoment_lt_same_norm hf hfg hr hW
  have hd : 0 < (Fintype.card (H n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  have hl := Real.log_lt_log (normalized_actualMoment_pos f hf _ hr)
    (div_lt_div_of_pos_right hm (sq_pos_of_pos hd))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stabilizerRenyi
  exact div_lt_div_of_neg_of_lt (by linarith : 1-α<0) (div_lt_div_of_pos_right hl hl2)

/-- At orders strictly between zero and one the physical entropy is
strictly increasing in the absolute moment. -/
theorem renyi_lt_of_absWalshMoment_lt_same_norm_low {n} {f g : H n → ℝ} {α : ℝ}
    (hf : 0 < normSq f) (hfg : normSq f = normSq g) (hα0 : 0 < α) (hα1 : α < 1)
    (hW : absWalshMoment f (2*α) < absWalshMoment g (2*α)) :
    stabilizerRenyi f α < stabilizerRenyi g α := by
  have hr : 0 < 2*α := by linarith
  have hm := actualMoment_lt_same_norm hf hfg hr hW
  have hd : 0 < (Fintype.card (H n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H n)⟩)
  have hl := Real.log_lt_log (normalized_actualMoment_pos f hf _ hr)
    (div_lt_div_of_pos_right hm (sq_pos_of_pos hd))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold stabilizerRenyi
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_right hl hl2) (by linarith : 0<1-α)

theorem renyi_lt_of_absWalshMoment_permute {n} (f : H n → ℝ)
    (hf : 0 < normSq f) (p : Equiv.Perm (H n)) {α : ℝ} (hα : 1 < α)
    (hW : absWalshMoment f (2*α) < absWalshMoment (f ∘ p) (2*α)) :
    stabilizerRenyi (f ∘ p) α < stabilizerRenyi f α :=
  renyi_lt_of_absWalshMoment_lt_same_norm hf (normSq_permute f p).symm hα hW

theorem renyi_lt_of_absWalshMoment_permute_low {n} (f : H n → ℝ)
    (hf : 0 < normSq f) (p : Equiv.Perm (H n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hW : absWalshMoment (f ∘ p) (2*α) < absWalshMoment f (2*α)) :
    stabilizerRenyi (f ∘ p) α < stabilizerRenyi f α := by
  have hp : 0 < normSq (f ∘ p) := by rw [normSq_permute]; exact hf
  exact renyi_lt_of_absWalshMoment_lt_same_norm_low hp (normSq_permute f p) hα0 hα1 hW

#print axioms actualMoment_lt_same_norm
#print axioms renyi_lt_of_absWalshMoment_lt_same_norm
#print axioms renyi_lt_of_absWalshMoment_lt_same_norm_low
#print axioms renyi_lt_of_absWalshMoment_permute
#print axioms renyi_lt_of_absWalshMoment_permute_low
end E27
end
