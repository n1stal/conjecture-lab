import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
noncomputable section
namespace FranklWeighted

private theorem integral_layers {α : Type*} [DecidableEq α] (s : Finset α)
    (w g : α → ℝ) (b : ℝ) (hb : ∀ a ∈ s, b < w a)
    (hl : ∀ t, b < t → (s.filter (fun a => t ≤ w a)).Nonempty →
      0 < ∑ a ∈ s.filter (fun a => t ≤ w a), g a) :
    s.Nonempty → 0 < ∑ a ∈ s, (w a - b) * g a := by
  classical
  intro hn
  obtain ⟨z,hz,hzmin⟩ := s.exists_min_image w hn
  let s' := s.filter (fun a => w z < w a)
  have heq : s.filter (fun a => w z ≤ w a) = s := by
    ext a
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hzmin a
  have hsum : 0 < ∑ a ∈ s, g a := by
    have H := hl (w z) (hb z hz) (by rw [heq]; exact hn)
    simpa [heq] using H
  have htail : 0 ≤ ∑ a ∈ s', (w a - w z) * g a := by
    by_cases h : s'.Nonempty
    · have hsmall : s'.card < s.card := by
        apply Finset.card_lt_card
        exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
          ⟨z,hz, by simp⟩
      apply le_of_lt (integral_layers s' w g (w z) _ _ h)
      · intro a ha
        exact (Finset.mem_filter.1 ha).2
      · intro t ht hn'
        have e : s'.filter (fun a => t ≤ w a) = s.filter (fun a => t ≤ w a) := by
          ext x
          simp only [s', Finset.mem_filter]
          constructor
          · rintro ⟨⟨hx,_⟩,htx⟩; exact ⟨hx,htx⟩
          · rintro ⟨hx,htx⟩; exact ⟨⟨hx,lt_of_lt_of_le ht htx⟩,htx⟩
        rw [e] at hn' ⊢
        exact hl t ((hb z hz).trans ht) hn'
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hsame : ∑ a ∈ s', (w a - w z) * g a = ∑ a ∈ s, (w a - w z) * g a := by
    apply Finset.sum_filter_of_ne
    intro a ha hne
    exact lt_of_le_of_ne (hzmin a ha) (by intro h; exact hne (by simp [h]))
  have hpos := mul_pos (sub_pos.mpr (hb z hz)) hsum
  rw [hsame] at htail
  calc
    0 < (w z - b) * (∑ a ∈ s, g a) + ∑ a ∈ s, (w a - w z) * g a := by linarith
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
termination_by s.card

theorem exists_good_positive_level {α : Type*} [Fintype α] (w g : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hn : ∃ a, 0 < w a) (hc : ∑ a, w a * g a ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ (Finset.univ.filter (fun a => t ≤ w a)).Nonempty ∧
        ∑ a ∈ Finset.univ.filter (fun a => t ≤ w a), g a ≤ 0 := by
  classical
  by_contra h
  push Not at h
  let s := Finset.univ.filter (fun a => 0 < w a)
  have hs : s.Nonempty := by
    obtain ⟨a,ha⟩ := hn
    exact ⟨a,by simpa [s]⟩
  have H := integral_layers s w g 0 (by intro a ha; exact (Finset.mem_filter.1 ha).2)
    (by
      intro t ht hne
      have e : s.filter (fun a => t ≤ w a) = Finset.univ.filter (fun a => t ≤ w a) := by
        ext a
        simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
        exact fun ha => lt_of_lt_of_le ht ha
      rw [e] at hne ⊢
      exact h t ht hne) hs
  simp only [sub_zero] at H
  have e : ∑ a ∈ s, w a * g a = ∑ a, w a * g a := by
    apply Finset.sum_filter_of_ne
    intro a _ ha; exact lt_of_le_of_ne (hw a) (by intro hh; exact ha (by simp [← hh]))
  linarith

#print axioms exists_good_positive_level
end FranklWeighted
