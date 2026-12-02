module

public import PancakeSourceInf
public import PancakeEven
public import PancakeThree
public import PancakeSix

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section

theorem source_classification_of_five
    (h5 : ∀ n:ℕ,2≤n→normalizedFullGap 5 n=normalizedSchreierGap 5 n)
    (m n:ℕ) [NeZero m] (hm:2≤m) (hn:2≤n) :
    sInf (sourceFullRayleigh m n)=sInf (sourceSchRayleigh m n) ↔
      (m≤5∨(m=6∧7≤n)) := by
  obtain ⟨hF,hS⟩ := sourceRayleigh_scale_actual (m:=m) (n:=n) hm (by omega)
  rw [hF,hS,source_gap_eq_iff]
  have hmCases : m=2∨m=3∨m=4∨m=5∨m=6∨7≤m := by omega
  rcases hmCases with rfl|rfl|rfl|rfl|rfl|h7
  · obtain ⟨h1,h2⟩:=burnt_gap_equality n (by omega)
    simp [h1,h2]
  · obtain ⟨h1,h2⟩:=three_gap_equality n hn
    simp [h1,h2]
  · obtain ⟨h1,h2⟩:=four_gap_equality n hn
    simp [h1,h2]
  · simp [h5 n hn]
  · by_cases hN:7≤n
    · obtain ⟨h1,h2⟩:=six_large_gap_equality n hN
      simp [h1,h2,hN]
    · have hs := six_small_gap_strict n hn (by omega)
      simp [ne_of_lt hs,hN]
  · have hs:=seven_gap_strict h7 hn
    have hnot:¬(m≤5∨(m=6∧7≤n)) := by omega
    simp [ne_of_lt hs,hnot]

theorem source_strict_outside_cases (m n:ℕ) [NeZero m] (hm:2≤m) (hn:2≤n)
    (hout:¬(m≤5∨(m=6∧7≤n))) :
    sInf (sourceFullRayleigh m n)<sInf (sourceSchRayleigh m n) := by
  obtain ⟨hF,hS⟩:=sourceRayleigh_scale_actual (m:=m) (n:=n) hm (by omega)
  rw [hF,hS,source_gap_lt_iff]
  have h:m=6∨7≤m := by omega
  rcases h with rfl|h7
  · exact six_small_gap_strict n hn (by omega)
  · exact seven_gap_strict h7 hn

#print axioms source_classification_of_five
#print axioms source_strict_outside_cases
end
end Pancake
