module
public import OscArithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Oscillation
open scoped BigOperators

def divisorSum (E : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ s ∈ (Finset.range (r+1)).filter (fun s => 0<s ∧ s∣r), E s

theorem divisorSum_unique (E F : ℕ→ℤ)
    (h : ∀ r, 1≤r → divisorSum E r = divisorSum F r) :
    ∀ r, 1≤r → E r=F r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    let D := (Finset.range (r+1)).filter (fun s => 0<s ∧ s∣r)
    have hrD : r∈D := by simp [D]; omega
    have hs : ∑ s ∈ D.erase r,E s = ∑ s ∈ D.erase r,F s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hne := (Finset.mem_erase.mp hs).1
      have hmem := (Finset.mem_erase.mp hs).2
      have hi := Finset.mem_filter.mp hmem
      have hi1 := Finset.mem_range.mp hi.1
      exact ih s (by omega) hi.2.1
    have hh := h r hr
    change (∑ s∈D,E s)=(∑ s∈D,F s) at hh
    rw [← Finset.sum_erase_add _ _ hrD, ← Finset.sum_erase_add _ _ hrD,hs] at hh
    omega

theorem exact_divisor_sums (E O : ℕ→ℤ)
    (hA1 : divisorSum E 1=0) (hA2:divisorSum E 2=0)
    (hB1 : divisorSum O 1=0) (hB2:divisorSum O 2=1)
    (hA : ∀ m, 2≤m → divisorSum E (m+1) = divisorSum E (m-1) +
      2*(divisorSum O m-divisorSum O (m-1))-c2 (2*m))
    (hB : ∀ m, 2≤m → divisorSum O (m+1) = divisorSum O (m-1) +
      2*(divisorSum E (m+1)-divisorSum E m)+c2 (2*m+1)) :
    ∀ r, 1≤r → divisorSum E r=evenSum r ∧ divisorSum O r=oddSum r :=
  recurrence_unique _ _ hA1 hA2 hB1 hB2 hA hB

theorem band_counterexample_from_sums (E O:ℕ→ℤ)
    (hE:∀ r, 1≤r → divisorSum E r=evenSum r)
    (hO:∀ r, 1≤r → divisorSum O r=oddSum r) :
    E 9=60 ∧ O 7=42 := by
  have h1:=hE 1 (by decide)
  have h3:=hE 3 (by decide)
  have h9:=hE 9 (by decide)
  have h11:=hO 1 (by decide)
  have h7:=hO 7 (by decide)
  have d1 : (Finset.range 2).filter (fun s => 0<s ∧ s∣1) = {1} := by decide
  have d3 : (Finset.range 4).filter (fun s => 0<s ∧ s∣3) = {1,3} := by decide
  have d9 : (Finset.range 10).filter (fun s => 0<s ∧ s∣9) = {1,3,9} := by decide
  have d7 : (Finset.range 8).filter (fun s => 0<s ∧ s∣7) = {1,7} := by decide
  change (∑ s∈(Finset.range 2).filter (fun s=>0<s ∧ s∣1),E s)=evenSum 1 at h1
  change (∑ s∈(Finset.range 2).filter (fun s=>0<s ∧ s∣1),O s)=oddSum 1 at h11
  rw [d1] at h1 h11
  norm_num [evenSum,oddSum] at h1 h11
  simp [divisorSum,d3,evenSum] at h3
  simp [divisorSum,d9,evenSum] at h9
  simp [divisorSum,d7,oddSum] at h7
  omega

#print axioms divisorSum_unique
#print axioms exact_divisor_sums
#print axioms band_counterexample_from_sums
end Oscillation
