module
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Oscillation

def c2 (N : ℕ) : ℤ := if N % 3 = 0 then 1 else if N % 3 = 1 then -1 else 0

def evenSum (r : ℕ) : ℤ := (r:ℤ)^2 - 2*r + if r % 3 = 1 then 1 else 0

def oddSum (r : ℕ) : ℤ := (r:ℤ)^2 - r - if r % 3 = 2 then 1 else 0

theorem even_recurrence (m : ℕ) (hm : 2 ≤ m) :
    evenSum (m+1) = evenSum (m-1) + 2*(oddSum m-oddSum (m-1))-c2 (2*m) := by
  unfold evenSum oddSum c2
  have hsub : ((m-1:ℕ):ℤ) = (m:ℤ)-1 := by omega
  push_cast [hsub]
  have hr : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases hr with hr|hr|hr <;>
    split_ifs <;> first | omega | ring

theorem odd_recurrence (m : ℕ) (hm : 2 ≤ m) :
    oddSum (m+1) = oddSum (m-1) + 2*(evenSum (m+1)-evenSum m)+c2 (2*m+1) := by
  unfold evenSum oddSum c2
  have hsub : ((m-1:ℕ):ℤ) = (m:ℤ)-1 := by omega
  push_cast [hsub]
  have hr : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases hr with hr|hr|hr <;>
    split_ifs <;> first | omega | ring

theorem recurrence_unique (A B : ℕ → ℤ)
    (hA1 : A 1 = 0) (hA2 : A 2 = 0) (hB1 : B 1 = 0) (hB2 : B 2 = 1)
    (hA : ∀ m, 2≤m → A (m+1)=A (m-1)+2*(B m-B (m-1))-c2 (2*m))
    (hB : ∀ m, 2≤m → B (m+1)=B (m-1)+2*(A (m+1)-A m)+c2 (2*m+1)) :
    ∀ r, 1≤r → A r = evenSum r ∧ B r = oddSum r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases h1:r=1
    · subst r; norm_num [hA1,hB1,evenSum,oddSum]
    by_cases h2:r=2
    · subst r; norm_num [hA2,hB2,evenSum,oddSum]
    have hm : 2≤r-1 := by omega
    have hmp : r-1+1=r := by omega
    have hp := ih (r-1) (by omega) (by omega)
    have hpp := ih (r-1-1) (by omega) (by omega)
    have he := hA (r-1) hm
    have hoe := even_recurrence (r-1) hm
    rw [hmp, hp.2, hpp.1, hpp.2] at he
    rw [hmp] at hoe
    have hAr : A r=evenSum r := he.trans hoe.symm
    have ho := hB (r-1) hm
    have hoo := odd_recurrence (r-1) hm
    rw [hmp,hAr,hp.1,hpp.2] at ho
    rw [hmp] at hoo
    exact ⟨hAr,ho.trans hoo.symm⟩

#print axioms recurrence_unique
end Oscillation
