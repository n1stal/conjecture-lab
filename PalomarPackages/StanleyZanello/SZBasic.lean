module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
@[expose] public section
open Finset
namespace SZ

/-- Number of solutions of 2x₂+⋯+(n+1)xₙ₊₁=t in nonnegative integers. -/
def part : ℕ → ℕ → ℕ
  | 0, t => if t=0 then 1 else 0
  | n+1, t => ∑ j ∈ range (t/(n+2)+1), part n (t-(n+2)*j)

def partZ (n : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then 0 else (part n t.toNat : ℤ)

lemma part_succ (n t : ℕ) :
    part (n+1) t = ∑ j ∈ range (t/(n+2)+1), part n (t-(n+2)*j) := rfl

lemma part_add (n t : ℕ) :
    part (n+1) (t+n+2) = part n (t+n+2) + part (n+1) t := by
  rw [part_succ,part_succ]
  have he : (t+n+2)/(n+2)+1=t/(n+2)+2 := by
    rw [show t+n+2=t+(n+2) by omega, Nat.add_div_right t (by omega : 0<n+2)]
  rw [he, sum_range_succ']
  simp only [Nat.mul_zero, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Nat.mul_succ]
  congr 1
  omega

lemma part_mono (n t:ℕ) : part n t ≤ part (n+1) t := by
  rw [part_succ]
  calc
    part n t = part n (t-(n+2)*0) := by simp
    _ ≤ ∑ j ∈ range (t/(n+2)+1), part n (t-(n+2)*j) :=
      single_le_sum (f := fun j => part n (t-(n+2)*j)) (fun _ _ => Nat.zero_le _) (by simp)

lemma part_shift (n t d:ℕ) (hd : 2≤d) (hn:d≤n+1) :
    part n t ≤ part n (t+d) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases h : d=n+2
    · subst d
      simpa [Nat.add_assoc] using Nat.le_add_left (part (n+1) t) (part n (t+n+2)) |>.trans_eq (part_add n t).symm
    · have hn' : d≤n+1 := by omega
      rw [part_succ, part_succ]
      calc
        (∑ j ∈ range (t/(n+2)+1), part n (t-(n+2)*j)) ≤
          ∑ j ∈ range (t/(n+2)+1), part n (t+d-(n+2)*j) := by
            apply sum_le_sum
            intro j hj
            have hj' : j≤t/(n+2) := by simpa [mem_range] using hj
            have hlt : (n+2)*j≤t := by
              rw [Nat.mul_comm]
              exact (Nat.le_div_iff_mul_le (by omega)).mp hj'
            have he : t-(n+2)*j+d=t+d-(n+2)*j := by omega
            rw [←he]
            exact ih _ hn'
        _ ≤ ∑ j ∈ range ((t+d)/(n+2)+1), part n (t+d-(n+2)*j) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by apply Nat.succ_le_succ; exact Nat.div_le_div_right (by omega))) (fun _ _ _ => Nat.zero_le _)

lemma part_shift_other (n t d:ℕ) (hn : 2≤n) (hd:d≠1) :
    part n t ≤ part n (t+d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hz : d=0
    · simp [hz]
    by_cases h2 : d=2
    · subst d; exact part_shift n t 2 (by omega) (by omega)
    by_cases h3 : d=3
    · subst d; exact part_shift n t 3 (by omega) (by omega)
    have hd4:4≤d := by omega
    calc
      part n t ≤ part n (t+(d-2)) := ih (d-2) (by omega) (by omega)
      _ ≤ part n (t+(d-2)+2) := part_shift n _ 2 (by omega) (by omega)
      _ = part n (t+d) := by congr 1; omega

lemma partZ_nonneg (n:ℕ) (t:ℤ) : 0≤partZ n t := by
  simp [partZ]; split <;> positivity

/-- The first difference of the Gaussian polynomial for the k×A rectangle.
The coefficient formula is the direct expansion of
(1-q) prod_{i=1}^k (1-q^{A+i})/(1-q^i). -/
def firstDiff (k A : ℕ) (r : ℤ) : ℤ :=
  ∑ S ∈ (range k).powerset,
    (-1:ℤ)^S.card * partZ (k-1) (r - (∑ i ∈ S, (A+i+1:ℕ):ℕ))

lemma firstDiff_early (k A:ℕ) (r:ℤ) (hr:r≤A) :
    firstDiff k A r = partZ (k-1) r := by
  unfold firstDiff
  rw [sum_eq_single ∅]
  · simp
  · intro S hS hne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    have hs : A+i+1 ≤ ∑ j ∈ S, (A+j+1) := single_le_sum (f := fun j => A+j+1) (fun _ _ => Nat.zero_le _) hi
    have hb : r - (∑ i ∈ S, (A+i+1:ℕ):ℕ) < 0 := by exact_mod_cast (show r-(∑ i ∈ S, (A+i+1:ℕ):ℕ) < 0 by omega)
    rw [partZ, ite_eq_left hb]; simp
  · simp

end SZ
