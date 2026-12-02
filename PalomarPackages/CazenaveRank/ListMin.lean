module

public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic
@[expose] public section

namespace CazenaveRank
theorem prefix_shift (a : ℕ) (l : List ℕ) (k : ℕ)
    (hs : (a::l).Pairwise (·≤·)) (hk : k≤l.length) :
    ((a::l).take k).sum ≤ (l.take k).sum := by
  induction k generalizing a l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons b l =>
      have hp := List.pairwise_cons.mp hs
      have hab : a≤b := hp.1 b (by simp)
      have hrec := ih b l hp.2 (by simpa using hk)
      simp only [List.take_succ_cons,List.sum_cons]
      exact Nat.add_le_add hab hrec

/-- The first k elements of a sorted list minimize the sum among all k-element sublists. -/
theorem sorted_take_min {l s : List ℕ}
    (hsub : s.Sublist l) (hs : l.Pairwise (·≤·)) :
    (l.take s.length).sum ≤ s.sum := by
  induction hsub with
  | slnil => simp
  | cons a h ih =>
    have hl := h.length_le
    have h' := prefix_shift a _ _ hs hl
    exact h'.trans (ih (List.pairwise_cons.mp hs).2)
  | cons_cons a h ih =>
    simp only [List.length_cons,List.take_succ_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih (List.pairwise_cons.mp hs).2) _
end CazenaveRank
#print axioms CazenaveRank.sorted_take_min

