module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
@[expose] public section

open scoped BigOperators
namespace RobustSumset

abbrev Word (q d : ℕ) := Fin d → Fin q

noncomputable def avg (q d : ℕ) (f : Word q d → ℝ) : ℝ :=
  (∑ w : Word q d, f w) / (q : ℝ)^d

theorem word_card (q d : ℕ) : Fintype.card (Word q d) = q^d := by
  simp

theorem avg_add (q d : ℕ) (f g : Word q d → ℝ) :
    avg q d (fun w => f w + g w) = avg q d f + avg q d g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (q d : ℕ) (f g : Word q d → ℝ) :
    avg q d (fun w => f w - g w) = avg q d f - avg q d g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_const (q d : ℕ) (hq : 0 < q) (c : ℝ) :
    avg q d (fun _ => c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, word_card, nsmul_eq_mul, Nat.cast_pow]
  have hp : (q:ℝ)^d ≠ 0 := pow_ne_zero _ (by positivity)
  field_simp

theorem avg_mul (q d : ℕ) (c : ℝ) (f : Word q d → ℝ) :
    avg q d (fun w => c * f w) = c * avg q d f := by
  simp only [avg, ← Finset.mul_sum]; ring

theorem avg_mono (q d : ℕ) (f g : Word q d → ℝ)
    (h : ∀ w, f w ≤ g w) : avg q d f ≤ avg q d g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

theorem sum_word_succ (q d : ℕ) (f : Word q (d+1) → ℝ) :
    (∑ w : Word q (d+1), f w) =
      ∑ a : Fin q, ∑ w : Word q d, f (Fin.cons a w) := by
  calc
    (∑ w : Word q (d+1), f w) = ∑ p : Fin q × Word q d, f (Fin.cons p.1 p.2) := by
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin q)) _ _ (by intro x; rfl)).symm
    _ = ∑ a : Fin q, ∑ w : Word q d, f (Fin.cons a w) :=
      Fintype.sum_prod_type (fun p : Fin q × Word q d => f (Fin.cons p.1 p.2))

theorem avg_succ (q d : ℕ) (f : Word q (d+1) → ℝ) :
    avg q (d+1) f =
      (∑ a : Fin q, avg q d (fun w => f (Fin.cons a w))) / q := by
  rw [avg, sum_word_succ, pow_succ]
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem avg_zero (q : ℕ) (f : Word q 0 → ℝ) :
    avg q 0 f = f (fun i => Fin.elim0 i) := by
  simp [avg]; congr 1

theorem avg_ite (q d : ℕ) (s : Finset (Word q d)) :
    avg q d (fun w => if w ∈ s then 1 else 0) = (s.card:ℝ)/(q:ℝ)^d := by
  classical
  rw [avg]
  congr 1
  simp

end RobustSumset
