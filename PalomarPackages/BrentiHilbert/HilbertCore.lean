module
public import FMPBinomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity

@[expose] public section
open Polynomial Finset
namespace BrentiHilbert

noncomputable def B (d : ℕ) (s : ℤ) : ℚ[X] := FMPAlgebra.chooseP (d+s) d

noncomputable def shift (P : ℚ[X]) (a : ℤ) : ℚ[X] := P.comp (X+C (a:ℚ))

theorem shift_B (d : ℕ) (s a : ℤ) : shift (B d s) a = B d (s+a) := by
  apply FMPAlgebra.eval_nat_ext
  intro t
  simp only [shift, eval_comp, eval_add, eval_X, eval_C, B, FMPAlgebra.chooseP_eval]
  push_cast
  congr 1
  ring

theorem shift_add (P Q : ℚ[X]) (a : ℤ) :
    shift (P+Q) a = shift P a+shift Q a := by simp [shift,add_comp]

theorem shift_sub (P Q : ℚ[X]) (a : ℤ) :
    shift (P-Q) a = shift P a-shift Q a := by simp [shift,sub_comp]

theorem shift_sum (S : Finset α) (f : α → ℚ[X]) (a : ℤ) :
    shift (∑ i∈S,f i) a = ∑ i∈S, shift (f i) a := by simp [shift, Polynomial.sum_comp]

theorem shift_shift (P : ℚ[X]) (a b : ℤ) :
    shift (shift P a) b = shift P (a+b) := by
  apply FMPAlgebra.eval_nat_ext
  intro t
  simp only [shift,eval_comp,eval_add,eval_X,eval_C]
  push_cast
  congr 1
  ring

@[simp] theorem shift_zero (P : ℚ[X]) : shift P 0=P := by simp [shift]

@[simp] theorem B_zero (s:ℤ) : B 0 s=1 := by simp [B,FMPAlgebra.chooseP_zero]

theorem B_pascal (d : ℕ) (s : ℤ) : B (d+1) (s+1)= B (d+1) s + B d (s+1) := by
  unfold B
  convert FMPAlgebra.chooseP_pascal ((d:ℤ)+s+1) d using 1 <;> push_cast <;> ring

noncomputable def top (d a : ℕ) : ℚ[X] := ∑ i∈Finset.range a, B d (-(i:ℤ))

/-- Exact recursive form of the canonical Gotzmann binomial representation. -/
def HilbertAt : ℕ → ℚ[X] → Prop
  | 0,P => ∃ a : ℕ, P=C (a:ℚ)
  | d+1,P => ∃ a : ℕ, ∃ R : ℚ[X], HilbertAt d R ∧ P=top (d+1) a+shift R (-(a:ℤ))

theorem hilbert_reduce (d a : ℕ) (P : ℚ[X])
    (h : HilbertAt d (shift (P-top (d+1) a) a)) :
    HilbertAt (d+1) P := by
  refine ⟨a, _, h, ?_⟩
  rw [shift_shift, add_neg_cancel, shift_zero]
  ring

theorem hilbert_zero (d : ℕ) : HilbertAt d 0 := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih => exact ⟨0,0,ih,by simp [top]⟩

theorem hilbert_B (d : ℕ) : HilbertAt d (B d 0) := by
  cases d with
  | zero => exact ⟨1,by simp⟩
  | succ d => exact ⟨1,0,hilbert_zero d,by simp [top,shift]⟩

/-- Pascal telescoping on a natural increasing interval. -/
theorem B_diff_up (d : ℕ) (s : ℤ) (a : ℕ) :
    B (d+1) (s+a)-B (d+1) s = ∑ j∈Finset.range a,B d (s+(j:ℤ)+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc, B_pascal, ← ih]
    ring

/-- Pascal telescoping on a natural decreasing interval. -/
theorem B_diff_down (d : ℕ) (s : ℤ) (a : ℕ) :
    B (d+1) s-B (d+1) (s-a) = ∑ j∈Finset.range a,B d (s-(j:ℤ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.cast_succ, ← sub_sub, ← ih]
    have hh := B_pascal d (s-(a:ℤ)-1)
    rw [sub_add_cancel] at hh
    rw [hh]
    ring

end BrentiHilbert
