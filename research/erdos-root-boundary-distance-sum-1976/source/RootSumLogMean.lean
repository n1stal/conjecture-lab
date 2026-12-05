module
public import RootSumLiteral
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- Strict logarithmic mean inequality, with equality only for constant
coordinates, proved directly by the log(x)<=x−1 inequality. -/
theorem log_mean {n : ℕ} (hn : 0<n) (r : Fin n→ℝ) (hr : ∀i,0<r i)
    (A : ℝ) (hA : 0<A) (hmean : ∑i,r i=(n:ℝ)*A) :
    (∑i,log (r i))≤(n:ℝ)*log A ∧
      ((∃i,r i≠A)→(∑i,log (r i))<(n:ℝ)*log A) := by
  let f : Fin n→ℝ := fun i=>log A+r i/A-1
  have hle (i : Fin n) : log (r i)≤f i := by
    have h := log_le_sub_one_of_pos (div_pos (hr i) hA)
    rw [log_div (hr i).ne' hA.ne'] at h
    dsimp [f]
    linarith
  have hlt (i : Fin n) (hi : r i≠A) : log (r i)<f i := by
    have hne : r i/A≠1 := by
      intro he
      apply hi
      exact (div_eq_iff hA.ne').mp he |>.trans (one_mul A)
    have h := log_lt_sub_one_of_pos (div_pos (hr i) hA) hne
    rw [log_div (hr i).ne' hA.ne'] at h
    dsimp [f]
    linarith
  have hsum : ∑i,f i=(n:ℝ)*log A := by
    dsimp [f]
    simp only [sum_sub_distrib,sum_add_distrib,←Finset.sum_div,hmean,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_div_cancel_right₀ _ hA.ne']
    ring
  constructor
  · rw [←hsum]
    exact sum_le_sum fun i _=>hle i
  · rintro ⟨i,hi⟩
    rw [←hsum]
    exact Finset.sum_lt_sum (fun j _=>hle j) ⟨i,mem_univ i,hlt i hi⟩

end Erdos1976RootSum
