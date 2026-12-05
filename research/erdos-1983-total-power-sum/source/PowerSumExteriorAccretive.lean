module
public import PowerSumBase
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

namespace Erdos1983PowerSum
open Finset
open scoped BigOperators Classical

/-- A backward-triangular geometric convolution after reversing the vector.
This finite recurrence is used instead of matrix inverses or spectra. -/
def forwardAcc (w : ℂ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => x k + w * forwardAcc w x k

theorem forwardAcc_eq_sum (w : ℂ) (x : ℕ → ℂ) (i : ℕ) :
    forwardAcc w x (i + 1) =
      ∑ j ∈ range (i + 1), w ^ (i-j) * x j := by
  induction i with
  | zero => simp [forwardAcc]
  | succ i ih =>
    change x (i+1) + w * forwardAcc w x (i+1) =
      ∑ j ∈ range (i+1+1), w ^ (i+1-j) * x j
    calc
      _ = x (i+1) + ∑ j ∈ range (i+1), w * (w^(i-j) * x j) := by
        rw [ih, Finset.mul_sum]
      _ = (∑ j ∈ range (i+1), w^(i+1-j) * x j) + x (i+1) := by
        apply (add_comm _ _).trans
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hidx : i+1-j = (i-j)+1 := by
          have := Finset.mem_range.mp hj
          omega
        rw [hidx,pow_succ]
        ring
      _ = _ := by
        symm
        rw [Finset.sum_range_succ]
        simp

/-- Scalar polarization identity underlying inverse-contraction accretivity. -/
theorem exterior_polarization (u v : ℂ) :
    2 * ((u+v) * star (u:ℂ)).re - ‖u‖^2 = ‖u+v‖^2 - ‖v‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem forwardAcc_energy (w : ℂ) (x : ℕ → ℂ) (hw : ‖w‖ ≤ 1) (N : ℕ) :
    (∑ i ∈ range N, ‖x i‖^2) + ‖forwardAcc w x N‖^2 ≤
      2 * ∑ i ∈ range N, (forwardAcc w x (i+1) * star (x i)).re := by
  induction N with
  | zero => simp [forwardAcc]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := exterior_polarization (x N) (w * forwardAcc w x N)
    change 2 * (forwardAcc w x (N+1) * star (x N)).re - ‖x N‖^2 =
      ‖forwardAcc w x (N+1)‖^2 - ‖w * forwardAcc w x N‖^2 at hstep
    have hn := norm_nonneg (forwardAcc w x N)
    have hmul : ‖w * forwardAcc w x N‖ ≤ ‖forwardAcc w x N‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hw hn
    have hs : ‖w * forwardAcc w x N‖^2 ≤ ‖forwardAcc w x N‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    linarith

theorem forwardAcc_half (w : ℂ) (x : ℕ → ℂ) (hw : ‖w‖ ≤ 1) (N : ℕ) :
    (∑ i ∈ range N, ‖x i‖^2) / 2 ≤
      ∑ i ∈ range N, (forwardAcc w x (i+1) * star (x i)).re := by
  linarith [forwardAcc_energy w x hw N, sq_nonneg ‖forwardAcc w x N‖]

/-- Each shifted coordinate energy is bounded by the original energy when
the sequence vanishes after its finite support. -/
theorem exterior_shift_energy (x : ℕ → ℂ) (N k : ℕ)
    (hx : ∀ i ≥ N, x i = 0) :
    (∑ i ∈ range N, ‖x (i+k)‖^2) ≤ ∑ i ∈ range N, ‖x i‖^2 := by
  have he : (∑ i ∈ range N, ‖x i‖^2) =
      ∑ i ∈ range (k+N), ‖x i‖^2 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hni
    have hge : N ≤ i := by simpa only [Finset.mem_range, not_lt] using hni
    rw [hx i hge]
    simp
  rw [Finset.sum_range_add] at he
  have hnn : 0 ≤ ∑ i ∈ range k, ‖x i‖^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have he' : (∑ i ∈ range N, ‖x (i+k)‖^2) =
      ∑ i ∈ range N, ‖x (k+i)‖^2 := by
    simp only [Nat.add_comm]
  linarith

theorem exterior_shift_form (a : ℂ) (x : ℕ → ℂ) (N k : ℕ)
    (hx : ∀ i ≥ N, x i = 0) :
    (∑ i ∈ range N, ((a * x (i+k)) * star (x i)).re) ≤
      ‖a‖ * ∑ i ∈ range N, ‖x i‖^2 := by
  have ht : ∀ i : ℕ, ((a * x (i+k)) * star (x i)).re ≤
      ‖a‖ * ((‖x (i+k)‖^2+‖x i‖^2)/2) := by
    intro i
    calc
      _ ≤ ‖a * x (i+k) * star (x i)‖ := Complex.re_le_norm _
      _ = ‖a‖ * (‖x (i+k)‖ * ‖x i‖) := by
        simp only [norm_mul, norm_star, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x (i+k)‖-‖x i‖)])
        (norm_nonneg _)
  calc
    _ ≤ ∑ i ∈ range N, ‖a‖ * ((‖x (i+k)‖^2+‖x i‖^2)/2) :=
      Finset.sum_le_sum (fun i _ => ht i)
    _ = ‖a‖ * (((∑ i ∈ range N, ‖x (i+k)‖^2)+
        (∑ i ∈ range N, ‖x i‖^2))/2) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [exterior_shift_energy x N k hx])
        (norm_nonneg _)

#print axioms forwardAcc_half
#print axioms exterior_shift_form
end Erdos1983PowerSum
