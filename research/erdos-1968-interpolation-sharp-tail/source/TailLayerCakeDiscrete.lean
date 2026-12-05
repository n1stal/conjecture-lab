module
public import TailBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset
open scoped Classical BigOperators

private theorem truncated_increment_mul {u v:ℝ} (hu:0≤u) (huv:u≤v) :
    (min 2 v-min 2 u)*v ≤ 2*(v-u) := by
  by_cases hv:v≤2
  · rw [min_eq_right hv,min_eq_right (huv.trans hv)]
    simpa only [mul_comm (v-u) v,mul_comm (v-u) 2] using
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr huv)
  · have h2v:2≤v := le_of_not_ge hv
    rw [min_eq_left h2v]
    by_cases hu2:u≤2
    · rw [min_eq_right hu2]
      nlinarith only [mul_le_mul_of_nonneg_left h2v hu]
    · rw [min_eq_left (le_of_not_ge hu2),sub_self,zero_mul]
      positivity

private theorem truncated_relu_increment {u v z:ℝ} (huv:u≤v) :
    max 0 (min 2 v-z)-max 0 (min 2 u-z) ≤
      if z<v then min 2 v-min 2 u else 0 := by
  by_cases hz:z<v
  · rw [if_pos hz]
    have huv' : min 2 u ≤ min 2 v := min_le_min_left 2 huv
    by_cases h₁:0≤min 2 u-z
    · rw [max_eq_right h₁,max_eq_right (by linarith : 0≤min 2 v-z)]
      linarith
    · rw [max_eq_left (le_of_not_ge h₁)]
      by_cases h₂:0≤min 2 v-z
      · rw [max_eq_right h₂]; linarith
      · rw [max_eq_left (le_of_not_ge h₂)]; linarith
  · rw [if_neg hz,max_eq_left (by linarith [min_le_right 2 v] : min 2 v-z≤0),
      max_eq_left (by linarith [min_le_right 2 u] : min 2 u-z≤0),sub_self]

/-- Exact finite layer-cake inequality with a clipped cumulative window.
It is pointwise for *any* nonnegative distance Z and arbitrary nonnegative
monotone windows W. No continuity in the scale or Fubini in that parameter
is needed. The early scales are charged once, later scales by the relative
increments, including the crossing of the clipping level two. -/
theorem finite_layercake_bound {W w:ℕ→ℝ} {b Z:ℝ} {j J:ℕ}
    (hj:j≤J) (hW:Monotone W) (hW0:W 0=0) (hZ:0≤Z) (hb:0≤b)
    (hstep:∀ k, k<J→W (k+1)-W k=b*W (k+1)*w (k+1)) (hwn:∀ k,0≤w k) :
    max 0 (min 2 (W J)-Z) ≤ 2*(if Z<W j then 1 else 0)+
      2*b*∑ k∈Finset.Ico j J, w (k+1)*(if Z<W (k+1) then 1 else 0) := by
  classical
  have hWn (k:ℕ) : 0≤W k := by
    rw [←hW0]
    exact hW (Nat.zero_le k)
  let S : ℕ→ℝ := fun k=>max 0 (min 2 (W k)-Z)
  have hfirst:S j ≤ 2*(if Z<W j then 1 else 0) := by
    dsimp only [S]
    by_cases hz:Z<W j
    · rw [if_pos hz,mul_one]
      exact max_le (by norm_num) (by linarith [min_le_left (2:ℝ) (W j)])
    · rw [if_neg hz,mul_zero,max_eq_left (by linarith [min_le_right (2:ℝ) (W j)] : min 2 (W j)-Z≤0)]
  have hrel (k:ℕ) (hk:k<J) : min 2 (W (k+1))-min 2 (W k) ≤ 2*b*w (k+1) := by
    have hmon:=hW (Nat.le_succ k)
    have hmul:=truncated_increment_mul (hWn k) hmon
    rw [hstep k hk] at hmul
    by_cases hz:W (k+1)=0
    · have hz' : W k=0 := le_antisymm (hz ▸ hmon) (hWn k)
      rw [hz,hz',sub_self]
      exact mul_nonneg (mul_nonneg (by norm_num) hb) (hwn (k+1))
    · have hp:0<W (k+1) := lt_of_le_of_ne (hWn _) (Ne.symm hz)
      apply le_of_mul_le_mul_right _ hp
      calc
        _ ≤ 2*(b*W (k+1)*w (k+1)) := hmul
        _ = _ := by ring
  have hs (k:ℕ) (hk:k<J) : S (k+1)-S k ≤ 2*b*(w (k+1)*(if Z<W (k+1) then 1 else 0)) := by
    have hi:=truncated_relu_increment (z:=Z) (hW (Nat.le_succ k))
    change S (k+1)-S k ≤ _ at hi
    by_cases hz:Z<W (k+1)
    · rw [if_pos hz] at hi ⊢
      simpa only [mul_one] using hi.trans (hrel k hk)
    · rw [if_neg hz] at hi ⊢
      simpa only [mul_zero] using hi
  have hsum : (∑ k∈Finset.Ico j J,(S (k+1)-S k))=S J-S j := by
    rw [Finset.sum_Ico_eq_sub _ hj,Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have htot : (∑ k∈Finset.Ico j J, (S (k+1)-S k)) ≤
      ∑ k∈Finset.Ico j J, 2*b*(w (k+1)*(if Z<W (k+1) then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact hs k (Finset.mem_Ico.mp hk).2
  rw [hsum,←Finset.mul_sum] at htot
  change S J ≤ _
  linarith only [hfirst,htot]

end Erdos1968Tail
