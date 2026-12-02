module
public import Scalar
public import HLSuffix

@[expose] public section
namespace HL
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

lemma triangle {f:ℕ→ℕ→ℝ} (hsymm:∀i j,f i j=f j i) (m:ℕ) :
    (∑ i ∈ range m,∑ j ∈ range m,f i j) =
      2*(∑ j ∈ range m,∑ i ∈ range (j+1),f i j) - ∑ i ∈ range m,f i i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    conv_lhs =>
      congr
      · congr
        · rfl
        · ext i
          rw [sum_range_succ]
      · rw [sum_range_succ]
    rw [sum_add_distrib,ih]
    have h : (∑ j ∈ range m,f m j)=∑ i ∈ range m,f i m := by
      apply sum_congr rfl
      intro i hi
      exact hsymm m i
    rw [h]
    conv_rhs =>
      congr
      · congr
        · rfl
        · rw [sum_range_succ]
          congr
          · rfl
          · rw [sum_range_succ]
      · rw [sum_range_succ]
    ring

lemma triangle_nonneg_bound {f:ℕ→ℕ→ℝ} (hn:∀ i j,0 ≤ f i j)
    (hsymm:∀i j,f i j=f j i) (m M:ℕ) (hm:m ≤ M) :
    (∑ i ∈ range m,∑ j ∈ range m,f i j) ≤ 2*(∑ j ∈ range M,∑ i ∈ range (j+1),f i j) := by
  rw [triangle hsymm]
  have h1 : 0 ≤ (∑ i ∈ range m,f i i) := sum_nonneg (fun _ _=>hn _ _)
  have h2 : (∑ j ∈ range m,∑ i ∈ range (j+1),f i j) ≤ ∑ j ∈ range M,∑ i ∈ range (j+1),f i j :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _=>sum_nonneg (fun _ _=>hn _ _))
  linarith

lemma sum2_formula (m:ℕ) : (∑ i ∈ range m,((i:ℝ)+1)^2) =
    (m:ℝ)*(m+1)*(2*m+1)/6 := by
  change ps m (fun x=>x^2)=_
  rw [sumPow2]
  ring

lemma sum3_formula (m:ℕ) : (∑ i ∈ range m,((i:ℝ)+1)^3) =
    ((m:ℝ)*(m+1)/2)^2 := by
  change ps m (fun x=>x^3)=_
  rw [sumPow3]
  ring

lemma orig_tail_bound (N:ℕ) :
    (∑ t ∈ range (4*N-1),∑ u ∈ range (4*N-1),(kernelN (6*N) (t+1) (u+1))^2) ≤ tailF N := by
  let f : ℕ→ℕ→ℝ := fun i j=>(kernelN (6*N) (i+1) (j+1))^2
  have hb := triangle_nonneg_bound (f:=f) (fun _ _=>sq_nonneg _) (by intro i j; simp [f,kernel_symm]) (4*N-1) (4*N) (by omega)
  apply hb.trans
  unfold tailF ps
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  have hinner : (∑ i ∈ range (j+1),f i j)=
      ((6*(N:ℝ))-((j:ℝ)+1))^2*(∑ i ∈ range (j+1),((i:ℝ)+1)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hij : i+1 ≤ j+1 := by have := mem_range.mp hi; omega
    dsimp [f]
    rw [kernel_of_le hij]
    push_cast
    ring
  rw [hinner,sum2_formula,Nat.cast_succ]
  ring

noncomputable def tailP (n t:ℕ) : ℝ := (t:ℝ)*((n:ℝ)-t)

lemma tailP_nonneg (n t:ℕ) (ht:t ≤ n) : 0 ≤ tailP n t := by
  unfold tailP
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ht))

lemma challenger_tail_D (N:ℕ) :
    (∑ t ∈ range (3*N),(tailP (6*N) (t+1))^2)=tailD N := by
  unfold tailD ps
  apply sum_congr rfl
  intro i hi
  simp [tailP]

lemma challenger_tail_V (N:ℕ) :
    (∑ t ∈ range (3*N),∑ u ∈ range (3*N),
      kernelN (6*N) (t+1) (u+1)*tailP (6*N) (t+1)*tailP (6*N) (u+1))=tailV N := by
  let n:ℕ := 6*N
  let f:ℕ→ℕ→ℝ := fun i j=>kernelN n (i+1) (j+1)*tailP n (i+1)*tailP n (j+1)
  change (∑ i ∈ range (3*N),∑ j ∈ range (3*N),f i j)=_
  rw [triangle (f:=f) (by intro i j; dsimp [f]; rw [kernel_symm]; ring)]
  unfold tailV ps
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hinner : (∑ i ∈ range (j+1),f i j)=
      ((n:ℝ)-(j+1:ℕ))*tailP n (j+1) *
        ((n:ℝ)*(∑ i ∈ range (j+1),((i:ℝ)+1)^2)-
          (∑ i ∈ range (j+1),((i:ℝ)+1)^3)) := by
    rw [mul_sum (f:=fun i:ℕ=>((i:ℝ)+1)^2), ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hij : i+1 ≤ j+1 := by have := mem_range.mp hi; omega
    dsimp [f,tailP]
    rw [kernel_of_le hij]
    push_cast
    ring
  rw [hinner,sum2_formula,sum3_formula]
  dsimp [f,n,tailP]
  rw [kernel_of_le le_rfl]
  push_cast
  ring

end HL
