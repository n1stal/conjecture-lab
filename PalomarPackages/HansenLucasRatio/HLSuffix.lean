module
public import HLCovariance
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace HL
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000

lemma sum_indicator_tail (n i : ℕ) :
    (∑ v ∈ range n, if i ≤ v then (1:ℝ) else 0) = (n-i:ℕ) := by
  rw [← sum_filter]
  have h : (range n).filter (fun v=>i ≤ v)=Ico i n := by ext v; simp; omega
  rw [h,sum_const,Nat.card_Ico]
  simp

lemma suffix_leaf_mass {n r i : ℕ} (hi : i < n) (hir : i < r) :
    (∑ v ∈ range n,suffix r i v)=1 := by
  simp only [suffix,ite_eq_left hir]
  simp [sum_ite_eq,hi]

lemma suffix_root_mass (n r:ℕ) :
    (∑ v ∈ range n,suffix r r v)=0 := by simp [suffix]

lemma suffix_tail_mass {n r i : ℕ} (hi : r < i) :
    (∑ v ∈ range n,suffix r i v)=(n-i:ℕ) := by
  simp only [suffix,ite_eq_right (not_lt_of_ge hi.le),hi,true_and]
  exact sum_indicator_tail n i

lemma suffix_pair_tail {n r i j : ℕ} (hi : r < i) (hj : r < j) :
    (∑ v ∈ range n,suffix r i v*suffix r j v)=(n-max i j:ℕ) := by
  rw [← sum_indicator_tail n (max i j)]
  apply sum_congr rfl
  intro v hv
  simp only [suffix,ite_eq_right (not_lt_of_ge hi.le),ite_eq_right (not_lt_of_ge hj.le),hi,hj,true_and,max_le_iff]
  by_cases h₁ : i ≤ v <;> by_cases h₂ : j ≤ v <;> simp [h₁,h₂]

lemma suffix_pair_leaf {n r i j : ℕ} (hi : i < n) (hir : i < r) (hjr : j < r) :
    (∑ v ∈ range n,suffix r i v*suffix r j v) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [suffix,ite_eq_left hir]
    simp_rw [ite_mul,one_mul,zero_mul]
    simp [sum_ite_eq,hi]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro v hv
    simp only [suffix,ite_eq_left hir,ite_eq_left hjr]
    by_cases h₁ : i=v <;> by_cases h₂ : j=v
    · omega
    all_goals simp [h₁,h₂]

lemma suffix_pair_mixed {n r i j : ℕ} (hir : i < r) (hrj : r < j) :
    (∑ v ∈ range n,suffix r i v*suffix r j v)=0 := by
  apply sum_eq_zero
  intro v hv
  simp only [suffix,ite_eq_left hir,ite_eq_right (not_lt_of_ge hrj.le),hrj,true_and]
  by_cases h : i=v
  · have hvj : ¬j ≤ v := by omega
    simp [h,hvj]
  · simp [h]

lemma covSymm (n r i j:ℕ) : covScaled n r i j=covScaled n r j i := by
  unfold covScaled
  have h : (∑ v ∈ range n,suffix r i v*suffix r j v)=∑ v ∈ range n,suffix r j v*suffix r i v := by
    apply sum_congr rfl
    intro v hv
    ring
  rw [h]
  ring

noncomputable def kernelN (n t u : ℕ) : ℝ :=
  (min t u:ℕ)*((n:ℝ)-(max t u:ℕ))

lemma kernel_symm (n t u:ℕ) : kernelN n t u=kernelN n u t := by simp [kernelN,min_comm,max_comm]
lemma kernel_of_le {n t u:ℕ} (h:t ≤ u) : kernelN n t u=(t:ℝ)*((n:ℝ)-u) := by
  simp [kernelN,min_eq_left h,max_eq_right h]

lemma cov_tail {n r i j : ℕ} (hi:i < n) (hj:j < n) (hir:r < i) (hjr:r < j) :
    covScaled n r i j=kernelN n (n-i) (n-j) := by
  unfold covScaled
  rw [suffix_pair_tail hir hjr,suffix_tail_mass hir,suffix_tail_mass hjr]
  by_cases hij : i ≤ j
  · rw [max_eq_right hij,kernel_symm,kernel_of_le (by omega : n-j ≤ n-i)]
    push_cast [Nat.cast_sub hi.le,Nat.cast_sub hj.le]
    ring
  · rw [max_eq_left (by omega : j ≤ i),kernel_of_le (by omega : n-i ≤ n-j)]
    push_cast [Nat.cast_sub hi.le,Nat.cast_sub hj.le]
    ring

lemma cov_other_sq {n r i j:ℕ} (hi:i < n) (hj:j < n) (h : ¬(r < i ∧ r < j)) :
    (covScaled n r i j)^2 ≤ (n:ℝ)^2 := by
  have rootzero : ∀ v,suffix r r v=0 := by intro v; simp [suffix]
  by_cases hri : i=r
  · subst i; simp [covScaled,rootzero]
  by_cases hrj : j=r
  · subst j; simp [covScaled,rootzero]
  by_cases hir : i < r
  · by_cases hjr:j < r
    · rw [covScaled,suffix_pair_leaf hi hir hjr,suffix_leaf_mass hi hir,suffix_leaf_mass hj hjr]
      by_cases he:i=j
      · simp [he]
        have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      · simp [he]
        have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
    · rw [covScaled,suffix_pair_mixed hir (by omega : r < j),suffix_leaf_mass hi hir,suffix_tail_mass (by omega : r < j)]
      push_cast [Nat.cast_sub hj.le]
      have hj0 : (0:ℝ) ≤ j := by positivity
      have hjn : (j:ℝ) ≤ n := by exact_mod_cast hj.le
      nlinarith [mul_nonneg hj0 (sub_nonneg.mpr hjn)]
  · have hjr:j < r := by omega
    rw [covSymm,covScaled,suffix_pair_mixed hjr (by omega : r < i),suffix_leaf_mass hj hjr,suffix_tail_mass (by omega : r < i)]
    push_cast [Nat.cast_sub hi.le]
    have hi0 : (0:ℝ) ≤ i := by positivity
    have hin : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hin)]

lemma tail_reindex (n r:ℕ) (hr:r < n) (f:ℕ→ℝ) :
    (∑ i ∈ range n,if r < i then f (n-i) else 0)=∑ t ∈ range (n-r-1),f (t+1) := by
  rw [← sum_filter]
  apply sum_bij (fun i hi=>n-i-1)
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    simp only [mem_range]; omega
  · intro a ha b hb he
    simp only [mem_filter,mem_range] at ha hb
    omega
  · intro t ht
    simp only [mem_range] at ht
    refine ⟨n-t-1,?_ ,?_⟩
    · simp only [mem_filter,mem_range]; omega
    · omega
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    congr 1; omega

lemma tail_double_reindex (n r:ℕ) (hr:r < n) (f:ℕ→ℕ→ℝ) :
    (∑ i ∈ range n,∑ j ∈ range n,if r < i ∧ r < j then f (n-i) (n-j) else 0)
      =∑ t ∈ range (n-r-1),∑ u ∈ range (n-r-1),f (t+1) (u+1) := by
  calc
    _ = ∑ i ∈ range n,if r < i then ∑ j ∈ range n,if r < j then f (n-i) (n-j) else 0 else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h:r < i <;> simp [h]
    _ = _ := by
      simp_rw [tail_reindex n r hr]
      exact tail_reindex n r hr (fun t=>∑ u ∈ range (n-r-1),f t (u+1))

lemma cov_sq_bound (n r:ℕ) (hr:r < n) :
    (∑ i ∈ range n,∑ j ∈ range n,(covScaled n r i j)^2) ≤ (∑ t ∈ range (n-r-1),∑ u ∈ range (n-r-1),(kernelN n (t+1) (u+1))^2)+(n:ℝ)^4 := by
  have h := tail_double_reindex n r hr (fun t u=>(kernelN n t u)^2)
  rw [←h]
  calc
    _ ≤ ∑ i ∈ range n,∑ j ∈ range n,
        ((if r < i ∧ r < j then (kernelN n (n-i) (n-j))^2 else 0)+(n:ℝ)^2) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases h:r < i ∧ r < j
      · simp [h,cov_tail (mem_range.mp hi) (mem_range.mp hj) h.1 h.2]
      · simp [h,cov_other_sq (mem_range.mp hi) (mem_range.mp hj) h]
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      ring

end HL
