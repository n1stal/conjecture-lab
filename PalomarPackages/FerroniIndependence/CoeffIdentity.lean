module
public import Witness
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

def maj (a b j : ℕ) : ℤ :=
  ∑ k ∈ range j, (a.choose (2*j-k):ℤ) * (b.choose k:ℤ)

theorem maj_complement (a b j : ℕ) :
    ((a+b).choose (2*j):ℤ) = maj a b j + maj b a j + (a.choose j:ℤ)*(b.choose j:ℤ) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_mul]
  rw [show (2*j).succ=j+(j+1) by omega, sum_range_add, sum_range_succ']
  -- first range part corresponds maj b a j; second part reflect.
  unfold maj
  rw [show (∑ x ∈ range j, (a.choose x:ℤ)*(b.choose (2*j-x):ℤ)) =
      ∑ x ∈ range j, (b.choose (2*j-x):ℤ)*(a.choose x:ℤ) by apply sum_congr rfl; intros; ring]
  rw [show (∑ x ∈ range j, (a.choose (j+(x+1)):ℤ)*(b.choose (2*j-(j+(x+1))):ℤ)) =
      ∑ x ∈ range j, (a.choose (2*j-x):ℤ)*(b.choose x:ℤ) by
    rw [← sum_range_reflect (fun x => (a.choose (2*j-x):ℤ)*(b.choose x:ℤ)) j]
    apply sum_congr rfl
    intro x hx
    have hxj := mem_range.mp hx
    rw [show 2*j-(j-1-x)=j+(x+1) by omega, show 2*j-(j+(x+1))=j-1-x by omega]]
  simp only [add_zero, show 2*j-j=j by omega]
  ring

theorem maj_step (a b j : ℕ) (hj : 0 < j) :
    maj (a+1) b j = maj a (b+1) j + (a.choose j:ℤ)*(b.choose (j-1):ℤ) := by
  unfold maj
  have h1 : (∑ k ∈ range j, ((a+1).choose (2*j-k):ℤ)*(b.choose k:ℤ)) =
      (∑ k ∈ range j, (a.choose (2*j-k):ℤ)*(b.choose k:ℤ)) +
      (∑ k ∈ range j, (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show 2*j-k=(2*j-k-1)+1 by omega, Nat.choose_succ_succ']
    push_cast
    have : 2*j-k-1+1 = 2*j-k := by omega
    rw [this]
    ring
  have h2 : (∑ k ∈ range j, (a.choose (2*j-k):ℤ)*((b+1).choose k:ℤ)) =
      (∑ k ∈ range j, (a.choose (2*j-k):ℤ)*(b.choose k:ℤ)) +
      (∑ k ∈ range (j-1), (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) := by
    have sum_shift (f : ℕ → ℤ) : ∑ k ∈ range j, f k =
        (∑ k ∈ range (j-1), f (k+1)) + f 0 := by
      nth_rw 1 [show j=(j-1)+1 by omega]
      exact sum_range_succ' f (j-1)
    rw [sum_shift (fun k => (a.choose (2*j-k):ℤ)*((b+1).choose k:ℤ)),
      sum_shift (fun k => (a.choose (2*j-k):ℤ)*(b.choose k:ℤ))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have he : (∑ k ∈ range (j-1), (a.choose (2*j-(k+1)):ℤ)*((b+1).choose (k+1):ℤ)) =
      (∑ k ∈ range (j-1), (a.choose (2*j-(k+1)):ℤ)*(b.choose (k+1):ℤ)) +
      (∑ k ∈ range (j-1), (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [Nat.choose_succ_succ', Nat.sub_add_eq]
      push_cast
      ring
    rw [he]
    ring
  rw [h1,h2,show (∑ k ∈ range j, (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) =
     (∑ k ∈ range (j-1), (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) +
       (a.choose j:ℤ)*(b.choose (j-1):ℤ) by
    have hr : ∑ k ∈ range j, (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ) =
      (∑ k ∈ range (j-1), (a.choose (2*j-k-1):ℤ)*(b.choose k:ℤ)) + (a.choose (2*j-(j-1)-1):ℤ)*(b.choose (j-1):ℤ) := by
      conv_lhs => rw [show j = (j-1)+1 by omega, sum_range_succ]
      simp only [show j-1+1=j by omega]
    rw [hr, show 2*j-(j-1)-1=j by omega]]
  ring

def corr (a m j : ℕ) : ℤ :=
  if j=0 then 0 else ∑ k ∈ range (a+1), (k.choose j:ℤ)*((m-k-1).choose (j-1):ℤ)

theorem corr_maj (a m j : ℕ) (ham : a < m) :
    corr a m j = maj (a+1) (m-a-1) j := by
  by_cases hj : j=0
  · subst j
    simp [corr,maj]
  have hjpos : 0<j := by omega
  induction a with
  | zero =>
    unfold corr maj
    simp only [ite_eq_right hj, zero_add, Nat.sub_zero]
    have hzero : (∑ k ∈ range j, ((1:ℕ).choose (2*j-k):ℤ)*((m-1).choose k:ℤ))=0 := by
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < 2*j-k)]
      simp
    rw [hzero]
    simp [Nat.choose_eq_zero_of_lt hjpos]
  | succ a ih =>
    rw [corr, ite_eq_right hj, sum_range_succ]
    have hip := ih (by omega)
    rw [corr, ite_eq_right hj] at hip
    rw [hip]
    have hm : m-a-1=(m-(a+1)-1)+1 := by omega
    rw [hm, maj_step (a+1) (m-(a+1)-1) j hjpos]

theorem correction3_eq (j : ℕ) : correction3 j = corr 3 1165 j := by
  by_cases hj : j=0
  · simp [correction3,corr,hj]
  have h (k : ℕ) : (if j ≤ k then ch k j * ch (1165-k-1) (j-1) else 0) =
      (k.choose j:ℤ)*((1165-k-1).choose (j-1):ℤ) := by
    by_cases hk : j≤k
    · simp [hk,ch,fastChoose_eq]
    · simp [hk,Nat.choose_eq_zero_of_lt (by omega : k<j)]
  unfold correction3 corr
  rw [ite_eq_right hj, ite_eq_right hj]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num only [Nat.reduceSub] at h1 h2 h3
  rw [h1,h2,h3]
  simp only [show 3+1=4 by decide, sum_range_succ]
  norm_num [Nat.choose_eq_zero_of_lt (by omega : 0<j)]

theorem hcoeff_exact (j : ℕ) :
    hcoeff j = ((1165:ℕ).choose (2*j):ℤ) - corr 3 1165 j - corr 561 1165 j - corr 600 1165 j := by
  by_cases hj : j=0
  · simp [hj,hcoeff,correction3,corr,ch,fastChoose]
  have hc1 := maj_complement 564 601 j
  have hm1 := maj_step 563 601 j (by omega)
  have hm2 := maj_step 562 602 j (by omega)
  norm_num only [Nat.reduceAdd] at hc1 hm1 hm2
  rw [corr_maj 561 1165 j (by decide), corr_maj 600 1165 j (by decide)]
  norm_num only [Nat.reduceAdd,Nat.reduceSub]
  unfold hcoeff
  rw [correction3_eq, ite_eq_right hj]
  simp only [ch,fastChoose_eq,ite_eq_right hj]
  rw [hc1,hm1,hm2]
  ring

theorem hcoeff_vanish (j : ℕ) (hj : 564 < j) : hcoeff j = 0 := by
  unfold hcoeff correction3
  simp [ch,fastChoose_eq,Nat.choose_eq_zero_of_lt hj,
    Nat.choose_eq_zero_of_lt (by omega : 563<j), Nat.choose_eq_zero_of_lt (by omega : 562<j),
    show ¬ j=0 by omega, show ¬ j≤1 by omega, show ¬ j≤2 by omega, show ¬ j≤3 by omega]

noncomputable def independenceHstar (classes : List ℕ) : ℝ[X] :=
  let m := classes.sum+1
  ∑ j ∈ range (m/2+1), Polynomial.monomial j (((m.choose (2*j):ℤ) - (classes.map fun a => corr a m j).sum):ℝ)

private theorem generic_coeff (f : ℕ → ℝ) (n j : ℕ) :
    (∑ k ∈ range n, monomial k (f k)).coeff j = if j<n then f j else 0 := by
  simp [Polynomial.coeff_monomial,Finsupp.single_apply]

theorem independenceHstar_witness_eq : independenceHstar [3,561,600] = H := by
  ext j
  unfold independenceHstar
  dsimp only [List.sum_cons,List.sum_nil]
  norm_num only [Nat.reduceAdd,Nat.reduceDiv,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [generic_coeff,coeff_H]
  have hc : (hcoeff j:ℝ) = (((1165:ℕ).choose (2*j):ℤ) - corr 3 1165 j - corr 561 1165 j - corr 600 1165 j : ℤ) := by
    rw [hcoeff_exact]
  by_cases h : j≤582
  · rw [ite_eq_left (by omega)]
    by_cases h' : j≤564
    · rw [ite_eq_left h',hc]
      push_cast
      ring
    · rw [ite_eq_right h']
      rw [hcoeff_vanish j (by omega)] at hc
      push_cast at hc ⊢
      linarith
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem rankTwoIndependence_not_split : ¬ (independenceHstar [3,561,600]).Splits := by
  rw [independenceHstar_witness_eq]
  exact H_not_split

#print axioms rankTwoIndependence_not_split
end FerroniIndependence
