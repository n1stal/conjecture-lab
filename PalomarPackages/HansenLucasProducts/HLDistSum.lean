module
public import HLDist
@[expose] public section
namespace HL
open scoped BigOperators
open Finset

set_option maxHeartbeats 1500000

noncomputable def totalDist (n r i:ℕ) : ℝ := ∑ j ∈ range n, (distN r i j:ℝ)

def distanceTotals (n k:ℕ) : Set ℝ := {v | ∃ i < n, v=totalDist n (k-1) i}

noncomputable def proximity (n k:ℕ) : ℝ := sInf (distanceTotals n k)/((n:ℝ)-1)
noncomputable def remoteness (n k:ℕ) : ℝ := sSup (distanceTotals n k)/((n:ℝ)-1)

lemma sum_coord_split (n r:ℕ) (hr:r < n) (f:ℕ→ℝ) :
    (∑ j ∈ range n,f (j-r))=(r+1:ℕ)*f 0 +
      ∑ t ∈ range (n-r-1),f (t+1) := by
  have hn : n=(r+1)+(n-r-1) := by omega
  conv_lhs => rw [hn,sum_range_add]
  congr 1
  · have h : (∑ j ∈ range (r+1),f (j-r))=∑ j ∈ range (r+1),f 0 := by
      apply sum_congr rfl
      intro j hj
      rw [show j-r=0 by have := mem_range.mp hj; omega]
    rw [h,sum_const,card_range,nsmul_eq_mul]
  · apply sum_congr rfl
    intro t ht
    congr 1
    omega

lemma sum_positive_ints (m:ℕ) : (∑ i ∈ range m,((i:ℝ)+1))=(m:ℝ)*(m+1)/2 := by
  have h := sumPow1 m
  simp only [ps,pow_one] at h
  rw [h]
  ring

lemma abs_tail_sum (m x:ℕ) (hx:x ≤ m) :
    (∑ t ∈ range m, (absN x (t+1):ℝ))=
      (x:ℝ)*((x:ℝ)-1)/2+(m-x:ℕ)*((m-x:ℕ)+1:ℝ)/2 := by
  have hm : m=x+(m-x) := by omega
  conv_lhs => rw [hm,sum_range_add]
  congr 1
  · have h : (∑ t ∈ range x,(absN x (t+1):ℝ))=
        ∑ t ∈ range x,((x:ℝ)-((t:ℝ)+1)) := by
      apply sum_congr rfl
      intro t ht
      have ht' : t+1 ≤ x := by have := mem_range.mp ht; omega
      rw [absN_symm,absN_of_le ht',Nat.cast_sub ht',Nat.cast_add,Nat.cast_one]
    rw [h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_positive_ints]
    ring
  · have h : (∑ t ∈ range (m-x),(absN x (x+t+1):ℝ))=
        ∑ t ∈ range (m-x),((t:ℝ)+1) := by
      apply sum_congr rfl
      intro t ht
      rw [absN_of_le (by omega : x ≤ x+t+1),show x+t+1-x=t+1 by omega,Nat.cast_add,Nat.cast_one]
    rw [h,sum_positive_ints]

lemma label_total (n r i:ℕ) (_hr:r < n) (hi:i < n) :
    (∑ j ∈ range n,if tag r i=tag r j then (0:ℝ) else 1)=
      if i < r then (n:ℝ)-1 else r := by
  by_cases hir:i < r
  · rw [ite_eq_left hir]
    have h : (∑ j ∈ range n,if tag r i=tag r j then (0:ℝ) else 1)=
        ∑ j ∈ range n,(1-(if j=i then (1:ℝ) else 0)) := by
      apply sum_congr rfl
      intro j hj
      by_cases hjr:j < r
      · simp [tag,hir,hjr,eq_comm]
        split_ifs <;> norm_num
      · have hjne:j≠i:=by omega
        simp [tag,hir,hjr,hjne]
    rw [h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    simp [sum_ite_eq',hi]
  · rw [ite_eq_right hir]
    have h : (∑ j ∈ range n,if tag r i=tag r j then (0:ℝ) else 1)=
        ∑ j ∈ range n,if j < r then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro j hj
      by_cases hjr:j < r <;> simp [tag,hir,hjr]
    rw [h,←sum_filter]
    have he : (range n).filter (fun j=>j < r)=range r := by ext j; simp; omega
    rw [he,sum_const,card_range]
    simp

lemma total_formula (n r i:ℕ) (hr:r < n) (hi:i < n) :
    totalDist n r i = ((r+1:ℕ):ℝ)*(i-r:ℕ) +
      ((i-r:ℕ):ℝ)*(((i-r:ℕ):ℝ)-1)/2 +
      ((n-r-1-(i-r):ℕ):ℝ)*(((n-r-1-(i-r):ℕ):ℝ)+1)/2 +
      (if i < r then (n:ℝ)-1 else r) := by
  unfold totalDist distN
  simp only [Nat.cast_add]
  have h : (∑ j ∈ range n, ((absN (i-r) (j-r):ℝ)+(if tag r i=tag r j then (0:ℝ) else 1))) =
      (∑ j ∈ range n,(absN (i-r) (j-r):ℝ)) +
      (∑ j ∈ range n,if tag r i=tag r j then (0:ℝ) else 1) := sum_add_distrib
  have he : (∑ j ∈ range n,((absN (i-r) (j-r):ℝ)+↑(if tag r i=tag r j then (0:ℕ) else 1))) =
      ∑ j ∈ range n, ((absN (i-r) (j-r):ℝ)+(if tag r i=tag r j then (0:ℝ) else 1)) := by
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [he,h,label_total n r i hr hi,sum_coord_split n r hr (fun x=>(absN (i-r) x:ℝ))]
  rw [abs_tail_sum (n-r-1) (i-r) (by omega)]
  simp [absN]
  ring

/-- General upper bound for the total distance from any vertex. -/
lemma total_upper (n r i:ℕ) (hr:r < n) (hi:i < n) :
    totalDist n r i ≤ ((r+1:ℕ):ℝ)*(n-r-1:ℕ)+((n-r-1:ℕ):ℝ)*(((n-r-1:ℕ):ℝ)+1)/2+(n:ℝ) := by
  rw [total_formula n r i hr hi]
  let m:ℕ:=n-r-1
  let x:ℕ:=i-r
  have hx:x ≤ m:=by dsimp [x,m]; omega
  have hxn : (x:ℝ) ≤ m := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ x := by positivity
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hrr : (r:ℝ) ≤ n := by exact_mod_cast hr.le
  change ((r+1:ℕ):ℝ)*x+(x:ℝ)*((x:ℝ)-1)/2+((m-x:ℕ):ℝ)*(((m-x:ℕ):ℝ)+1)/2+
    (if i < r then (n:ℝ)-1 else r) ≤ ((r+1:ℕ):ℝ)*m+(m:ℝ)*((m:ℝ)+1)/2+(n:ℝ)
  rw [Nat.cast_sub hx]
  have hprod := mul_le_mul_of_nonneg_left hxn (show 0 ≤ ((r+1:ℕ):ℝ) by positivity)
  have hq : (x:ℝ)*((x:ℝ)-1)/2+((m:ℝ)-x)*((m:ℝ)-x+1)/2 ≤ (m:ℝ)*((m:ℝ)+1)/2 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxn)]
  split_ifs <;> linarith

lemma total_endpoint_lower (n r:ℕ) (hr:r < n) :
    ((r+1:ℕ):ℝ)*(n-r-1:ℕ)+((n-r-1:ℕ):ℝ)*(((n-r-1:ℕ):ℝ)-1)/2 ≤ totalDist n r (n-1) := by
  rw [total_formula n r (n-1) hr (by omega)]
  have h1 : n-1-r=n-r-1 := by omega
  rw [h1,Nat.sub_self]
  push_cast
  simp [show ¬ n-1 < r by omega]

lemma total_root (n r:ℕ) (hr:r < n) :
    totalDist n r r=((n-r-1:ℕ):ℝ)*(((n-r-1:ℕ):ℝ)+1)/2+r := by
  rw [total_formula n r r hr hr]
  simp

lemma totals_nonempty (n k:ℕ) (hn:0 < n) : (distanceTotals n k).Nonempty :=
  ⟨_,0,hn,rfl⟩
lemma totals_bddBelow (n k:ℕ) : BddBelow (distanceTotals n k) := by
  refine ⟨0,?_⟩
  rintro v ⟨i,hi,rfl⟩
  unfold totalDist
  positivity
lemma totals_bddAbove (n k:ℕ) (hk:0 < k) (hkn:k ≤ n) : BddAbove (distanceTotals n k) := by
  refine ⟨((k:ℝ)*(n-k:ℕ)+((n-k:ℕ):ℝ)*(((n-k:ℕ):ℝ)+1)/2+(n:ℝ)),?_⟩
  rintro v ⟨i,hi,rfl⟩
  have h := total_upper n (k-1) i (by omega) hi
  have h1 : k-1+1=k := by omega
  have h2 : n-(k-1)-1=n-k := by omega
  rwa [h1,h2] at h

end HL
