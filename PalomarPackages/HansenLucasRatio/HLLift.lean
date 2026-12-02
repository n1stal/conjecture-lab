module
public import HLModel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace HL
open scoped BigOperators
open Finset

set_option maxHeartbeats 1000000

noncomputable def suffix (r i v : ℕ) : ℝ :=
  if i < r then if i = v then 1 else 0
  else if r < i ∧ i ≤ v then 1 else 0

noncomputable def inc (r : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ r then x i - x r else x i - x (i-1)

noncomputable def lift (n r : ℕ) (y : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ i ∈ range n, y i * suffix r i v

lemma lift_leaf {n r v : ℕ} (y : ℕ → ℝ) (hv : v<n) (hvr : v<r) :
    lift n r y v = y v := by
  unfold lift
  calc
    _ = ∑ i ∈ range n, if i=v then y i else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hir : i<r
      · simp [suffix, hir]
      · have hnv : i≠v := by omega
        have htail : ¬ (r < i ∧ i ≤ v) := by omega
        simp [suffix, hir, hnv, htail]
    _ = _ := by simp [sum_ite_eq', hv]

lemma lift_tail {n r v : ℕ} (y : ℕ → ℝ) (hv : v<n) (hrv : r≤v) :
    lift n r y v = ∑ i ∈ Ico (r+1) (v+1), y i := by
  unfold lift
  calc
    _ = ∑ i ∈ range n, if r < i ∧ i ≤ v then y i else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases hir : i<r
      · have hnv : i≠v := by omega
        have ht : ¬ (r < i ∧ i ≤ v) := by omega
        simp [suffix, hir, hnv, ht]
      · simp only [suffix, ite_eq_right hir]
        split_ifs <;> simp_all
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext i
      simp
      omega

lemma lift_inc {n r v : ℕ} (x : ℕ → ℝ) (hv : v<n) :
    lift n r (inc r x) v = x v - x r := by
  by_cases hvr : v<r
  · rw [lift_leaf (inc r x) hv hvr]
    simp [inc, hvr.le]
  · rw [lift_tail (inc r x) hv (by omega), sum_Ico_eq_sum_range]
    have hsub : v+1-(r+1)=v-r := by omega
    rw [hsub]
    calc
      _ = ∑ j ∈ range (v-r), (x (r+(j+1))-x (r+j)) := by
        apply sum_congr rfl
        intro j hj
        have h : ¬ r+1+j ≤ r := by omega
        have h1 : r+1+j=r+(j+1) := by omega
        have h2 : r+1+j-1=r+j := by omega
        simp [inc,h1]
      _ = x (r+(v-r))-x r := by
        rw [sum_range_sub (fun j=>x (r+j)) (v-r)]
        simp
      _ = _ := by congr 2; omega

lemma lift_tail_step {n r v : ℕ} (y : ℕ → ℝ) (hv : v<n) (hrv : r<v) :
    lift n r y v - lift n r y (v-1) = y v := by
  rw [lift_tail y hv hrv.le, lift_tail y (by omega : v-1<n) (by omega : r≤v-1)]
  have h₁ : v-1+1=v := by omega
  rw [h₁, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  have h₂ : v+1-(r+1)=(v-(r+1))+1 := by omega
  rw [h₂, sum_range_succ]
  have h₃ : r+1+(v-(r+1))=v := by omega
  rw [h₃]
  ring

noncomputable def normN (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, x i^2

noncomputable def mass (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, x i

noncomputable def variance (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n:ℝ)*normN n x -(mass n x)^2

lemma variance_shift (n : ℕ) (x : ℕ → ℝ) (a : ℝ) :
    variance n (fun i=>x i+a)=variance n x := by
  have hsum : mass n (fun i=>x i+a)=mass n x+(n:ℝ)*a := by
    simp [mass,sum_add_distrib]
  have hnorm : normN n (fun i=>x i+a)=normN n x+2*a*mass n x+(n:ℝ)*a^2 := by
    unfold normN mass
    calc
      _ = ∑ i ∈ range n, (x i^2+(2*a)*x i+a^2) := by
        apply sum_congr rfl; intro i hi; ring
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  rw [variance,hsum,hnorm,variance]
  ring

lemma variance_inc (n r : ℕ) (x : ℕ → ℝ) :
    variance n (lift n r (inc r x))=variance n x := by
  have hnorm : normN n (lift n r (inc r x))=normN n (fun i=>x i + (-x r)) := by
    unfold normN
    apply sum_congr rfl
    intro i hi
    rw [lift_inc x (mem_range.mp hi), sub_eq_add_neg]
  have hmass : mass n (lift n r (inc r x))=mass n (fun i=>x i + (-x r)) := by
    unfold mass
    apply sum_congr rfl
    intro i hi
    rw [lift_inc x (mem_range.mp hi), sub_eq_add_neg]
  rw [variance,hnorm,hmass,← variance,variance_shift]

end HL
