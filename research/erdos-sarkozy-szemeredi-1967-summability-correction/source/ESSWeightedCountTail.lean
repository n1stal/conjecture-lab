module
public import ESSWeightedCountRecurrence
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 600000

private lemma elem_tail_step {P : Finset ℕ} {q k : ℕ}
    (hH : harmMass P ≤ (q:ℝ)^2+1) (hk:q^2+1≤k) :
    elemWeight P (k+1) ≤ elemWeight P k := by
  have hu := elemWeight_succ_upper P k
  have hn := elemWeight_nonneg P k
  have hk' : (q:ℝ)^2+1≤(k:ℝ) := by exact_mod_cast hk
  have h0 : harmMass P≤((k+1:ℕ):ℝ) := by
    push_cast
    linarith
  have h := hu.trans (mul_le_mul_of_nonneg_right h0 hn)
  exact le_of_mul_le_mul_left h (by positivity)

private lemma elem_tail_late {P : Finset ℕ} {q k : ℕ}
    (hq:0<q) (hH:harmMass P≤(q:ℝ)^2+1) (hk:q^2+1+q≤k) :
    ((q:ℝ)+1)*elemWeight P (k+1) ≤ (q:ℝ)*elemWeight P k := by
  have hk' : (q:ℝ)^2+1+q ≤ (k:ℝ) := by exact_mod_cast hk
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)≤q := by positivity
  have ha : ((q:ℝ)+1)*harmMass P≤(q:ℝ)*((k+1:ℕ):ℝ) := by
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ)≤q+1)
    have h₂ := mul_le_mul_of_nonneg_left hk' hq0
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left (elemWeight_succ_upper P k)
    (by positivity : (0:ℝ)≤q+1)
  have h₂ := mul_le_mul_of_nonneg_right ha (elemWeight_nonneg P k)
  have h₃ : ((k+1:ℕ):ℝ)*(((q:ℝ)+1)*elemWeight P (k+1)) ≤
      ((k+1:ℕ):ℝ)*((q:ℝ)*elemWeight P k) := by
    calc
      _ = ((q:ℝ)+1)*(((k+1:ℕ):ℝ)*elemWeight P (k+1)) := by ring
      _ ≤ ((q:ℝ)+1)*(harmMass P*elemWeight P k) := h₁
      _ = ((q:ℝ)+1)*harmMass P*elemWeight P k := by ring
      _ ≤ (q:ℝ)*((k+1:ℕ):ℝ)*elemWeight P k := h₂
      _ = _ := by ring
  exact le_of_mul_le_mul_left h₃ (by positivity)

private lemma elem_tail_mono {P : Finset ℕ} {q r : ℕ}
    (hH:harmMass P≤(q:ℝ)^2+1) (hr:q^2+1≤r) (i:ℕ) :
    elemWeight P (r+i)≤elemWeight P r := by
  induction i with
  | zero => simp
  | succ i ih =>
    simpa only [Nat.add_assoc] using
      (elem_tail_step hH (show q^2+1≤r+i by omega)).trans ih

private lemma elem_tail_telescope {P : Finset ℕ} {q r : ℕ}
    (hq:0<q) (hH:harmMass P≤(q:ℝ)^2+1) (hr:q^2+1≤r) (N:ℕ) :
    (∑ i∈range N,elemWeight P (r+q+i)) + ((q:ℝ)+1)*elemWeight P (r+q+N)
      ≤ ((q:ℝ)+1)*elemWeight P (r+q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hs := elem_tail_late hq hH (show q^2+1+q≤r+q+N by omega)
    have he : r+q+(N+1)=r+q+N+1 := by omega
    rw [he]
    linarith

theorem elemWeight_tail_range {P : Finset ℕ} {q r : ℕ}
    (hq:0<q) (hH:harmMass P≤(q:ℝ)^2+1) (hr:q^2+1≤r) (N:ℕ) :
    (∑i∈range N,elemWeight P (r+i))≤(2*(q:ℝ)+1)*elemWeight P r := by
  have hbase (L:ℕ) : (∑i∈range L,elemWeight P (r+i))≤(L:ℝ)*elemWeight P r := by
    calc
      _≤∑i∈range L,elemWeight P r :=
        Finset.sum_le_sum (fun i _=>elem_tail_mono hH hr i)
      _=_ := by simp
  have hn:=elemWeight_nonneg P r
  by_cases hN:N≤q
  · refine (hbase N).trans ?_
    apply mul_le_mul_of_nonneg_right _ hn
    have h' : (N:ℝ)≤q := by exact_mod_cast hN
    linarith
  · obtain ⟨L,hL⟩:=Nat.exists_eq_add_of_le (show q≤N by omega)
    rw [hL,Finset.sum_range_add]
    have ht := elem_tail_telescope hq hH hr L
    have hm := mul_le_mul_of_nonneg_left (elem_tail_mono hH hr q)
      (by positivity : (0:ℝ)≤q+1)
    have hpos := mul_nonneg (by positivity : (0:ℝ)≤q+1)
      (elemWeight_nonneg P (r+q+L))
    simp only [←Nat.add_assoc]
    linarith [hbase q]

theorem elemWeight_tail {P : Finset ℕ} {q r : ℕ}
    (hq:0<q) (hH:harmMass P≤(q:ℝ)^2+1) (hr:q^2+1≤r) (L:ℕ) :
    (∑i∈Icc r L,elemWeight P i)≤(2*(q:ℝ)+1)*elemWeight P r := by
  have he : Icc r L=Ico r (L+1) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  exact elemWeight_tail_range hq hH hr _

theorem elemWeight_include_cap {P : Finset ℕ} {T d ell p : ℕ}
    (hT:100≤T) (hd:1≤d) (hEll:ell≤2*d)
    (hMass:(d:ℝ)-1/(T:ℝ)≤harmMass P)
    (hP:∀x∈P,T<x) (hp:p∈P) :
    (∑ S ∈ (P.powersetCard ell).filter (fun S=>p∈S), ∏a∈S,(a:ℝ)⁻¹)
      ≤ (3/(p:ℝ))*elemWeight P ell := by
  cases ell with
  | zero =>
    simp only [Finset.powersetCard_zero]
    have he : ({∅}:Finset (Finset ℕ)).filter (fun S=>p∈S)=∅ := by simp
    rw [he,Finset.sum_empty]
    exact mul_nonneg (by positivity) (elemWeight_nonneg P 0)
  | succ r =>
    have ht : (100:ℝ)≤T := by exact_mod_cast hT
    have hd' : (1:ℝ)≤d := by exact_mod_cast hd
    have hr' : (r:ℝ)+1≤2*(d:ℝ) := by exact_mod_cast hEll
    have hTpos : (0:ℝ)<T := by linarith
    have h1 : (1:ℝ)/(T:ℝ)≤1/100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    have h2 : (r:ℝ)/(T:ℝ)≤(r:ℝ)/100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) ht
    have hs : ((r:ℝ)+1)/3≤harmMass P-(r:ℝ)/(T:ℝ) := by linarith
    have hr0 := elemWeight_succ_lower (show 0<T by omega) hP r
    have hc := (mul_le_mul_of_nonneg_right hs (elemWeight_nonneg P r)).trans hr0
    have hh : elemWeight P r≤3*elemWeight P (r+1) := by
      have hc' : ((r:ℝ)+1)*elemWeight P r≤
          ((r:ℝ)+1)*(3*elemWeight P (r+1)) := by
        have h := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤3)
        push_cast at h
        nlinarith
      exact le_of_mul_le_mul_left hc' (by positivity)
    rw [elemWeight_include hp]
    calc
      _≤(p:ℝ)⁻¹*elemWeight P r :=
        mul_le_mul_of_nonneg_left (elemWeight_mono (Finset.erase_subset _ _) r) (by positivity)
      _≤(p:ℝ)⁻¹*(3*elemWeight P (r+1)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _=_ := by ring

#print axioms elemWeight_tail
#print axioms elemWeight_include_cap

end ESS1967
