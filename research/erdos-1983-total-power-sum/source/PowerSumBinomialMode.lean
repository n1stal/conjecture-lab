module
public import PowerSumInteriorPolyBase
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Finset Real
open scoped BigOperators Classical

def binWeight (r : ℕ) (q : ℝ) (j : ℕ) : ℝ := (r.choose j:ℝ)*q^j

theorem binWeight_nonneg {r j : ℕ} {q : ℝ} (hq : 0≤q) : 0≤binWeight r q j := by
  unfold binWeight
  positivity

theorem binWeight_sum (r : ℕ) (q : ℝ) :
    (∑ j∈range (r+1),binWeight r q j)=(1+q)^r :=
  partialPower_full r q

/-- Elementary first-moment comparison, including the upper edge of the
binomial row. -/
theorem binWeight_step_bound {r j : ℕ} {q M : ℝ} (hq : 0≤q)
    (hM : 0≤M) (hrq : (r:ℝ)*q≤M) :
    ((j+1:ℕ):ℝ)*binWeight r q (j+1)≤M*binWeight r q j := by
  cases r with
  | zero =>
    simp [binWeight,Nat.choose_eq_zero_of_lt (Nat.succ_pos j)]
    positivity
  | succ r =>
    have h1 : ((j+1:ℕ):ℝ)*((r+1).choose (j+1):ℝ)=((r+1:ℕ):ℝ)*(r.choose j:ℝ) := by
      exact_mod_cast (mul_comm (j+1) ((r+1).choose (j+1))).trans
        (Nat.add_one_mul_choose_eq r j).symm
    have h2 : ((r+1:ℕ):ℝ)*(r.choose j:ℝ)=(((r+1)-j:ℕ):ℝ)*((r+1).choose j:ℝ) := by
      have h:=Nat.choose_mul_succ_eq r j
      exact_mod_cast (mul_comm (r+1) (r.choose j)).trans
        (h.trans (mul_comm ((r+1).choose j) ((r+1)-j)))
    have hsub : (((r+1)-j:ℕ):ℝ)≤((r+1:ℕ):ℝ) := by exact_mod_cast Nat.sub_le (r+1) j
    have hA : 0≤binWeight (r+1) q j := binWeight_nonneg hq
    calc
      _ = (((r+1)-j:ℕ):ℝ)*q*binWeight (r+1) q j := by
        unfold binWeight
        rw [pow_succ]
        calc
          _ = (((j+1:ℕ):ℝ)*((r+1).choose (j+1):ℝ))*(q^j*q) := by ring
          _ = _ := by rw [h1,h2]; ring
      _ ≤ M*binWeight (r+1) q j :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsub hq).trans hrq) hA

theorem binWeight_moment {r : ℕ} {q M : ℝ} (hq : 0≤q) (hM : 0≤M)
    (hrq : (r:ℝ)*q≤M) :
    (∑ j∈range (r+1),(j:ℝ)*binWeight r q j)≤M*(∑ j∈range (r+1),binWeight r q j) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  calc
    _ ≤ ∑ j∈range r,M*binWeight r q j :=
      sum_le_sum fun j _=>binWeight_step_bound hq hM hrq
    _ = M*(∑ j∈range r,binWeight r q j) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ r))
        (fun _ _ _=>binWeight_nonneg hq)) hM

/-- An even coefficient of size at least the binomial mass divided by a
quadratic in the mean. This is sufficient for the exact leading constant
and avoids any reliance on Stirling estimates. -/
theorem even_binWeight_large {r : ℕ} {q M : ℝ} (hq : 0≤q) (hM : 1≤M)
    (hrq : (r:ℝ)*q≤M) :
    ∃ m≤r, Even m ∧ (m:ℝ)≤2*M ∧
      (1+q)^r≤(4*M+2)*(M+1)*binWeight r q m := by
  let A := binWeight r q
  let W := range (r+1)
  let small : Finset ℕ := W.filter (fun j : ℕ => (j:ℝ)≤2*M)
  let big := W\small
  have hsub : small⊆W := filter_subset _ _
  have hbig : big⊆W := sdiff_subset
  have hs0 : 0∈small := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.succ_pos r),by simp; linarith⟩
  have hsplit : (∑ j∈big,A j)+(∑ j∈small,A j)=∑ j∈W,A j := sum_sdiff hsub
  have htail : (2*M)*(∑ j∈big,A j)≤M*(∑ j∈W,A j) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j∈big,(j:ℝ)*A j := by
        apply sum_le_sum
        intro j hj
        have hjw : j∈W := (mem_sdiff.mp hj).1
        have hnj := (mem_sdiff.mp hj).2
        have hjM : 2*M≤(j:ℝ) := by
          by_contra! hh
          exact hnj (mem_filter.mpr ⟨hjw,hh.le⟩)
        exact mul_le_mul_of_nonneg_right hjM (binWeight_nonneg hq)
      _ ≤ ∑ j∈W,(j:ℝ)*A j :=
        sum_le_sum_of_subset_of_nonneg hbig (fun j _ _ => mul_nonneg (Nat.cast_nonneg j) (binWeight_nonneg hq))
      _ ≤ _ := binWeight_moment hq (by linarith) hrq
  have hlarge : (∑ j∈big,A j)≤∑ j∈small,A j := by
    have hM0 : 0<M := by linarith
    have he : M*(∑ j∈big,A j)≤M*(∑ j∈small,A j) := by rw [←hsplit] at htail; nlinarith
    exact le_of_mul_le_mul_left he hM0
  have hcard : (small.card:ℝ)≤2*M+1 := by
    have hs : small⊆range (⌊2*M⌋₊+1) := by
      intro j hj
      have hjM := (mem_filter.mp hj).2
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hjM))
    have hn := card_le_card hs
    rw [card_range] at hn
    have hr : (small.card:ℝ)≤(⌊2*M⌋₊:ℕ)+1 := by exact_mod_cast hn
    linarith [Nat.floor_le (show 0≤2*M by linarith)]
  obtain ⟨j,hj,hmax⟩:=exists_max_image small A ⟨0,hs0⟩
  have hjr : j≤r := Nat.lt_succ_iff.mp (mem_range.mp (hsub hj))
  have hjM : (j:ℝ)≤2*M := (mem_filter.mp hj).2
  have hAj : 0≤A j := binWeight_nonneg hq
  have hsmall : (∑ i∈small,A i)≤(2*M+1)*A j := by
    calc
      _ ≤ ∑ i∈small,A j := sum_le_sum hmax
      _ = (small.card:ℝ)*A j := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hAj
  have htotal : (1+q)^r≤(4*M+2)*A j := by
    rw [←binWeight_sum,show (∑ i∈range (r+1),binWeight r q i)=(∑ i∈W,A i) by rfl,
      ←hsplit]
    nlinarith
  by_cases hev : Even j
  · refine ⟨j,hjr,hev,hjM,?_⟩
    apply htotal.trans
    have hK : 0≤4*M+2 := by linarith
    have he : A j≤(M+1)*A j := by nlinarith [mul_nonneg (show 0≤M by linarith) hAj]
    have hh := mul_le_mul_of_nonneg_left he hK
    nlinarith
  · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp hev
    have hj' : j=2*a+1 := by omega
    let m := 2*a
    have hmj : m+1=j := by dsimp [m]; omega
    have hmr : m≤r := by omega
    have hmM : (m:ℝ)≤2*M := by
      have hle : (m:ℝ)≤(j:ℝ) := by exact_mod_cast (show m≤j by omega)
      linarith
    have hmEven : Even m := ⟨a,by dsimp [m]; omega⟩
    have hstep := binWeight_step_bound (j:=m) hq (show 0≤M by linarith) hrq
    rw [hmj] at hstep
    have hj1 : 1≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
    have hAm : 0≤A m := binWeight_nonneg hq
    have hle : A j≤(M+1)*A m := by
      change (j:ℝ)*A j≤M*A m at hstep
      have hJ : A j≤(j:ℝ)*A j := by nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hAj]
      nlinarith
    refine ⟨m,hmr,hmEven,hmM,htotal.trans ?_⟩
    have hh:=mul_le_mul_of_nonneg_left hle (show 0≤4*M+2 by linarith)
    nlinarith

#print axioms even_binWeight_large

end Erdos1983PowerSum
