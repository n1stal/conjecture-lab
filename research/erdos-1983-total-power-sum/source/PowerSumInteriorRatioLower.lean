module
public import PowerSumBinomialMode
public import PowerSumInteriorPolyRatio
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Finset
open scoped BigOperators Classical

/-- Quantitative finite ratio lower bound. It uses a binomial coefficient
selected from an earlier row r, and all subsequent Pascal increments.
Neither Stirling nor an infinite expansion is required. -/
theorem interior_ratio_large {n r : ℕ} {q M : ℝ} (hr : r<n)
    (hq0 : 0<q) (hq1 : q<1) (hM : 1≤M) (hrq : (r:ℝ)*q≤M)
    (htail : 1≤((n-r:ℕ):ℝ)*q) :
    ∃m≤r, Even m ∧ (m:ℝ)≤2*M ∧
      ((1+q)/(1-q))^r≤(4*M+2)*(M+1)*ratioAtOne n m q := by
  obtain ⟨m,hmr,hme,hmM,hmass⟩:=even_binWeight_large hq0.le hM hrq
  refine ⟨m,hmr,hme,hmM,?_⟩
  have hmn : m≤n := hmr.trans hr.le
  let B:=1-q
  let A:=binWeight r q m
  let f : ℕ→ℝ := fun j=>(j.choose m:ℝ)*q^(m+1)/B^(j+1)
  have hB0 : 0<B := sub_pos.mpr hq1
  have hB1 : B≤1 := by dsimp [B]; linarith
  have hA0 : 0≤A := binWeight_nonneg hq0.le
  have hden : 0<B^r := pow_pos hB0 _
  have hformula : ratioAtOne n m q=1+∑ j∈Ico m n,f j :=
    ratioAtOne_eq_positive hme hmn hq1
  have hsub : Ico r n⊆Ico m n := by
    intro j hj
    have he:=mem_Ico.mp hj
    exact mem_Ico.mpr ⟨hmr.trans he.1,he.2⟩
  have hpoint : ∀j∈Ico r n, q*A/B^r≤f j := by
    intro j hj
    have hrj := (mem_Ico.mp hj).1
    have hpow : B^(j+1)≤B^r := pow_le_pow_of_le_one hB0.le hB1 (by omega)
    have hpos : 0<B^(j+1) := pow_pos hB0 _
    have hchoose : (r.choose m:ℝ)≤(j.choose m:ℝ) := by
      exact_mod_cast Nat.choose_le_choose m hrj
    calc
      _ = (r.choose m:ℝ)*q^(m+1)/B^r := by dsimp [A,binWeight]; rw [pow_succ]; ring
      _ ≤ (r.choose m:ℝ)*q^(m+1)/B^(j+1) :=
        div_le_div_of_nonneg_left (by positivity) hpos hpow
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hq0.le _)) hpos.le
  have hsum : ((n-r:ℕ):ℝ)*(q*A/B^r)≤∑ j∈Ico m n,f j := by
    calc
      _ = ∑ j∈Ico r n,q*A/B^r := by simp [Nat.card_Ico,nsmul_eq_mul]
      _ ≤ ∑ j∈Ico r n,f j := sum_le_sum hpoint
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>by dsimp [f]; positivity)
  have hAdiv : A/B^r≤ratioAtOne n m q := by
    have he := mul_le_mul_of_nonneg_right htail (div_nonneg hA0 hden.le)
    have h1 : A/B^r≤((n-r:ℕ):ℝ)*(q*A/B^r) := by
      simpa only [one_mul,mul_div_assoc,mul_assoc] using he
    rw [hformula]
    linarith [h1.trans hsum]
  have hK : 0≤(4*M+2)*(M+1) := by positivity
  calc
    _ = (1+q)^r/B^r := by rw [div_pow]
    _ ≤ ((4*M+2)*(M+1)*A)/B^r := div_le_div_of_nonneg_right hmass hden.le
    _ = (4*M+2)*(M+1)*(A/B^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAdiv hK

#print axioms interior_ratio_large

end Erdos1983PowerSum
