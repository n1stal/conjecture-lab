module
public import ReddyCoefficients
public import ReddyReciprocal

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Finset Filter
open scoped BigOperators Topology ENNReal

private theorem half_pow_eq (k:ℕ) : (1/2:ℝ)^k=((2:ℝ)^k)⁻¹ := by
  rw [one_div,inv_pow]

theorem partialValue_ge_term {n k:ℕ} (hk:k≤n) {x:ℝ} (hx:0≤x) :
    coefficient k*x^k≤partialValue coefficient n x := by
  unfold partialValue
  exact Finset.single_le_sum (f:=fun l:ℕ=>coefficient l*x^l)
    (fun l _=>mul_nonneg (coefficient_pos l).le (pow_nonneg hx l))
    (Finset.mem_range.mpr (by omega))

/-- If a termwise tail is dominated by E 2^{-k}, sum the true infinite
tail. The factor 2^{-d} accounts for the omitted first d+1 terms. -/
theorem tail_le_half {d:ℕ} {x E:ℝ}
    (h : ∀ k:ℕ, d<k → coefficient k*x^k≤E*(1/2:ℝ)^k) :
    realSeries coefficient x-partialValue coefficient d x≤E*(1/2:ℝ)^d := by
  rw [realSeries_sub_partialValue coefficient_positiveCoeffs]
  have hs : Summable (fun k:ℕ=>coefficient (k+(d+1))*x^(k+(d+1))) :=
    (summable_nat_add_iff (d+1)).2 (realSeries_summable coefficient_positiveCoeffs x)
  have hg : Summable (fun k:ℕ=> (1/2:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht := hg.mul_left (E*(1/2:ℝ)^(d+1))
  calc
    _ ≤ ∑' k:ℕ, (E*(1/2:ℝ)^(d+1))*(1/2:ℝ)^k := by
      apply hs.tsum_le_tsum _ ht
      intro k
      calc
        _ ≤ E*(1/2:ℝ)^(k+(d+1)) := h _ (by omega)
        _ = _ := by rw [pow_add]; ring
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ))
        (by norm_num : (1/2:ℝ)<1),pow_succ]
      norm_num
      ring

theorem gap_partial_lower (j:ℕ) :
    (2:ℝ)^(midpoint j)≤partialValue coefficient (cutoff j) (gapRadius j) := by
  have hd := cutoff_pos j
  have hdR : (0:ℝ)<(cutoff j:ℝ) := by exact_mod_cast hd
  have hm : (cutoff j:ℝ)≤(midpoint j:ℝ) := by exact_mod_cast (cutoff_lt_midpoint j).le
  calc
    _ = ((2:ℝ)^(gapHeight j))^(cutoff j) := by rw [midpoint,pow_mul]
    _ ≤ (gapRadius j/(cutoff j:ℝ))^(cutoff j) := by
      apply pow_le_pow_left₀ (by positivity)
      apply (le_div_iff₀ hdR).2
      rw [gapRadius]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = coefficient (cutoff j)*(gapRadius j)^(cutoff j) := by
      rw [coefficient_cutoff,div_pow,div_eq_mul_inv,mul_comm]
    _ ≤ _ := partialValue_ge_term le_rfl (gapRadius_pos j).le

theorem gap_tail_upper (j:ℕ) :
    realSeries coefficient (gapRadius j)-
      partialValue coefficient (cutoff j) (gapRadius j)≤((2:ℝ)^(midpoint j))⁻¹ := by
  have ht : ∀ k:ℕ, cutoff j<k →
      coefficient k*(gapRadius j)^k≤((2:ℝ)^(midpoint j))⁻¹*(1/2:ℝ)^k := by
    intro k hk
    by_cases hmid : k<midpoint j
    · calc
        _ ≤ ((2:ℝ)^(midpoint j+k))⁻¹ := coefficient_gap_term hk hmid
        _ = _ := by rw [pow_add,mul_inv_rev,half_pow_eq,mul_comm]
    · have hmk : midpoint j≤k := le_of_not_gt hmid
      have hb := sizeScale_mono hmk
      rw [sizeScale_midpoint] at hb
      have hrad : gapRadius j≤(1/4:ℝ)*sizeScale k := by
        rw [gapRadius_eq]
        linarith
      calc
        _ ≤ (1/4:ℝ)^k := coefficient_term_le (gapRadius_pos j).le (by norm_num) hrad
        _ = (1/2:ℝ)^k*(1/2:ℝ)^k := by rw [←mul_pow]; norm_num
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [half_pow_eq]
          exact (inv_le_inv₀ (by positivity) (by positivity)).2
            (pow_le_pow_right₀ (by norm_num) hmk)
  calc
    _ ≤ ((2:ℝ)^(midpoint j))⁻¹*(1/2:ℝ)^(cutoff j) := tail_le_half ht
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))

theorem gap_error (j n:ℕ) (hd:cutoff j≤n) :
    approximationError (realSeries coefficient) n≤
      ENNReal.ofReal (((2:ℝ)^(midpoint j))⁻¹) := by
  apply truncation_bound coefficient_positiveCoeffs hd (gapRadius_pos j).le
    (by positivity) (gap_tail_upper j)
  exact inv_anti₀ (by positivity) (gap_partial_lower j)

/-- Dense-band test radius. -/
def denseRadius (n:ℕ) : ℝ := sizeScale n/4

theorem denseRadius_pos (n:ℕ) : 0<denseRadius n := by
  unfold denseRadius
  have h := sizeScale_pos n
  positivity

theorem dense_tail_upper (n:ℕ) :
    realSeries coefficient (denseRadius n)-
      partialValue coefficient n (denseRadius n)≤((2:ℝ)^(n/64))⁻¹ := by
  have ht : ∀ k:ℕ, n<k → coefficient k*(denseRadius n)^k≤
      1*(1/2:ℝ)^k := by
    intro k hk
    have hb := sizeScale_mono hk.le
    have hrad : denseRadius n≤(1/2:ℝ)*sizeScale k := by
      unfold denseRadius
      have hp := sizeScale_pos n
      linarith
    simpa only [one_mul] using
      coefficient_term_le (denseRadius_pos n).le (by norm_num) hrad
  calc
    _ ≤ 1*(1/2:ℝ)^n := tail_le_half ht
    _ = ((2:ℝ)^n)⁻¹ := by rw [one_mul,half_pow_eq]
    _ ≤ _ := (inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))

theorem dense_partial_lower {j n:ℕ} (hmid:midpoint j≤n)
    (hhi:n≤cutoff (j+1)) :
    (2:ℝ)^(n/64)≤partialValue coefficient n (denseRadius n) := by
  by_cases h : n<64*midpoint j
  · have hn : n/64≤midpoint j := by omega
    have hrad : gapRadius j≤denseRadius n := by
      have hb := sizeScale_mono hmid
      rw [sizeScale_midpoint] at hb
      unfold denseRadius
      rw [gapRadius_eq]
      linarith
    have hd : cutoff j≤n := (cutoff_lt_midpoint j).le.trans hmid
    calc
      _ ≤ (2:ℝ)^(midpoint j) := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ partialValue coefficient (cutoff j) (gapRadius j) := gap_partial_lower j
      _ ≤ partialValue coefficient (cutoff j) (denseRadius n) :=
        partialValue_mono_x coefficient_positiveCoeffs (gapRadius_pos j).le hrad
      _ ≤ _ := partialValue_mono_n coefficient_positiveCoeffs (denseRadius_pos n).le hd
  · have hk : midpoint j≤n/64 := by omega
    have hkn : 64*(n/64)≤n := by omega
    have hk₀ : n/64≤n := Nat.div_le_self _ _
    have hb := sizeScale_dense_ratio hk hkn hhi
    have hr : 2*sizeScale (n/64)≤denseRadius n := by
      unfold denseRadius
      linarith
    calc
      _ ≤ coefficient (n/64)*(denseRadius n)^(n/64) :=
        coefficient_dense_term_lower hk (hk₀.trans hhi) (by norm_num) hr
      _ ≤ _ := partialValue_ge_term hk₀ (denseRadius_pos n).le

theorem dense_error {j n:ℕ} (hmid:midpoint j≤n) (hhi:n≤cutoff (j+1)) :
    approximationError (realSeries coefficient) n≤
      ENNReal.ofReal (((2:ℝ)^(n/64))⁻¹) := by
  apply truncation_bound coefficient_positiveCoeffs (le_refl n) (denseRadius_pos n).le
    (by positivity) (dense_tail_upper n)
  exact inv_anti₀ (by positivity) (dense_partial_lower hmid hhi)

/-- A single pole-free polynomial of degree at most n supplies a geometric
error bound at every positive degree, not only along a subsequence. -/
theorem all_degree_error {n:ℕ} (hn:0<n) :
    approximationError (realSeries coefficient) n≤
      ENNReal.ofReal (((2:ℝ)^(n/64))⁻¹) := by
  by_cases h : n=1
  · subst n
    simpa using (gap_error 0 1 (by simp [cutoff])).trans
      (ENNReal.ofReal_le_ofReal
        ((inv_le_inv₀ (by positivity) (by positivity)).2
          (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ))
            (show 1/64≤midpoint 0 by omega))))
  · have h1 : 1<n := by omega
    by_cases hm : n<midpoint (stage n)
    · exact (gap_error (stage n) n (stage_lo h1).le).trans
        (ENNReal.ofReal_le_ofReal
          ((inv_le_inv₀ (by positivity) (by positivity)).2
            (pow_le_pow_right₀ (by norm_num) ((Nat.div_le_self _ _).trans hm.le))))
    · exact dense_error (le_of_not_gt hm) (stage_hi n)

theorem cutoff_error (j:ℕ) :
    approximationError (realSeries coefficient) (cutoff j)≤
      ENNReal.ofReal (((2:ℝ)^(midpoint j))⁻¹) :=
  gap_error j (cutoff j) le_rfl

end ErdosReddy1976
