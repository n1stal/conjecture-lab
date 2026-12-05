module
public import EH1962Base

@[expose] public section
noncomputable section

namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Topology

private theorem sum_Icc_from_one_split {g : ℕ → ℝ} {u v : ℕ}
    (huv : u ≤ v) :
    (∑ k ∈ Finset.Icc 1 v, g k) =
      (∑ k ∈ Finset.Icc 1 u, g k) + (∑ k ∈ Finset.Ioc u v, g k) := by
  have hI : Finset.Icc 1 u ∪ Finset.Ioc u v = Finset.Icc 1 v := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Icc 1 u) (Finset.Ioc u v) := by
    apply Finset.disjoint_left.mpr
    intro k hk hu
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hu
    omega
  rw [← hI, Finset.sum_union hD]

/-- Exact difference of the original one-based partial sums. -/
theorem partial_sub {a ε : ℕ → ℝ} {u v : ℕ} (huv : u ≤ v) :
    partialSum a ε v - partialSum a ε u =
      ∑ k ∈ Finset.Ioc u v, ε k * a k := by
  unfold partialSum
  have hs := sum_Icc_from_one_split (g := fun k => ε k * a k) huv
  linarith only [hs]

private theorem deviation_prefix {a ε : ℕ → ℝ} {L : ℝ} {n : ℕ}
    (hn : 0 < n) :
    (∑ k ∈ Finset.Icc 1 n, (partialSum a ε k - L)) =
      (n : ℝ) * (cesaro a ε n - L) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, cesaro]
  field_simp [hn0] <;> ring

/-- A finite Cesàro limit makes every sufficiently late interval deviation
small when both endpoints are bounded by twice the comparison index.
The choice of interval may depend on the signing. -/
theorem cesaro_small_interval {a ε : ℕ → ℝ} {L : ℝ}
    (hconv : Tendsto (cesaro a ε) atTop (𝓝 L)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ u v N : ℕ, M ≤ u - 1 → 1 ≤ u → u ≤ v → v ≤ 2*N →
      |∑ k ∈ Finset.Icc u v, (partialSum a ε k - L)| ≤ δ * (N : ℝ) := by
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hconv (δ/4) (by positivity)
  refine ⟨max M 1, ?_⟩
  intro u v N huM hu huv hvN
  have hMu : M ≤ u - 1 := (le_max_left M 1).trans huM
  have hu1 : 1 ≤ u - 1 := (le_max_right M 1).trans huM
  have hMv : M ≤ v := by omega
  have hcv : |cesaro a ε v - L| < δ/4 := by
    simpa only [Real.dist_eq] using hM v hMv
  have hcu : |cesaro a ε (u-1) - L| < δ/4 := by
    simpa only [Real.dist_eq] using hM (u-1) hMu
  have hI : Finset.Ioc (u-1) v = Finset.Icc u v := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hsplit := sum_Icc_from_one_split (g := fun k => partialSum a ε k - L)
    (show u - 1 ≤ v by omega)
  rw [hI, deviation_prefix (show 0 < v by omega),
    deviation_prefix (show 0 < u - 1 by omega)] at hsplit
  have hs :
      (∑ k ∈ Finset.Icc u v, (partialSum a ε k - L)) =
        (v : ℝ) * (cesaro a ε v - L) -
          ((u-1 : ℕ) : ℝ) * (cesaro a ε (u-1) - L) := by
    linarith only [hsplit]
  have hvN' : (v : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hvN
  have huN' : ((u-1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show u - 1 ≤ 2*N by omega)
  rw [hs]
  calc
    _ ≤ |(v : ℝ) * (cesaro a ε v - L)| +
        |((u-1 : ℕ) : ℝ) * (cesaro a ε (u-1) - L)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((v : ℝ) * (cesaro a ε v - L))
          (-(((u-1 : ℕ) : ℝ) * (cesaro a ε (u-1) - L)))
    _ = (v : ℝ) * |cesaro a ε v - L| +
        ((u-1 : ℕ) : ℝ) * |cesaro a ε (u-1) - L| := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (v : ℝ) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ ((u-1 : ℕ) : ℝ) by positivity)]
    _ ≤ (v : ℝ) * (δ/4) + ((u-1 : ℕ) : ℝ) * (δ/4) :=
      add_le_add (mul_le_mul_of_nonneg_left hcv.le (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcu.le (Nat.cast_nonneg _))
    _ ≤ (2 * (N : ℝ)) * (δ/4) + (2 * (N : ℝ)) * (δ/4) :=
      add_le_add (mul_le_mul_of_nonneg_right hvN' (by positivity))
        (mul_le_mul_of_nonneg_right huN' (by positivity))
    _ = δ * (N : ℝ) := by ring

end ErdosHanani1962
