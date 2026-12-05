module
public import EH1962Base

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

private theorem nearSum_nonnegative (a : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ nearSum a n r := by
  unfold nearSum
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- If the radius is strictly greater than one, a larger immediate
neighbor alone defeats an isolated dominant term. -/
private theorem nearSum_ge_self
    {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (hneighbor : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
      1 ≤ k ∧ (k + 1 = n ∨ k = n + 1) ∧ a n ≤ a k)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r) :
    |a n| ≤ nearSum a n r := by
  obtain ⟨k, hk, hadj, hval⟩ := hneighbor n hn
  have hkn : k ≠ n := by
    rcases hadj with h | h <;> omega
  have hkb : k ≤ n + 1 := by
    rcases hadj with h | h <;> omega
  have hceil : 1 ≤ ⌈r⌉₊ :=
    Nat.one_le_ceil_iff.mpr (by linarith)
  have hdist : |(k : ℝ) - (n : ℝ)| = 1 := by
    rcases hadj with h | h
    · have hh : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
      rw [show (k : ℝ) - (n : ℝ) = -1 by linarith]
      norm_num
    · have hh : (k : ℝ) = (n : ℝ) + 1 := by exact_mod_cast h
      rw [show (k : ℝ) - (n : ℝ) = 1 by linarith, abs_one]
  have hmem : k ∈ (Finset.Icc 1 (n + ⌈r⌉₊)).filter
      (fun j => j ≠ n ∧ |(j : ℝ) - (n : ℝ)| < r) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hk, by omega⟩, hkn, by simpa [hdist] using hr⟩
  have hnak : |a n| ≤ |a k| := by
    rw [abs_of_nonneg (by linarith [ha n hn] : 0 ≤ a n),
      abs_of_nonneg (by linarith [ha k hk] : 0 ≤ a k)]
    exact hval
  apply hnak.trans
  unfold nearSum
  exact Finset.single_le_sum (f := fun j : ℕ => |a j|) (fun j _ => abs_nonneg (a j)) hmem

/-- Small terms with an equally large immediate neighbor cannot satisfy
either of the historical sufficient emptiness hypotheses. -/
theorem no_dominance {a : ℕ → ℝ}
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (hsmall : Tendsto (fun n : ℕ => |a n| / (n : ℝ)) atTop (𝓝 0))
    (hneighbor : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
      1 ≤ k ∧ (k + 1 = n ∨ k = n + 1) ∧ a n ≤ a k) :
    ¬ IsolatedDominance a ∧ ¬ RelativeDominance a := by
  constructor
  · rintro ⟨f, hf, η, hη, hw⟩
    have hev : ∀ᶠ n : ℕ in atTop, |a n| / (n : ℝ) < η :=
      hsmall.eventually (Iio_mem_nhds hη)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨n, hnN, hn, hineq⟩ := hw N
    obtain ⟨hfn, _⟩ := hf n hn
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    by_cases hlarge : 1 < f n
    · have hnear := nearSum_ge_self ha hneighbor hn hlarge
      have hpos : 0 < η * (n : ℝ) / f n :=
        div_pos (mul_pos hη hnpos) (by linarith)
      linarith
    · have hfeq : f n = 1 := le_antisymm (le_of_not_gt hlarge) hfn
      have hratio : |a n| < η * (n : ℝ) :=
        (div_lt_iff₀ hnpos).mp (hN n hnN)
      have hnear := nearSum_nonnegative a n (f n)
      rw [hfeq, div_one] at hineq
      rw [hfeq] at hnear
      linarith
  · rintro ⟨η₁, η₂, hη₁, hη₂, hw⟩
    have hev : ∀ᶠ n : ℕ in atTop, |a n| / (n : ℝ) < η₂ :=
      hsmall.eventually (Iio_mem_nhds hη₂)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨n, hnN, hn, hineq⟩ := hw N
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hapos : 0 < |a n| := by
      rw [abs_of_nonneg (by linarith [ha n hn] : 0 ≤ a n)]
      linarith [ha n hn]
    have hratio : |a n| < η₂ * (n : ℝ) :=
      (div_lt_iff₀ hnpos).mp (hN n hnN)
    have hr : 1 < η₂ * (n : ℝ) / |a n| :=
      (lt_div_iff₀ hapos).mpr (by simpa only [one_mul] using hratio)
    have hnear := nearSum_ge_self ha hneighbor hn hr
    have hmul : (1 + η₁) * |a n| ≤
        (1 + η₁) * nearSum a n (η₂ * (n : ℝ) / |a n|) :=
      mul_le_mul_of_nonneg_left hnear (by linarith)
    have hstrict : |a n| < (1 + η₁) * |a n| := by
      nlinarith [mul_pos hη₁ hapos]
    exact (not_lt_of_ge (le_of_lt (lt_of_lt_of_le hstrict hmul))) hineq

end ErdosHanani1962
