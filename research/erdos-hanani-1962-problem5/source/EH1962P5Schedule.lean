module
public import EH1962Base
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Consecutive even-endpoint main blocks are separated by long sparse gaps. -/
def blockLo (k : ℕ) : ℕ := 4 ^ (4 ^ k)
def blockHi (k : ℕ) : ℕ := blockLo k ^ 2
def auxLabel (k : ℕ) : ℕ := blockHi k
def MainAt (k j : ℕ) : Prop := blockLo k ≤ j ∧ j < blockHi k
def PairLabel (j : ℕ) : Prop := ∃ k, MainAt k j ∨ j = auxLabel k
def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Actual series terms, at the two times j² and j²+1 of every selected label.
All other terms vanish. -/
def pairSeries (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  let j := Nat.sqrt n
  if PairLabel j then
    if n = j*j then (j : ℝ)
    else if n = j*j+1 then (j : ℝ) + δ j else 0
  else 0

/-- The weighted sign means which exactly control the sparse pair excursions. -/
def weightedMean (η : ℕ → Bool) (n : ℕ) : ℝ :=
  (∑ j ∈ (Finset.range (Nat.sqrt n + 1)).filter PairLabel,
    (j : ℝ) * bitSign (η j)) / (n : ℝ)

def gapTime (k : ℕ) : ℕ := blockLo (k+1)^2 - 1

theorem blockLo_pos (k : ℕ) : 0 < blockLo k := by
  unfold blockLo
  positivity

theorem blockLo_succ (k : ℕ) : blockLo (k+1) = blockHi k ^ 2 := by
  unfold blockHi blockLo
  rw [show (4:ℕ) ^ (k+1) = 4^k * 4 from pow_succ 4 k, pow_mul]
  ring

theorem blockLo_succ_pow (k : ℕ) : blockLo (k+1) = blockLo k ^ 4 := by
  rw [blockLo_succ, blockHi]
  ring

theorem blockLo_ge_four (k : ℕ) : 4 ≤ blockLo k := by
  induction k with
  | zero => norm_num [blockLo]
  | succ k ih =>
    rw [blockLo_succ_pow]
    calc
      4 ≤ (4:ℕ)^4 := by norm_num
      _ ≤ blockLo k ^ 4 := by gcongr

theorem blockLo_lt_hi (k : ℕ) : blockLo k < blockHi k := by
  have h := blockLo_ge_four k
  unfold blockHi
  rw [pow_two]
  have hh : 2 * blockLo k ≤ blockLo k * blockLo k := by gcongr ; omega
  omega

theorem blockHi_ge_four (k : ℕ) : 4 ≤ blockHi k :=
  (blockLo_ge_four k).trans (blockLo_lt_hi k).le

theorem blockHi_pos (k : ℕ) : 0 < blockHi k :=
  lt_of_lt_of_le (by decide) (blockHi_ge_four k)

theorem blockHi_lt_next (k : ℕ) : blockHi k < blockLo (k+1) := by
  rw [blockLo_succ]
  have h := blockHi_ge_four k
  rw [pow_two]
  have hh : 2 * blockHi k ≤ blockHi k * blockHi k := by gcongr ; omega
  omega

theorem blockLo_strictMono : StrictMono blockLo :=
  strictMono_nat_of_lt_succ fun k => (blockLo_lt_hi k).trans (blockHi_lt_next k)

theorem blockHi_strictMono : StrictMono blockHi :=
  strictMono_nat_of_lt_succ fun k => (blockHi_lt_next k).trans (blockLo_lt_hi (k+1))

theorem auxLabel_strictMono : StrictMono auxLabel := blockHi_strictMono

theorem blockHi_succ (k : ℕ) : blockHi (k+1) = blockHi k ^ 4 := by
  simp only [blockHi, blockLo_succ_pow]
  ring

theorem block_sep {i k : ℕ} (hik : i < k) : blockHi i < blockLo k :=
  (blockHi_lt_next i).trans_le (blockLo_strictMono.monotone (by omega))

theorem main_disjoint {i k j : ℕ} (hi : MainAt i j) (hk : MainAt k j) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · have hs := block_sep h
    have h₁ := hi.2
    have h₂ := hk.1
    omega
  · exact h
  · have hs := block_sep h
    have h₁ := hk.2
    have h₂ := hi.1
    omega

theorem aux_not_main (i k : ℕ) : ¬ MainAt k (auxLabel i) := by
  intro h
  change blockLo k ≤ blockHi i ∧ blockHi i < blockHi k at h
  by_cases hik : i < k
  · have hs := block_sep hik
    omega
  · have hs := blockHi_strictMono.monotone (show k ≤ i by omega)
    omega

theorem main_pairLabel {k j : ℕ} (h : MainAt k j) : PairLabel j :=
  ⟨k, Or.inl h⟩

theorem aux_pairLabel (k : ℕ) : PairLabel (auxLabel k) :=
  ⟨k, Or.inr rfl⟩

theorem pairLabel_ge_four {j : ℕ} (h : PairLabel j) : 4 ≤ j := by
  rcases h with ⟨k, hk | hk⟩
  · exact (blockLo_ge_four k).trans hk.1
  · rw [hk]
    exact blockHi_ge_four k

theorem blockLo_even (k : ℕ) : Even (blockLo k) := by
  induction k with
  | zero => exact ⟨2, by norm_num [blockLo]⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m * blockLo k ^ 3, ?_⟩
    rw [blockLo_succ_pow]
    calc
      blockLo k ^ 4 = blockLo k * blockLo k ^ 3 := by ring
      _ = _ := by rw [hm] ; ring

theorem blockHi_even (k : ℕ) : Even (blockHi k) := by
  obtain ⟨m,hm⟩ := blockLo_even k
  refine ⟨m * blockLo k, ?_⟩
  rw [blockHi]
  calc
    blockLo k ^ 2 = blockLo k * blockLo k := by ring
    _ = _ := by rw [hm] ; ring

theorem auxLabel_even (k : ℕ) : Even (auxLabel k) := blockHi_even k

theorem main_pair_iff (k h : ℕ) : MainAt k (2*h) ↔ MainAt k (2*h+1) := by
  obtain ⟨l,hl⟩ := blockLo_even k
  obtain ⟨u,hu⟩ := blockHi_even k
  unfold MainAt
  omega

theorem bitSign_abs (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_le (b : Bool) : bitSign b ≤ 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_ge (b : Bool) : -1 ≤ bitSign b := by
  cases b <;> norm_num [bitSign]

theorem label_mem_first_iff (j n : ℕ) :
    j ∈ ((Finset.range (Nat.sqrt n+1)).filter PairLabel) ↔ PairLabel j ∧ j*j ≤ n := by
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
  exact and_comm

theorem pairSeries_at_first (δ : ℕ → ℝ) {j : ℕ} (hj : PairLabel j) :
    pairSeries δ (j*j) = (j : ℝ) := by
  simp [pairSeries, Nat.sqrt_eq, hj]

theorem pairSeries_at_second (δ : ℕ → ℝ) {j : ℕ} (hj : PairLabel j) :
    pairSeries δ (j*j+1) = (j : ℝ) + δ j := by
  have h := pairLabel_ge_four hj
  have hs : Nat.sqrt (j*j+1) = j := Nat.sqrt_add_eq j (by omega)
  simp [pairSeries, hs, hj]

theorem pairSeries_off (δ : ℕ → ℝ) {n : ℕ}
    (hn : ∀ j, PairLabel j → n ≠ j*j ∧ n ≠ j*j+1) : pairSeries δ n = 0 := by
  by_cases h : PairLabel (Nat.sqrt n)
  · have h' := hn _ h
    simp [pairSeries, h, h'.1, h'.2]
  · simp [pairSeries, h]

theorem gapTime_tendsto : Tendsto gapTime atTop atTop := by
  have hm : StrictMono gapTime := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hlt := blockLo_strictMono (show k+1 < k+1+1 by omega)
    have hp : 0 < blockLo (k+1)^2 := pow_pos (blockLo_pos (k+1)) 2
    unfold gapTime
    have hh : blockLo (k+1)^2 < blockLo (k+1+1)^2 := by
      gcongr
    omega
  exact hm.tendsto_atTop

theorem blockHi_tendsto : Tendsto blockHi atTop atTop := blockHi_strictMono.tendsto_atTop

theorem label_at_gap_le {j k : ℕ}
    (hj : PairLabel j) (hn : j*j ≤ gapTime k) : j ≤ blockHi k := by
  have hlt : j < blockLo (k+1) := by
    unfold gapTime at hn
    by_contra! h
    have hp := blockLo_ge_four (k+1)
    have hs : blockLo (k+1)^2 ≤ j*j := by
      rw [pow_two]
      gcongr
    have hpos : 0 < blockLo (k+1)^2 := pow_pos (blockLo_pos (k+1)) 2
    omega
  obtain ⟨i,hi⟩ := hj
  have hlo : blockLo i ≤ j := by
    rcases hi with hm | ha
    · exact hm.1
    · rw [ha]
      exact (blockLo_lt_hi i).le
  have hki : i ≤ k := by
    by_contra! h
    have hh := blockLo_strictMono.monotone (show k+1 ≤ i by omega)
    omega
  have hhi : j ≤ blockHi i := by
    rcases hi with hm | ha
    · exact hm.2.le
    · exact ha.le
  exact hhi.trans (blockHi_strictMono.monotone hki)

theorem weightedMean_gap_bound (η : ℕ → Bool) (k : ℕ) :
    |weightedMean η (gapTime k)| ≤ 8 / (blockHi k : ℝ)^2 := by
  let S := ((Finset.range (Nat.sqrt (gapTime k)+1)).filter PairLabel)
  let U := blockHi k
  have hU : 4 ≤ U := blockHi_ge_four k
  have hUr : (4:ℝ) ≤ U := by exact_mod_cast hU
  have hpos : (0:ℝ) < U := by linarith
  have hs : S ⊆ Finset.range (U+1) := by
    intro j hj
    have h := (label_mem_first_iff j (gapTime k)).mp hj
    exact Finset.mem_range.mpr (by have hle := label_at_gap_le h.1 h.2; omega)
  have hbound : |∑ j ∈ S, (j : ℝ) * bitSign (η j)| ≤ (U:ℝ)*(U+1) := by
    calc
      |∑ j ∈ S, (j : ℝ) * bitSign (η j)| ≤ 
          ∑ j ∈ S, |(j : ℝ) * bitSign (η j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, (j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), bitSign_abs, mul_one]
      _ ≤ ∑ j ∈ Finset.range (U+1), (j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ ≤ ∑ _j ∈ Finset.range (U+1), (U : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have h : j ≤ U := by have := Finset.mem_range.mp hj; omega
        exact_mod_cast h
      _ = (U:ℝ)*(U+1) := by simp ; ring
  have hgap : (gapTime k : ℝ) = (U:ℝ)^4 - 1 := by
    unfold gapTime
    rw [blockLo_succ]
    have hp : 1 ≤ (blockHi k ^ 2) ^ 2 :=
      pow_pos (pow_pos (blockHi_pos k) 2) 2
    rw [Nat.cast_sub hp]
    push_cast
    change ((U:ℝ)^2)^2-1 = (U:ℝ)^4-1
    ring
  have hgap_pos : (0:ℝ) < gapTime k := by
    rw [hgap]
    have hh : (4:ℝ)^4 ≤ (U:ℝ)^4 := by gcongr
    norm_num at hh
    linarith
  have hcalc : (U:ℝ)*(U+1) / (gapTime k:ℝ) ≤ 8/(U:ℝ)^2 := by
    rw [div_le_div_iff₀ hgap_pos (pow_pos hpos 2), hgap]
    have h1 : (U:ℝ)^3 ≤ (U:ℝ)^4 := by
      calc
        (U:ℝ)^3 ≤ (U:ℝ)^3*(U:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ (U:ℝ)^3 by positivity) (show 0 ≤ (U:ℝ)-1 by linarith)]
        _ = (U:ℝ)^4 := by ring
    have h2 : (2:ℝ) ≤ (U:ℝ)^4 := by
      have hh : (4:ℝ)^4 ≤ (U:ℝ)^4 := by gcongr
      norm_num at hh
      linarith
    nlinarith
  unfold weightedMean
  change |(∑ j ∈ S, (j:ℝ)*bitSign (η j))/(gapTime k:ℝ)| ≤ _
  rw [abs_div, abs_of_nonneg hgap_pos.le]
  exact (div_le_div_of_nonneg_right hbound hgap_pos.le).trans hcalc

theorem weightedMean_gap_tendsto (η : ℕ → Bool) :
    Tendsto (fun k => weightedMean η (gapTime k)) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => (blockHi k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp blockHi_tendsto
  have hi : Tendsto (fun k => (blockHi k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc
  have hlim : Tendsto (fun k => 8 / (blockHi k : ℝ)^2) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (8:ℝ))).mul (hi.pow 2) using 1
    · funext k
      rw [div_eq_mul_inv, inv_pow]
    · norm_num
  have hzero : Tendsto (fun k => |weightedMean η (gapTime k)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall
      (weightedMean_gap_bound η)) hlim
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hzero ε hε
  refine ⟨N,fun k hk => ?_⟩
  simpa [Real.dist_eq, abs_abs] using hN k hk

end ErdosHanani1962
