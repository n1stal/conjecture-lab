module
public import EH1962Base

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Explicit isolated triples, at the indices 16^j for positive j. -/
def center (j : ℕ) : ℕ := 16 ^ j

def height (j : ℕ) : ℕ := 4 ^ j

def padding (j : ℕ) : ℕ := height (j - 1)

def SpikeAt (j n : ℕ) : Prop := 0 < j ∧ center j ≤ n ∧ n ≤ center j + 2

/-- Every term is 1 except the three equal entries at each isolated spike. -/
def tripleSequence (n : ℕ) : ℝ :=
  if h : ∃ j, SpikeAt j n then (height (Classical.choose h) : ℝ) else 1

theorem center_pos (j : ℕ) : 0 < center j := by
  unfold center
  positivity

theorem height_pos (j : ℕ) : 0 < height j := by
  unfold height
  positivity

theorem padding_pos (j : ℕ) : 0 < padding j := height_pos _

theorem center_succ (j : ℕ) : center (j + 1) = 16 * center j := by
  simp only [center, pow_succ]
  ring

theorem center_eq_height_sq (j : ℕ) : center j = (height j)^2 := by
  simp only [center, height, pow_two, ← mul_pow] <;> norm_num

theorem height_eq_four_padding {j : ℕ} (hj : 0 < j) : height j = 4 * padding j := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [height, padding, Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]
    omega

theorem center_strictMono : StrictMono center := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [center_succ]
  have h := center_pos j
  omega

theorem center_ge_succ (j : ℕ) : j + 1 ≤ center j := by
  induction j with
  | zero => norm_num [center]
  | succ j ih =>
    rw [center_succ]
    omega

theorem center_ge16 {j : ℕ} (hj : 0 < j) : 16 ≤ center j := by
  have h := center_strictMono.monotone (show 1 ≤ j by omega)
  simpa [center] using h

theorem height_le_center (j : ℕ) : height j ≤ center j := by
  rw [center_eq_height_sq, pow_two]
  exact Nat.le_mul_of_pos_right _ (height_pos j)

theorem four_padding_le_center {j : ℕ} (hj : 0 < j) : 4 * padding j ≤ center j := by
  rw [← height_eq_four_padding hj]
  exact height_le_center j

theorem padding_plus_one_le_center {j : ℕ} (hj : 0 < j) : padding j + 1 ≤ center j := by
  have h₁ := four_padding_le_center hj
  have h₂ := padding_pos j
  omega

theorem center_sep {i j : ℕ} (hij : i < j) : center i + 2 < center j := by
  have h := center_strictMono.monotone (show i+1 ≤ j by omega)
  rw [center_succ] at h
  have hi := center_pos i
  omega

theorem spike_unique {i j n : ℕ} (hi : SpikeAt i n) (hj : SpikeAt j n) : i = j := by
  rcases hi with ⟨_, hil, hiu⟩
  rcases hj with ⟨_, hjl, hju⟩
  rcases lt_trichotomy i j with h | h | h
  · have hh := center_sep h
    omega
  · exact h
  · have hh := center_sep h
    omega

theorem tripleSequence_on {j n : ℕ} (h : SpikeAt j n) :
    tripleSequence n = (height j : ℝ) := by
  let he : ∃ i, SpikeAt i n := ⟨j,h⟩
  have heq : Classical.choose he = j := spike_unique (Classical.choose_spec he) h
  rw [tripleSequence, dif_pos he, heq]

theorem tripleSequence_off {n : ℕ} (h : ¬ ∃ j, SpikeAt j n) : tripleSequence n = 1 := by
  rw [tripleSequence, dif_neg h]

theorem tripleSequence_ge_one (n : ℕ) : 1 ≤ tripleSequence n := by
  by_cases h : ∃ j, SpikeAt j n
  · obtain ⟨j,hj⟩ := h
    rw [tripleSequence_on hj]
    exact_mod_cast (show 1 ≤ height j from Nat.succ_le_of_lt (height_pos j))
  · rw [tripleSequence_off h]

theorem tripleSequence_le_sqrt {n : ℕ} (hn : 1 ≤ n) : tripleSequence n ≤ Real.sqrt (n : ℝ) := by
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases h : ∃ j, SpikeAt j n
  · obtain ⟨j,hj⟩ := h
    rw [tripleSequence_on hj]
    apply (Real.le_sqrt (Nat.cast_nonneg (height j)) hn₀).2
    have hsq : (height j)^2 ≤ n := by
      rw [← center_eq_height_sq]
      exact hj.2.1
    exact_mod_cast hsq
  · rw [tripleSequence_off h]
    apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) hn₀).2
    have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    simpa using hn'

theorem tripleSequence_ratio :
    Tendsto (fun n : ℕ => |tripleSequence n| / (n : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  apply squeeze_zero' (Eventually.of_forall (fun n : ℕ =>
    div_nonneg (abs_nonneg (tripleSequence n)) (Nat.cast_nonneg n))) _ hinv
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [← Real.sqrt_div_self, abs_of_nonneg (show 0 ≤ tripleSequence n from
    le_trans (by norm_num : (0:ℝ) ≤ 1) (tripleSequence_ge_one n))]
  exact div_le_div_of_nonneg_right (tripleSequence_le_sqrt hn) (Nat.cast_nonneg n)

theorem tripleSequence_neighbor (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (k+1=n ∨ k=n+1) ∧ tripleSequence n ≤ tripleSequence k := by
  by_cases h : ∃ j, SpikeAt j n
  · obtain ⟨j,hj⟩ := h
    have hj' := hj
    rcases hj' with ⟨hjp,hjl,hju⟩
    have hc := center_ge16 hjp
    by_cases hlast : n = center j + 2
    · have hk : SpikeAt j (n-1) := ⟨hjp, by omega, by omega⟩
      refine ⟨n-1, by omega, Or.inl (by omega), ?_⟩
      rw [tripleSequence_on hj, tripleSequence_on hk]
    · have hk : SpikeAt j (n+1) := ⟨hjp, by omega, by omega⟩
      refine ⟨n+1, by omega, Or.inr rfl, ?_⟩
      rw [tripleSequence_on hj, tripleSequence_on hk]
  · refine ⟨n+1, by omega, Or.inr rfl, ?_⟩
    rw [tripleSequence_off h]
    exact tripleSequence_ge_one _

theorem tripleSequence_at_center {j : ℕ} (hj : 0 < j) :
    tripleSequence (center j) = (height j : ℝ) :=
  tripleSequence_on ⟨hj, le_rfl, by omega⟩

theorem tripleSequence_at_center_one {j : ℕ} (hj : 0 < j) :
    tripleSequence (center j + 1) = (height j : ℝ) :=
  tripleSequence_on ⟨hj, by omega, by omega⟩

theorem tripleSequence_at_center_two {j : ℕ} (hj : 0 < j) :
    tripleSequence (center j + 2) = (height j : ℝ) :=
  tripleSequence_on ⟨hj, by omega, le_rfl⟩

theorem tripleSequence_before {j k : ℕ} (hj : 0 < j)
    (hl : center j - padding j < k) (hu : k < center j) : tripleSequence k = 1 := by
  apply tripleSequence_off
  rintro ⟨i,hi⟩
  rcases hi with ⟨_,hil,hiu⟩
  by_cases hij : i < j
  · have hh := center_strictMono.monotone (show i+1 ≤ j by omega)
    rw [center_succ] at hh
    have hp := four_padding_le_center hj
    have hc := center_ge16 hj
    omega
  · have hh := center_strictMono.monotone (show j ≤ i by omega)
    omega

theorem tripleSequence_after {j k : ℕ} (hj : 0 < j)
    (hl : center j + 2 < k) (hu : k ≤ center j + padding j + 1) : tripleSequence k = 1 := by
  apply tripleSequence_off
  rintro ⟨i,hi⟩
  rcases hi with ⟨_,hil,hiu⟩
  by_cases hij : j < i
  · have hh := center_strictMono.monotone (show j+1 ≤ i by omega)
    rw [center_succ] at hh
    have hp := padding_plus_one_le_center hj
    have hc := center_ge16 hj
    omega
  · have hh := center_strictMono.monotone (show i ≤ j by omega)
    omega

theorem cofinal_center (M : ℕ) : ∃ j : ℕ, 0<j ∧ M ≤ center j - padding j - 1 := by
  refine ⟨M+1, by omega, ?_⟩
  have hh := center_ge_succ M
  have hN : center (M+1) = 16 * center M := center_succ M
  have hp := four_padding_le_center (j:=M+1) (by omega)
  omega

end ErdosHanani1962
