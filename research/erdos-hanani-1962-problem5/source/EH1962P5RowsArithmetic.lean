module
public import EH1962P5Schedule

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Disjoint row slots, characterized by the exact dyadic valuation of a positive label-pair index. -/
def rowSlot (r h : ℕ) : Prop := h % 2^(r+1) = 2^r

/-- Within each main block, the even label has positive sign. Its odd partner
has negative sign precisely when its associated row has supplied a witness. -/
def RowRules (η : ℕ → Bool) (y : ℕ → ℕ → Bool) : Prop :=
  ∀ k h, MainAt k (2*h) → 
    η (2*h) = true ∧ 
      (η (2*h+1) = false ↔ ∃ r < k, rowSlot r h ∧ ∃ m ≤ k, y r m = true)

theorem rowSlot_unique {r s h : ℕ} (hr : rowSlot r h) (hs : rowSlot s h) : r = s := by
  have haux : ∀ a b : ℕ, a < b → rowSlot a h → rowSlot b h → False := by
    intro a b hab ha hb
    unfold rowSlot at ha hb
    have hd₁ : (2:ℕ)^(a+1) ∣ 2^(b+1) := Nat.pow_dvd_pow 2 (by omega)
    have hd₂ : (2:ℕ)^(a+1) ∣ 2^b := Nat.pow_dvd_pow 2 (by omega)
    have hh := Nat.mod_mod_of_dvd h hd₁
    rw [hb, Nat.dvd_iff_mod_eq_zero.mp hd₂, ha] at hh
    have hp : 0 < (2:ℕ)^a := by positivity
    omega
  rcases lt_trichotomy r s with hlt | he | hgt
  · exact False.elim (haux _ _ hlt hr hs)
  · exact he
  · exact False.elim (haux _ _ hgt hs hr)

theorem not_rowSlot_below_dvd {R h : ℕ}
    (hn : ∀ r < R, ¬ rowSlot r h) : (2:ℕ)^R ∣ h := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hd : (2:ℕ)^R ∣ h := ih (fun r hr => hn r (by omega))
    have hpow : (2:ℕ)^R ∣ 2^(R+1) := Nat.pow_dvd_pow 2 (by omega)
    have hh : (h % (2:ℕ)^(R+1)) % (2:ℕ)^R = 0 := by
      rw [Nat.mod_mod_of_dvd h hpow, Nat.dvd_iff_mod_eq_zero.mp hd]
    obtain ⟨q,hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr hh
    have hp : 0 < (2:ℕ)^R := by positivity
    have hl := Nat.mod_lt h (show 0 < (2:ℕ)^(R+1) by positivity)
    rw [hq, pow_succ] at hl
    have hq2 : q < 2 := by
      by_contra! hc
      have hc' : (2:ℕ)^R * 2 ≤ 2^R*q := by gcongr
      omega
    have hq0 : q = 0 := by
      by_contra! hc
      have hq1 : q=1 := by omega
      apply hn R (by omega)
      unfold rowSlot
      rw [hq,hq1,mul_one]
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [hq,hq0,mul_zero]

theorem rowSlot_progression (r t : ℕ) : rowSlot r (2^r + 2^(r+1)*t) := by
  unfold rowSlot
  have hd : (2:ℕ)^(r+1) ∣ 2^(r+1)*t := ⟨t,rfl⟩
  have hp : (2:ℕ)^r < 2^(r+1) := by
    rw [pow_succ]
    have hh : 0 < (2:ℕ)^r := by positivity
    omega
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp]

theorem blockHi_pow_two (k : ℕ) : blockHi k = (2:ℕ)^(4^k*4) := by
  calc
    blockHi k = ((4:ℕ)^(4^k))^2 := rfl
    _ = (4:ℕ)^(4^k*2) := (pow_mul _ _ _).symm
    _ = ((2:ℕ)^2)^(4^k*2) := by norm_num
    _ = (2:ℕ)^(2*(4^k*2)) := (pow_mul _ _ _).symm
    _ = _ := by congr 1; ring

theorem blockHi_dvd_two_pow {k d : ℕ} (hd : d ≤ k+3) : (2:ℕ)^d ∣ blockHi k := by
  rw [blockHi_pow_two]
  have h : k+3 ≤ (4:ℕ)^k*4 := by
    clear hd
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  exact Nat.pow_dvd_pow 2 (hd.trans h)

theorem blockLo_twice_le_hi (k : ℕ) : 2*blockLo k ≤ blockHi k := by
  rw [blockHi,pow_two]
  have hp := blockLo_ge_four k
  gcongr
  omega

theorem aux_double_le {i k : ℕ} (h : i < k) : 2*auxLabel i ≤ auxLabel k := by
  have hu : 4 ≤ blockHi i := blockHi_ge_four i
  have hstep : 2*blockHi i ≤ blockHi (i+1) := by
    rw [blockHi_succ]
    have hsq : 2*blockHi i ≤ blockHi i^2 := by rw [pow_two]; gcongr; omega
    have hsq' : blockHi i^2 ≤ blockHi i^4 := by
      exact pow_le_pow_right' (by omega) (by decide)
    exact hsq.trans hsq'
  exact hstep.trans (blockHi_strictMono.monotone (show i+1 ≤ k by omega))

theorem aux_not_odd (h k : ℕ) : 2*h+1 ≠ auxLabel k := by
  obtain ⟨u,hu⟩ := auxLabel_even k
  omega

/-- Absolute weight of the spare labels only. -/
def auxWeight (j : ℕ) : ℝ :=
  if ∃ k, j=auxLabel k then (j:ℝ) else 0

theorem auxWeight_nonneg (j : ℕ) : 0 ≤ auxWeight j := by
  unfold auxWeight
  split <;> positivity

theorem auxWeight_le (j : ℕ) : auxWeight j ≤ (j:ℝ) := by
  unfold auxWeight
  split
  · rfl
  · positivity

theorem auxWeight_odd (h : ℕ) : auxWeight (2*h+1) = 0 := by
  unfold auxWeight
  rw [ite_eq_right (fun ⟨k,hk⟩ => aux_not_odd h k hk)]

/-- The auxiliary labels grow at least geometrically. Their total weight up
to a cutoff N is at most 2N, regardless of their assigned signs. -/
theorem auxWeight_budget (N : ℕ) : (∑ j ∈ Finset.range N, auxWeight j) ≤ 2*(N:ℝ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => simp
    | succ H =>
      rw [Finset.sum_range_succ]
      by_cases h : ∃ k, H=auxLabel k
      · obtain ⟨k,hk⟩ := h
        have hH : 4 ≤ H := by rw [hk]; exact blockHi_ge_four k
        let B := H/2+1
        have hBH : B ≤ H := by dsimp [B]; omega
        have hsum : (∑ j ∈ Finset.range B, auxWeight j) =
            ∑ j ∈ Finset.range H, auxWeight j := by
          apply Finset.sum_subset
          · intro j hj
            exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hBH)
          · intro j hj hnot
            have hjH := Finset.mem_range.mp hj
            have hjB : B ≤ j := by
              by_contra! hc
              exact hnot (Finset.mem_range.mpr hc)
            unfold auxWeight
            apply ite_eq_right
            rintro ⟨i,hi⟩
            have hik : i < k := by
              by_contra! hki
              have hh := auxLabel_strictMono.monotone hki
              rw [← hi,← hk] at hh
              omega
            have hd := aux_double_le hik
            rw [← hi,← hk] at hd
            dsimp [B] at hjB
            omega
        have hval : auxWeight H = (H:ℝ) := ite_eq_left ⟨k,hk⟩
        rw [← hsum,hval]
        have hprev := ih B (by omega)
        have hb : 2*B ≤ H+2 := by dsimp [B]; omega
        have hbr : 2*(B:ℝ) ≤ (H:ℝ)+2 := by exact_mod_cast hb
        push_cast
        linarith
      · have hval : auxWeight H = 0 := ite_eq_right h
        rw [hval,add_zero]
        have hprev := ih H (by omega)
        push_cast
        linarith

/-- Adjacent even and odd indices give an exact decomposition of prefix sums. -/
theorem sum_range_pair (f : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range (2*M), f j) =
      ∑ h ∈ Finset.range M, (f (2*h)+f (2*h+1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ht : 2*(M+1)=2*M+1+1 := by omega
    calc
      (∑ j ∈ Finset.range (2*(M+1)), f j) =
          (∑ j ∈ Finset.range (2*M), f j)+f (2*M)+f (2*M+1) := by
            rw [ht,Finset.sum_range_succ,Finset.sum_range_succ]
      _ = ∑ h ∈ Finset.range (M+1), (f (2*h)+f (2*h+1)) := by
            rw [ih,Finset.sum_range_succ]
            ring

theorem auxWeight_even_budget (M : ℕ) :
    (∑ h ∈ Finset.range M, auxWeight (2*h)) ≤ 4*(M:ℝ) := by
  calc
    (∑ h ∈ Finset.range M, auxWeight (2*h)) =
        ∑ h ∈ Finset.range M, (auxWeight (2*h)+auxWeight (2*h+1)) := by
          simp only [auxWeight_odd,add_zero]
    _ = ∑ j ∈ Finset.range (2*M), auxWeight j := (sum_range_pair _ _).symm
    _ ≤ 2*((2*M:ℕ):ℝ) := auxWeight_budget _
    _ = 4*(M:ℝ) := by push_cast; ring

theorem card_dvd_range (d M : ℕ) (_hd : 0 < d) :
    ((Finset.range M).filter (fun h => d ∣ h)).card ≤ M/d+1 := by
  let S := (Finset.range M).filter (fun h => d ∣ h)
  have hc : S.card ≤ (Finset.range (M/d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun h:ℕ => h/d)
    · intro h hh
      have hh' := (Finset.mem_filter.mp hh).1
      have hhM := Finset.mem_range.mp hh'
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hhM.le))
    · intro a ha b hb hab
      have had := (Finset.mem_filter.mp ha).2
      have hbd := (Finset.mem_filter.mp hb).2
      have ha' := Nat.div_mul_cancel had
      have hb' := Nat.div_mul_cancel hbd
      change a/d=b/d at hab
      rw [hab,hb'] at ha'
      exact ha'.symm
  simpa [S] using hc

end ErdosHanani1962
