module
public import EG1979Base
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Finset Filter
open scoped BigOperators Topology Classical

/-- Counting the positive prefix as a sum of real indicators. -/
theorem count_eq_indicator_sum (A : Set ℕ) (N : ℕ) :
    (count A N : ℝ) = ∑ n ∈ Finset.Icc 1 N, if n∈A then (1:ℝ) else 0 := by
  classical
  unfold count
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]

theorem count_succ_real (A : Set ℕ) (N : ℕ) :
    (count A (N+1):ℝ) = (count A N:ℝ) + (if N+1∈A then 1 else 0) := by
  classical
  rw [count_eq_indicator_sum, count_eq_indicator_sum,
    Finset.sum_Icc_succ_top (show 1≤N+1 by omega)]

theorem mass_succ (A : Set ℕ) (N : ℕ) :
    mass A (N+1) = mass A N + (if N+1∈A then ((N+1:ℕ):ℝ)⁻¹ else 0) := by
  classical
  unfold mass
  rw [Finset.sum_Icc_succ_top (show 1≤N+1 by omega)]

theorem mass_compl_add (A : Set ℕ) (N : ℕ) :
    mass A N + mass Aᶜ N = mass Set.univ N := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n∈A <;> simp [hn]

theorem logDensity_compl_add (A : Set ℕ) (N : ℕ) :
    logDensity A N + logDensity Aᶜ N = logDensity Set.univ N := by
  unfold logDensity
  rw [← add_div, mass_compl_add]

theorem mass_univ_eq_harmonic (N : ℕ) : mass Set.univ N = (harmonic N:ℝ) := by
  classical
  simp only [mass, Set.mem_univ, ite_true, harmonic_eq_sum_Icc,
    Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The ordinary harmonic sum divided by log N tends to one. -/
theorem logDensity_univ_tendsto : Tendsto (logDensity Set.univ) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => 1 + (1:ℝ)/Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_log_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    unfold logDensity
    apply (le_div_iff₀ hp).2
    rw [one_mul, mass_univ_eq_harmonic]
    have hnr : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hn1 : (n:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    exact (Real.log_le_log hnr hn1).trans (log_add_one_le_harmonic n)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    unfold logDensity
    rw [mass_univ_eq_harmonic]
    calc
      _ ≤ (1+Real.log (n:ℝ))/Real.log (n:ℝ) :=
        (div_le_div_iff_of_pos_right hp).2 (harmonic_le_one_add_log n)
      _ = _ := by rw [add_div, div_self hp.ne', add_comm]

/-- The logarithm of floor(N/3), normalized by log N, tends to one. -/
theorem log_div_three_ratio : Tendsto
    (fun n : ℕ => Real.log ((n/3:ℕ):ℝ) / Real.log (n:ℝ)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => 1 - Real.log 6 / Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.log 6)).div_atTop tendsto_log_nat
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hnr : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hdiv : (n:ℝ)/6 ≤ ((n/3:ℕ):ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).2
      exact_mod_cast (show n≤(n/3)*6 by omega)
    have hlog := Real.log_le_log (show 0<(n:ℝ)/6 by positivity) hdiv
    rw [Real.log_div hnr.ne' (by norm_num : (6:ℝ)≠0)] at hlog
    calc
      _ = (Real.log (n:ℝ)-Real.log 6)/Real.log (n:ℝ) := by
        rw [sub_div,div_self hp.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right hp).2 hlog
  · filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
    have hp : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hdiv : (0:ℝ)<((n/3:ℕ):ℝ) := by exact_mod_cast (show 0<n/3 by omega)
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    exact Real.log_le_log hdiv (by exact_mod_cast Nat.div_le_self n 3)

/-- Scaling the prefix by 1/3 does not change its log-density limit when
normalization is by the unscaled log N. -/
theorem logMass_div_three_tendsto {A : Set ℕ} {c : ℝ}
    (h : Tendsto (logDensity A) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => mass A (n/3)/Real.log (n:ℝ)) atTop (𝓝 c) := by
  have hdiv : Tendsto (fun n : ℕ => n/3) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  have hprod := (h.comp hdiv).mul log_div_three_ratio
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
  have hp : Real.log ((n/3:ℕ):ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1<n/3 by omega))).ne'
  have hN : Real.log (n:ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
  change (mass A (n/3)/Real.log ((n/3:ℕ):ℝ)) *
    (Real.log ((n/3:ℕ):ℝ)/Real.log (n:ℝ)) = _
  field_simp [hp,hN]

end ErdosGraham1979
