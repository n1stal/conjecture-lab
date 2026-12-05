module
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Finset Filter
open scoped BigOperators Topology

/-- The literal avoidance condition on positive integer triples. -/
def TripleFree (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (n ∈ A ∧ 2*n ∈ A ∧ 3*n ∈ A)

/-- Positive integers whose 3-adic valuation is even. -/
def evenThree : Set ℕ := {n | 0 < n ∧ Even (padicValNat 3 n)}

/-- Actual cardinality of the positive prefix. -/
def count (A : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card

/-- Actual truncated harmonic mass. -/
def mass (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc 1 N, if n ∈ A then (n:ℝ)⁻¹ else 0

def density (A : Set ℕ) (N : ℕ) : ℝ := (count A N:ℝ)/(N:ℝ)

def logDensity (A : Set ℕ) (N : ℕ) : ℝ := mass A N / Real.log (N:ℝ)

theorem evenThree_pos {n : ℕ} (h : n ∈ evenThree) : 0 < n := h.1

theorem val_three_double {n : ℕ} (hn : 0 < n) :
    padicValNat 3 (2*n) = padicValNat 3 n := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_three]
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2:ℕ)), zero_add]

theorem val_three_triple {n : ℕ} (hn : 0 < n) :
    padicValNat 3 (3*n) = padicValNat 3 n + 1 := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_eq_factorization Nat.prime_three]
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
    Nat.prime_three.factorization]
  simp [Nat.add_comm]

theorem evenThree_double_iff {n : ℕ} (hn : 0 < n) :
    2*n ∈ evenThree ↔ n ∈ evenThree := by
  have h2 : 0 < 2*n := by omega
  simp only [evenThree, Set.mem_ofPred_eq, h2, hn, true_and, val_three_double hn]

theorem evenThree_triple_iff {n : ℕ} (hn : 0 < n) :
    3*n ∈ evenThree ↔ n ∉ evenThree := by
  have h3 : 0 < 3*n := by omega
  simp only [evenThree, Set.mem_ofPred_eq, h3, hn, true_and, val_three_triple hn,
    Nat.even_add_one]

theorem not_evenThree_dvd {n : ℕ} (hn : 0 < n) (h : n ∉ evenThree) : 3 ∣ n := by
  by_contra hnd
  apply h
  refine ⟨hn, ?_⟩
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnd]
  exact ⟨0,rfl⟩

theorem evenThree_free : TripleFree evenThree := by
  intro n hn h
  exact (evenThree_triple_iff hn).mp h.2.2 h.1

theorem count_le (A : Set ℕ) (N : ℕ) : count A N ≤ N := by
  classical
  unfold count
  calc
    _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_compl_add (A : Set ℕ) (N : ℕ) : count A N + count Aᶜ N = N := by
  classical
  unfold count
  simpa only [Set.mem_compl_iff, Nat.card_Icc, Nat.add_sub_cancel] using
    (Finset.card_filter_add_card_filter_not (s:=Finset.Icc 1 N) (fun n => n ∈ A))

theorem density_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ density A N := by
  unfold density
  positivity

theorem density_le_one (A : Set ℕ) (N : ℕ) : density A N ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN, density]
  · unfold density
    have hp : (0:ℝ) < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    exact (div_le_one hp).2 (by exact_mod_cast count_le A N)

theorem density_compl_add {A : Set ℕ} {N : ℕ} (hN : 0 < N) :
    density A N + density Aᶜ N = 1 := by
  unfold density
  rw [← add_div]
  have h : (count A N:ℝ) + (count Aᶜ N:ℝ) = (N:ℝ) := by
    exact_mod_cast count_compl_add A N
  rw [h]
  exact div_self (by exact_mod_cast hN.ne')

end ErdosGraham1979
