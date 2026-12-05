module
public import EH1962Sequence
public import EH1962OddCluster
public import EH1962Dominance

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Every full sign assignment to the explicit positive dense sequence fails
finite C₁-summability. This is the actual infinite attainability set. -/
theorem tripleSequence_attainable_empty : attainable tripleSequence = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro L hL
  rcases hL with ⟨ε, hsign, hconv⟩
  obtain ⟨M, hsmall⟩ := cesaro_small_interval hconv (δ := (1:ℝ)/32) (by norm_num)
  obtain ⟨j, hj, hcof⟩ := cofinal_center M
  have hNm := padding_plus_one_le_center hj
  have hm := padding_pos j
  have hNpos := center_pos j
  have hB : 0 < (height j : ℝ) := by exact_mod_cast (height_pos j)
  have hfour : (height j : ℝ) = 4 * (padding j : ℝ) := by
    exact_mod_cast (height_eq_four_padding hj)
  have hmB : (padding j : ℝ) = (height j : ℝ)/4 := by linarith
  obtain ⟨u,v,huv,hlower⟩ := odd_cluster_large_interval
    (a := tripleSequence) (ε := ε) (L := L) (B := (height j : ℝ))
    (N := center j) (m := padding j) hsign hNm hm hB hmB
    (tripleSequence_at_center hj) (tripleSequence_at_center_one hj)
    (tripleSequence_at_center_two hj)
    (fun k hl hu => tripleSequence_before hj hl hu)
    (fun k hl hu => tripleSequence_after hj hl hu)
  have huM : M ≤ u - 1 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hu : 1 ≤ u := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have huv' : u ≤ v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hv : v ≤ 2 * center j := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hupper := hsmall u v (center j) huM hu huv' hv
  have hsq : (center j : ℝ) = (height j : ℝ)^2 := by
    exact_mod_cast (center_eq_height_sq j)
  have hNpos' : 0 < (center j : ℝ) := by exact_mod_cast hNpos
  rw [← hsq] at hlower
  linarith

/-- Neither original isolated-spike obstruction is necessary. -/
theorem tripleSequence_no_dominance :
    ¬ IsolatedDominance tripleSequence ∧ ¬ RelativeDominance tripleSequence :=
  no_dominance (fun n _ => tripleSequence_ge_one n) tripleSequence_ratio tripleSequence_neighbor

/-- Erdős and Hanani, On C₁-summability of series, Michigan Math. J. 9 (1962),
Problem 2 p.10, answered negatively by a single everywhere-positive real series.
It fails BOTH historical necessary-condition candidates, even with O(√n) terms. -/
theorem erdos_hanani_1962_problem2 :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
      (∀ n : ℕ, 1 ≤ n → a n ≤ Real.sqrt (n:ℝ)) ∧
      attainable a = ∅ ∧ ¬ IsolatedDominance a ∧ ¬ RelativeDominance a := by
  exact ⟨tripleSequence, fun n _ => tripleSequence_ge_one n,
    fun _ hn => tripleSequence_le_sqrt hn,
    tripleSequence_attainable_empty, tripleSequence_no_dominance⟩

/-- The exact universal converse of their Theorem 3 is false. -/
theorem not_isolated_necessity :
    ¬ (∀ a : ℕ → ℝ, attainable a = ∅ → IsolatedDominance a) := by
  intro h
  exact tripleSequence_no_dominance.1 (h tripleSequence tripleSequence_attainable_empty)

/-- The exact universal converse of their Corollary 4 is false. -/
theorem not_relative_necessity :
    ¬ (∀ a : ℕ → ℝ, attainable a = ∅ → RelativeDominance a) := by
  intro h
  exact tripleSequence_no_dominance.2 (h tripleSequence tripleSequence_attainable_empty)

/-- Even necessity of the disjunction of the two original conditions fails. -/
theorem not_disjunctive_necessity :
    ¬ (∀ a : ℕ → ℝ, attainable a = ∅ → IsolatedDominance a ∨ RelativeDominance a) := by
  intro h
  rcases h tripleSequence tripleSequence_attainable_empty with hi | hr
  · exact tripleSequence_no_dominance.1 hi
  · exact tripleSequence_no_dominance.2 hr

#print axioms erdos_hanani_1962_problem2
#print axioms not_isolated_necessity
#print axioms not_relative_necessity
#print axioms not_disjunctive_necessity

end ErdosHanani1962
