module
public import KnillMapBounds

/-!
Complete resolution of the separate open weak-matching question in
Knill §4.2 (1991 thesis, printed p. 54); not a disproof of P-density
or the ordinary Frankl union-closed sets conjecture.
-/
@[expose] public section
noncomputable section

namespace KnillWeak
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000

/-- A fixed 17-element source poset works for every ground size n≥4. -/
lemma uniform_gap (n : ℕ) (hn : 4≤n) :
    (n+1)^2 * 4^16 < (n+1)^16 := by
  have hpow : (5:ℕ)^14 ≤ (n+1)^14 := Nat.pow_le_pow_left (by omega) _
  have hg : (4:ℕ)^16 < (5:ℕ)^14 := by norm_num
  have h0 : 0 < (n+1)^2 := Nat.pow_pos (by omega)
  calc
    (n+1)^2 * 4^16 < (n+1)^2 * (n+1)^14 :=
      Nat.mul_lt_mul_of_pos_left (hg.trans_le hpow) h0
    _ = (n+1)^16 := by rw [←pow_add]

/-- Every eligible atom fails the comparison between the actual full
filter type and actual empty filter type whenever the cardinality gate
holds. -/
theorem atom_type_gap {n k : ℕ} (hn : 4≤n)
    (hg : (n+1)^2*4^k < (n+1)^k) (i : Fin n) :
    Fintype.card (TypedMaps (Star k) (RankThree n) (point i) ∅) <
      Fintype.card (TypedMaps (Star k) (RankThree n) (point i) Finset.univ) :=
  (empty_type_upper i).trans_lt (hg.trans_le (top_type_lower hn i))

instance (k : ℕ) : Nonempty (Star k) := ⟨.greatest⟩

/-- Infinite-family counterexamples whenever the explicit cardinality
gate holds. -/
theorem rank_three_failure (n k : ℕ) (hn : 4≤n)
    (hg : (n+1)^2*4^k < (n+1)^k) :
    Fintype.card (RankThree n) ≥ 2 ∧ ¬WeakDownward (Star k) (RankThree n) := by
  refine ⟨rank_nontrivial hn,?_⟩
  rintro ⟨a,ha,hw⟩
  have h := hw (∅ : Finset (Star k)) empty_filter
  rcases classify_irred hn a ha with hbot | ⟨i,hi⟩
  · subst a
    exact (not_le_of_gt bottom_fails) h
  · subst a
    exact (not_le_of_gt (atom_type_gap hn hg i)) h

/-- A single fixed 17-element source poset disproves the property for
every n≥4. -/
theorem rank_three_weak_downward_false (n : ℕ) (hn : 4≤n) :
    Fintype.card (RankThree n) ≥ 2 ∧ ¬WeakDownward (Star 16) (RankThree n) :=
  rank_three_failure n 16 hn (uniform_gap n hn)

/-- A four-element source poset suffices, uniformly for every n≥64.
The proof does not evaluate the set of order-preserving maps. -/
theorem four_element_poset_failure (n : ℕ) (hn : 64≤n) :
    Fintype.card (RankThree n) ≥ 2 ∧ ¬WeakDownward (Star 3) (RankThree n) := by
  apply rank_three_failure n 3 (by omega)
  have hp : 0 < (n+1)^2 := Nat.pow_pos (by omega)
  calc
    (n+1)^2*4^3 < (n+1)^2*(n+1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hp
    _ = (n+1)^3 := (pow_succ _ _).symm

/-- The exact universal question asked in §4.2 is false. All objects
in the quantification are actual finite partially ordered sets and
actual finite lattices. -/
theorem knill_weak_downward_question_false :
    ¬ (∀ (P L : Type) [PartialOrder P] [Lattice L] [Fintype P] [Fintype L],
      2 ≤ Fintype.card L → WeakDownward P L) := by
  intro h
  have he := rank_three_weak_downward_false 4 (by omega)
  exact he.2 (h (Star 16) (RankThree 4) he.1)

#print axioms atom_type_gap
#print axioms rank_three_weak_downward_false
#print axioms four_element_poset_failure
#print axioms knill_weak_downward_question_false
end KnillWeak
end
