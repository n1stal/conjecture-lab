module
public import KnillDensityMaps

/-!
# Disproof of Knill's stronger P-density question

Knill, 1991 thesis, §4.8 printed p.73 (PDF p.76), asks whether every
nontrivial semilattice has the P-density property for every P. We
refute it on a fixed genuine 29-element lattice, for every complete
two-layer poset having at least 50 vertices in each layer.
-/
@[expose] public section
noncomputable section
namespace KnillDensity
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-- Literal P-density property, stated with integer cross-multiplication
instead of a quotient. The denominator is the number of filters of P,
and the numerator is the genuine number of monotone maps with all
values above the join-irreducible. -/
def DensityProperty (P L : Type*) [PartialOrder P] [Lattice L] [Fintype P] [Fintype L] : Prop :=
  ∃ a : L, KnillWeak.JoinIrred a ∧
    Fintype.card (Filters P) * Fintype.card (KnillWeak.TypedMaps P L a Finset.univ) ≤
      Fintype.card (AllMaps P L)

lemma density_gate (r : ℕ) (hr : 50≤r) : 29^(r+1) < 32^r := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hr
  subst r
  clear hr
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        29^(50+(k+1)+1) = 29^(50+k+1)*29 := by
          rw [show 50+(k+1)+1=(50+k+1)+1 by omega,pow_succ]
        _ < 32^(50+k)*32 :=
          (Nat.mul_lt_mul_of_pos_right ih (by decide:0<29)).trans_le
            (Nat.mul_le_mul_left _ (by decide:29≤32))
        _ = 32^(50+(k+1)) := by
          rw [show 50+(k+1)=(50+k)+1 by omega,pow_succ]

/-- Exponential multiplicative gap estimates for every eligible atom,
on the same fixed finite lattice at all layer sizes. -/
theorem density_separation (r : ℕ) (a : CycleSix) (ha : KnillWeak.JoinIrred a) :
    Fintype.card (AllMaps (Bipartite r) CycleSix) ≤ 29^(r+1) ∧
      32^r ≤ Fintype.card (Filters (Bipartite r)) *
        Fintype.card (KnillWeak.TypedMaps (Bipartite r) CycleSix a Finset.univ) := by
  refine ⟨all_maps_upper r,?_⟩
  have h:=Nat.mul_le_mul (filter_lower_bound r) (full_irred_lower r a ha)
  rw [←mul_pow] at h
  exact h

theorem fixed_lattice_density_false (r : ℕ) (hr : 50≤r) :
    Fintype.card CycleSix=29 ∧ ¬DensityProperty (Bipartite r) CycleSix := by
  refine ⟨cycle_card,?_⟩
  rintro ⟨a,ha,h⟩
  have hg := density_separation r a ha
  exact (not_le_of_gt ((hg.1.trans_lt (density_gate r hr)).trans_le hg.2)) h

/-- Exact universal question, with actual finite lattices and finite
partially ordered source sets. Since lattices are semilattices, the
stronger semilattice assertion from the source is thereby refuted. -/
theorem knill_density_question_false :
    ¬ (∀ (P L : Type) [PartialOrder P] [Lattice L] [Fintype P] [Fintype L],
      2≤Fintype.card L → DensityProperty P L) := by
  intro h
  have he := fixed_lattice_density_false 50 (by decide)
  exact he.2 (h (Bipartite 50) CycleSix (by rw[he.1];decide))

#print axioms density_separation
#print axioms fixed_lattice_density_false
#print axioms knill_density_question_false
end KnillDensity
end
