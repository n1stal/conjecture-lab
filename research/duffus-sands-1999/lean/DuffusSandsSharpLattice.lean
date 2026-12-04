module
public import DuffusSandsLatticeReverse
public import DuffusSandsOptimal
public import Mathlib.Tactic.DeriveFintype

/-!
# The optimal base in the original lattice inequality

This is the exact first printed Problem on p. 98 of Duffus–Sands
(Discrete Mathematics 201 (1999), 89–99). The lower example is their
Boolean lattice of rank three with one new greatest element, realised
here as the actual lower-set lattice of three minimal points under one
greatest point. Both directions of the base criterion concern the
literal lattice inequality, not just an abstract scalar relaxation.
-/

@[expose] public section
noncomputable section

namespace DuffusSands
open scoped BigOperators Classical
universe v
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

/-- The four-point poset whose ideal lattice is the source's extremal
nine-element distributive lattice. -/
inductive StarFour : Type v
  | a | b | c | top
  deriving DecidableEq

instance : Fintype (StarFour.{v}) :=
  ⟨{StarFour.a, StarFour.b, StarFour.c, StarFour.top}, by intro x; cases x <;> simp⟩

instance : PartialOrder (StarFour.{v}) where
  le x y := x=y ∨ y=StarFour.top
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hyz with h | h
    · subst z
      exact hxy
    · exact Or.inr h
  le_antisymm x y hxy hyx := by
    rcases hxy with h | hy
    · exact h
    · rcases hyx with h | hx
      · exact h.symm
      · exact hx.trans hy.symm

@[simp] lemma starFour_le (x y : StarFour.{v}) :
    x≤y ↔ x=y ∨ y=StarFour.top := Iff.rfl

lemma starFour_minima : minima (StarFour.{v})={StarFour.a,StarFour.b,StarFour.c} := by
  ext x
  rw [mem_minima]
  cases x with
  | a => simp [starFour_le]
  | b => simp [starFour_le]
  | c => simp [starFour_le]
  | top =>
    constructor
    · intro h
      have hc : (StarFour.a : StarFour.{v})=StarFour.top :=
        h StarFour.a (Or.inr rfl)
      cases hc
    · intro h
      simp at h

lemma starFour_nonmins : nonmins (StarFour.{v})={StarFour.top} := by
  ext x
  rw [mem_nonmins,starFour_minima]
  cases x <;> simp

lemma starFour_min_card : (minima (StarFour.{v})).card=3 := by
  rw [starFour_minima]
  decide

lemma starFour_nonmin_card : (nonmins (StarFour.{v})).card=1 := by
  rw [starFour_nonmins]
  simp

lemma starFour_card : Fintype.card (StarFour.{v})=4 := by
  rw [card_parts,starFour_min_card,starFour_nonmin_card]

lemma starFour_resid_chain : ResidChain (StarFour.{v}) := by
  intro x hx y hy
  rw [starFour_nonmins] at hx hy
  have hx' := Finset.mem_singleton.mp hx
  have hy' := Finset.mem_singleton.mp hy
  subst x
  subst y
  exact Or.inl le_rfl

lemma starFour_full_pred (x : StarFour.{v}) (hx : x∈nonmins (StarFour.{v})) :
    (predMin x).card=(minima (StarFour.{v})).card := by
  rw [starFour_nonmins] at hx
  have hx' := Finset.mem_singleton.mp hx
  subst x
  have he : predMin (StarFour.top : StarFour.{v})=minima (StarFour.{v}) := by
    ext z
    rw [mem_predMin,starFour_minima]
    cases z <;> simp [starFour_le,lt_iff_le_not_ge]
  rw [he]

lemma starFour_score (q : ℝ) (hq : 0<q) :
    score q (StarFour.{v})=3*q+q^(-7:ℤ) :=
  score_star_shape q hq starFour_min_card starFour_nonmin_card
    starFour_resid_chain starFour_full_pred

/-- The source's witness is an actual finite distributive lattice. -/
abbrev SharpWitness := LowerSet (StarFour.{v})

noncomputable instance sharpWitnessFintype : Fintype (SharpWitness.{v}) :=
  lowerSetFintype (StarFour.{v})

/-- A concise literal statement of the original all-lattice property. -/
def AllLattices (c : ℝ) : Prop :=
  ∀ (L : Type v) [Fintype L] [DecidableEq L] [DistribLattice L] [Nonempty L],
    (Fintype.card (JoinIrreds L):ℝ)*c^((Fintype.card L:ℝ)/2)
      ≤ ∑ a : JoinIrreds L,c^(latticeUpperCount L a)

/-- The exact value condition on the source's nine-element witness. -/
theorem witness_base_iff (c : ℝ) (hc : 1<c) :
    ((Fintype.card (JoinIrreds (SharpWitness.{v})):ℝ)*
        c^((Fintype.card (SharpWitness.{v}):ℝ)/2) ≤
          ∑ j : JoinIrreds (SharpWitness.{v}),c^(latticeUpperCount (SharpWitness.{v}) j))
      ↔ 4≤3*(c^(1/2:ℝ))+(c^(1/2:ℝ))^(-7:ℤ) := by
  have hq : 1<c^(1/2:ℝ) := Real.one_lt_rpow hc (by norm_num)
  rw [lowerSet_literal_iff,original_iff_score c hc,starFour_card,
    starFour_score _ (by linarith)]
  norm_num

/-- Complete solution of the optimal-base question: the lower example
from the original paper is the only scalar obstruction to validity
on every finite distributive lattice. -/
theorem duffus_sands_optimal_iff (c : ℝ) (hc : 1<c) :
    AllLattices.{v} c ↔ 4≤3*(c^(1/2:ℝ))+(c^(1/2:ℝ))^(-7:ℤ) := by
  constructor
  · intro h
    let : Nonempty (SharpWitness.{v}) := ⟨⊥⟩
    exact (witness_base_iff.{v} c hc).mp (h (SharpWitness.{v}))
  · intro h L _ _ _ _
    have hv := optimal_poset.{v} c hc h (JoinIrreds L)
    simpa only [lattice_ideals_card,lattice_frequency] using hv

/-- In terms of the algebraic base q of the source, the best c is q². -/
theorem duffus_sands_optimal_root (q0 c : ℝ) (hq0 : 1<q0)
    (hroot : 3*q0^8-4*q0^7+1=0) (hc : 1<c) :
    AllLattices.{v} c ↔ q0^2≤c := by
  have hc0 : 0≤c := by linarith
  have hq : 1<c^(1/2:ℝ) := Real.one_lt_rpow hc (by norm_num)
  have hs : (c^(1/2:ℝ))^2=c := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hc0]
    norm_num
  rw [duffus_sands_optimal_iff c hc,star_threshold_from_root q0 _ hq0 hq hroot]
  calc
    q0 ≤ c^(1/2:ℝ) ↔ q0^2 ≤ (c^(1/2:ℝ))^2 :=
      (sq_le_sq₀ (by linarith : 0≤q0) (by linarith : 0≤c^(1/2:ℝ))).symm
    _ ↔ q0^2≤c := by rw [hs]

/-- The exact optimal universal base exists and is the square of the
unique root greater than one of 3q⁸−4q⁷+1. -/
theorem duffus_sands_sharp :
    ∃ q0 : ℝ, 1<q0 ∧ 3*q0^8-4*q0^7+1=0 ∧
      ∀ c : ℝ, 1<c → (AllLattices.{v} c ↔ q0^2≤c) := by
  obtain ⟨q0,hq,_⟩ := star_base_exists_unique
  exact ⟨q0,hq.1,hq.2,fun c hc=>duffus_sands_optimal_root q0 c hq.1 hq.2 hc⟩

#print axioms starFour_score
#print axioms witness_base_iff
#print axioms duffus_sands_optimal_iff
#print axioms duffus_sands_optimal_root
#print axioms duffus_sands_sharp
end DuffusSands
end
