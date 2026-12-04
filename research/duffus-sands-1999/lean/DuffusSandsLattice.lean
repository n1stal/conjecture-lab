module
public import DuffusSandsCharges
public import Mathlib.Order.Birkhoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The literal finite-distributive-lattice form of Duffus–Sands's final Problem

Duffus–Sands, *An inequality for the sizes of prime filters of finite distributive lattices*, Discrete Mathematics 201
(1999), 89–99, p. 98, equation (7) and the final printed Problem.
DOI: 10.1016/S0012-365X(98)00313-6.

The finite ideal count and each upper-interval count are identified with
their actual counterparts in the original lattice by Mathlib's proved
Birkhoff order isomorphism, not an assumed cardinality or frequency model.
-/

@[expose] public section

noncomputable section

namespace DuffusSands
open scoped BigOperators Classical
universe v
variable (L : Type v) [Fintype L] [DecidableEq L] [DistribLattice L]
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- The literal join-irreducibles of a finite lattice. Mathlib's
`SupIrred` means a nonminimal element which is not a join of two
strictly smaller ones, i.e. the standard join-irreducibles in the paper. -/
abbrev JoinIrreds := {a : L // SupIrred a}

/-- The actual cardinality of the upper interval [a,1]. -/
def latticeUpperCount (a : JoinIrreds L) : ℕ :=
  (Finset.univ.filter (fun b : L => (a : L) ≤ b)).card

/-- The actual set of irreducibles of L below an element. -/
def latticeIdeal (b : L) : Finset (JoinIrreds L) :=
  Finset.univ.filter (fun a => (a : L) ≤ b)

@[simp] lemma latticeIdeal_mem (a : JoinIrreds L) (b : L) :
    a ∈ latticeIdeal L b ↔ (a : L) ≤ b := by
  simp [latticeIdeal]

lemma latticeIdeal_lower (b : L) : Lower (latticeIdeal L b) := by
  intro a d hd had
  exact (latticeIdeal_mem L a b).mpr
    (le_trans had ((latticeIdeal_mem L d b).mp hd))

/-- A finite nonempty lattice has a bottom; Birkhoff's representation
is exactly the map sending a lattice element to its lower irreducibles. -/
def latticeBirkhoff [Nonempty L] : L ≃o LowerSet (JoinIrreds L) := by
  letI : OrderBot L := Fintype.toOrderBot L
  exact OrderIso.lowerSetSupIrred

@[simp] lemma latticeBirkhoff_mem [Nonempty L] (a : JoinIrreds L) (b : L) :
    a ∈ latticeBirkhoff L b ↔ (a : L) ≤ b := by
  rfl

lemma latticeIdeal_injective [Nonempty L] :
    Function.Injective (latticeIdeal L) := by
  intro b d h
  apply (latticeBirkhoff L).injective
  ext a
  calc
    a ∈ latticeBirkhoff L b ↔ a ∈ latticeIdeal L b :=
      (latticeBirkhoff_mem L a b).trans (latticeIdeal_mem L a b).symm
    _ ↔ a ∈ latticeIdeal L d := by rw [h]
    _ ↔ a ∈ latticeBirkhoff L d :=
      (latticeIdeal_mem L a d).trans (latticeBirkhoff_mem L a d).symm

/-- Every actual order ideal of the join-irreducibles is obtained,
uniquely, from an element of the original lattice. -/
lemma latticeIdeals_eq [Nonempty L] :
    Finset.univ.image (latticeIdeal L) = ideals (JoinIrreds L) := by
  ext I
  constructor
  · intro h
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
    exact mem_ideals.mpr (latticeIdeal_lower L b)
  · intro h
    have hI : Lower I := mem_ideals.mp h
    let D : LowerSet (JoinIrreds L) :=
      ⟨(I : Set (JoinIrreds L)), fun _ _ hle hy => hI hy hle⟩
    obtain ⟨b, hb⟩ := (latticeBirkhoff L).surjective D
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
    ext a
    calc
      a ∈ latticeIdeal L b ↔ a ∈ latticeBirkhoff L b :=
        (latticeIdeal_mem L a b).trans (latticeBirkhoff_mem L a b).symm
      _ ↔ a ∈ I := by rw [hb]; rfl

/-- The poset ideal count in the proof equals the size of the actual
finite distributive lattice. -/
@[simp] lemma lattice_ideals_card [Nonempty L] :
    (ideals (JoinIrreds L)).card = Fintype.card L := by
  rw [← latticeIdeals_eq L,
    Finset.card_image_of_injective _ (latticeIdeal_injective L), Finset.card_univ]

/-- The poset frequency of each irreducible equals the actual number
of original lattice elements above that irreducible. -/
@[simp] lemma lattice_frequency [Nonempty L] (a : JoinIrreds L) :
    u a = latticeUpperCount L a := by
  have he : (Finset.univ.filter (fun b : L => (a : L) ≤ b)).image
      (latticeIdeal L) = containing a := by
    ext I
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact mem_containing.mpr ⟨latticeIdeal_lower L b,
        (latticeIdeal_mem L a b).mpr (Finset.mem_filter.mp hb).2⟩
    · intro h
      obtain ⟨hlo, ha⟩ := mem_containing.mp h
      have hI : I ∈ ideals (JoinIrreds L) := mem_ideals.mpr hlo
      rw [← latticeIdeals_eq L] at hI
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hI
      rw [← hb] at ha
      exact Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, (latticeIdeal_mem L a b).mp ha⟩,
        hb⟩
  unfold u latticeUpperCount
  rw [← he, Finset.card_image_of_injective _ (latticeIdeal_injective L)]

/-- **Duffus–Sands's final Problem, p. 98 (1999), affirmative.**
For every fixed real c>1, equation (7) holds in every sufficiently
large finite distributive lattice, with a size threshold independent
of the lattice and of its join-irreducible poset. -/
theorem duffus_sands_eventual (c : ℝ) (hc : 1 < c) :
    ∃ M : ℕ, ∀ (K : Type v) [Fintype K] [DecidableEq K]
      [DistribLattice K] [Nonempty K], M ≤ Fintype.card K →
      (Fintype.card (JoinIrreds K) : ℝ) *
          c ^ ((Fintype.card K : ℝ) / 2) ≤
        ∑ a : JoinIrreds K, c ^ latticeUpperCount K a := by
  obtain ⟨M, hM⟩ := eventual_poset.{v} c hc
  refine ⟨M, ?_⟩
  intro K _ _ _ _ hK
  have hp : M ≤ (ideals (JoinIrreds K)).card := by
    simpa only [lattice_ideals_card] using hK
  have h := hM (JoinIrreds K) hp
  simpa only [lattice_ideals_card, lattice_frequency] using h

#print axioms lattice_ideals_card
#print axioms lattice_frequency
#print axioms duffus_sands_eventual
end DuffusSands
end
