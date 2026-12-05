module
public import KnillModel
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases

/-!
# Fixed cyclic-six closure lattice

The actual lattice of all subsets of the cyclic six-set satisfying
`i,i+2 ∈ A → i+1 ∈ A`. The closure relation is literal, and finite
cardinality tests below reduce over only 64 possible ground sets.
This is not a stand-in poset or an abstract numerical profile.
-/
@[expose] public section
noncomputable section
namespace KnillDensity
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

def CycleClosed (s : Finset (Fin 6)) : Prop :=
  ∀ i : Fin 6, i ∈ s → i+2 ∈ s → i+1 ∈ s

instance (s : Finset (Fin 6)) : Decidable (CycleClosed s) := by
  unfold CycleClosed
  infer_instance

abbrev CycleSix := {s : Finset (Fin 6) // CycleClosed s}

/-- Computable exact enumeration, used only for the small local counts. -/
instance cycleFintype : Fintype CycleSix :=
  Fintype.subtype (Finset.univ.filter CycleClosed) (by intro x; simp)

lemma cycle_closed_inter (a b : CycleSix) : CycleClosed (a.val ∩ b.val) := by
  intro i hi hj
  exact Finset.mem_inter.mpr
    ⟨a.property i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1,
     b.property i (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2⟩

/-- Meet is actual set intersection. -/
def cycleMeet (a b : CycleSix) : CycleSix := ⟨a.val ∩ b.val,cycle_closed_inter a b⟩

/-- Closure of a set: intersection of every genuinely closed superset. -/
def cycleClosure (s : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => ∀ t : CycleSix, s ⊆ t.val → i ∈ t.val)

lemma mem_cycleClosure (s : Finset (Fin 6)) (i : Fin 6) :
    i ∈ cycleClosure s ↔ ∀ t : CycleSix, s ⊆ t.val → i ∈ t.val := by
  simp [cycleClosure]

lemma cycleClosure_closed (s : Finset (Fin 6)) : CycleClosed (cycleClosure s) := by
  intro i hi hj
  apply (mem_cycleClosure s (i+1)).mpr
  intro t ht
  exact t.property i ((mem_cycleClosure s i).mp hi t ht)
    ((mem_cycleClosure s (i+2)).mp hj t ht)

def cycleJoin (a b : CycleSix) : CycleSix :=
  ⟨cycleClosure (a.val ∪ b.val),cycleClosure_closed _⟩

instance cycleLattice : Lattice CycleSix where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm a b ha hb := Subtype.ext (Finset.Subset.antisymm ha hb)
  sup := cycleJoin
  le_sup_left a b := by
    intro i hi
    apply (mem_cycleClosure _ i).mpr
    intro t ht
    exact ht (Finset.mem_union_left _ hi)
  le_sup_right a b := by
    intro i hi
    apply (mem_cycleClosure _ i).mpr
    intro t ht
    exact ht (Finset.mem_union_right _ hi)
  sup_le a b c ha hb := by
    intro i hi
    exact (mem_cycleClosure _ i).mp hi c (Finset.union_subset ha hb)
  inf := cycleMeet
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ ha hb := Finset.subset_inter ha hb

instance cycleBot : OrderBot CycleSix where
  bot := ⟨∅,by intro i hi; simp at hi⟩
  bot_le _ := Finset.empty_subset _

instance cycleTop : OrderTop CycleSix where
  top := ⟨Finset.univ,by intro i _ _;exact Finset.mem_univ _⟩
  le_top _ := Finset.subset_univ _

@[simp] lemma cycle_le (a b : CycleSix) : a ≤ b ↔ a.val ⊆ b.val := Iff.rfl

instance cycleDecidableLE (a b : CycleSix) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val ⊆ b.val))

lemma singleton_closed (i : Fin 6) : CycleClosed {i} := by
  fin_cases i <;> decide

def atom (i : Fin 6) : CycleSix := ⟨{i},singleton_closed i⟩
@[simp] lemma atom_le (i : Fin 6) (a : CycleSix) : atom i ≤ a ↔ i ∈ a.val := by
  simp [cycle_le,atom]

/-- Actual join of the atoms contained in a closed row. -/
lemma cycle_atomistic (a : CycleSix) : a.val.sup atom = a := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact (atom_le i a).mpr hi
  · intro i hi
    exact (atom_le i _).mp (Finset.le_sup (f:=atom) hi)

/-- All candidates in the inclusive join-irreducible convention of
Knill are the bottom or the six singleton atoms. -/
lemma cycle_irred (a : CycleSix) (ha : KnillWeak.JoinIrred a) :
    a = ⊥ ∨ ∃ i : Fin 6, a = atom i := by
  have haux : ∀ s : Finset (Fin 6), s.sup atom = a →
      a = ⊥ ∨ ∃ i : Fin 6, a = atom i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro he
        left
        simpa using he.symm
    | insert i s hi ih =>
        intro he
        rw [Finset.sup_insert] at he
        rcases ha (atom i) (s.sup atom) he with hp|hp
        · exact Or.inr ⟨i,hp.symm⟩
        · exact ih hp
  exact haux a.val (cycle_atomistic a)

abbrev Lower (x : CycleSix) := {a : CycleSix // a ≤ x}
abbrev Upper (x : CycleSix) := {a : CycleSix // x ≤ a}
instance lowerFintype (x : CycleSix) : Fintype (Lower x) :=
  Fintype.subtype (Finset.univ.filter (fun a:CycleSix => a≤x)) (by
      intro a
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
instance upperFintype (x : CycleSix) : Fintype (Upper x) :=
  Fintype.subtype (Finset.univ.filter (fun a:CycleSix => x≤a)) (by
      intro a
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

lemma cycle_card : Fintype.card CycleSix = 29 := by decide

/-- The precise interval-sandwich capacity inequality, verified on the
literal small closure lattice. This is the only whole-lattice finite
cardinality gate; all large poset-map counts are symbolic. -/
lemma cycle_interval_product : ∀ x : CycleSix,
    Fintype.card (Lower x) * Fintype.card (Upper x) ≤ 29 := by
  decide

/-- Each atom is the middle of a three-consecutive-point closed row. -/
def centerSet (i : Fin 6) : Finset (Fin 6) := {i-1,i,i+1}
lemma center_closed (i : Fin 6) : CycleClosed (centerSet i) := by
  fin_cases i <;> decide

def center (i : Fin 6) : CycleSix := ⟨centerSet i,center_closed i⟩
lemma atom_center (i : Fin 6) : atom i ≤ center i := by
  rw [atom_le]
  simp [center,centerSet]

abbrev CenterLower (i : Fin 6) := {a : CycleSix // a ≤ center i ∧ atom i ≤ a}
instance centerLowerFintype (i : Fin 6) : Fintype (CenterLower i) :=
  Fintype.subtype (Finset.univ.filter (fun a:CycleSix => a≤center i ∧ atom i≤a))
    (by
      intro a
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

lemma center_lower_card (i : Fin 6) : Fintype.card (CenterLower i) = 4 := by
  fin_cases i <;> decide
lemma center_upper_card (i : Fin 6) : Fintype.card (Upper (center i)) = 4 := by
  fin_cases i <;> decide

#print axioms cycle_irred
#print axioms cycle_card
#print axioms cycle_interval_product
#print axioms center_lower_card
#print axioms center_upper_card
end KnillDensity
end
