module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Tactic.NormNum

/-!
# Knill's actual weak downward matching property

Emanuel Knill, *Generalized degrees and densities for families of sets*,
1991 dissertation (arXiv:math/9411220), definition in §4.1, printed p. 50,
and question in §4.2, printed p. 54.
The type counts below count genuine order-preserving maps with their exact
filter of values above a join-irreducible, not arbitrary assignments.
-/
@[expose] public section
noncomputable section

namespace KnillWeak
open scoped BigOperators Classical
universe u v
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

/-- Knill includes the bottom among the join-irreducibles; the explicit
bottom failure is proved separately. This is his inclusive convention. -/
def JoinIrred {L : Type v} [SemilatticeSup L] (a : L) : Prop :=
  ∀ b c : L, b ⊔ c = a → b = a ∨ c = a

/-- An upper order ideal, called a filter in the source. -/
def Filter {P : Type u} [PartialOrder P] (F : Finset P) : Prop :=
  ∀ ⦃x y : P⦄, x ∈ F → x ≤ y → y ∈ F

/-- The actual type class of order-preserving maps in Knill's notation
T(L^P; F; a). -/
abbrev TypedMaps (P : Type u) (L : Type v) [PartialOrder P] [PartialOrder L]
    (a : L) (F : Finset P) :=
  {f : P → L // Monotone f ∧ ∀ x : P, a ≤ f x ↔ x ∈ F}

noncomputable instance typedMapsFintype (P : Type u) (L : Type v)
    [PartialOrder P] [PartialOrder L] [Fintype P] [Fintype L]
    (a : L) (F : Finset P) : Fintype (TypedMaps P L a F) :=
  Fintype.ofFinite _

/-- Literal weak downward matching property (MP_w(P)). -/
def WeakDownward (P : Type u) (L : Type v)
    [PartialOrder P] [Lattice L] [Fintype P] [Fintype L] : Prop :=
  ∃ a : L, JoinIrred a ∧ ∀ F : Finset P, Filter F →
    Fintype.card (TypedMaps P L a Finset.univ) ≤
      Fintype.card (TypedMaps P L a F)

lemma empty_filter {P : Type u} [PartialOrder P] :
    Filter (∅ : Finset P) := by
  intro x y hx _
  exact False.elim (Finset.notMem_empty x hx)

/-- A finite poset with k pairwise incomparable lower elements and one
greatest element; every strict relation is lower-to-greatest. -/
inductive Star (k : ℕ) : Type
  | lower (i : Fin k)
  | greatest
  deriving DecidableEq

def starEquiv (k : ℕ) : Option (Fin k) ≃ Star k where
  toFun
    | none => .greatest
    | some i => .lower i
  invFun
    | .greatest => none
    | .lower i => some i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (k : ℕ) : Fintype (Star k) :=
  Fintype.ofEquiv (Option (Fin k)) (starEquiv k)

instance (k : ℕ) : PartialOrder (Star k) where
  le x y := x = y ∨ y = .greatest
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hyz with h | h
    · subst z
      exact hxy
    · exact Or.inr h
  le_antisymm x y hxy hyx := by
    rcases hxy with h | h
    · exact h
    · rcases hyx with h' | h'
      · exact h'.symm
      · exact h'.trans h.symm

@[simp] lemma star_le {k : ℕ} (x y : Star k) :
    x ≤ y ↔ x = y ∨ y = .greatest := Iff.rfl

lemma lower_le_greatest {k : ℕ} (i : Fin k) :
    Star.lower i ≤ Star.greatest := Or.inr rfl

lemma star_card (k : ℕ) : Fintype.card (Star k) = k+1 := by
  rw [← Fintype.card_congr (starEquiv k),Fintype.card_option,Fintype.card_fin]

/-- The bottom cannot satisfy the weak property; there is a constant
monotone map of full type and none of empty type. -/
lemma bottom_fails {P : Type u} {L : Type v}
    [PartialOrder P] [Lattice L] [OrderBot L] [Fintype P] [Fintype L]
    [Nonempty P] :
    Fintype.card (TypedMaps P L (⊥ : L) ∅) <
      Fintype.card (TypedMaps P L (⊥ : L) Finset.univ) := by
  classical
  have hlo : IsEmpty (TypedMaps P L (⊥ : L) ∅) := ⟨fun f => by
    obtain ⟨x⟩ := (inferInstance : Nonempty P)
    have hx := (f.property.2 x).mp (bot_le : (⊥ : L) ≤ f.val x)
    simpa using hx⟩
  have hhi : Nonempty (TypedMaps P L (⊥ : L) Finset.univ) :=
    ⟨⟨fun _ => ⊥,fun _ _ _ => le_rfl,by intro x; simp⟩⟩
  rw [Fintype.card_eq_zero_iff.mpr hlo]
  exact Fintype.card_pos_iff.mpr hhi

#print axioms bottom_fails
end KnillWeak
end
