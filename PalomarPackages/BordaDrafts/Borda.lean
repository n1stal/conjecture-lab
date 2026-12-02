module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Borda
open Finset
/-- Each good is identified with the zero-based time of its allocation.
The bundles are the fibres of an arbitrary word of length m on n letters. -/
structure Draft (n m : Nat) where
  bundle : Fin n → Finset Nat
  disjoint : ∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)
  cover : univ.biUnion bundle = range m

namespace Draft
variable {n m : Nat} (D : Draft n m)

theorem turn_lt {i : Fin n} {t : Nat} (ht : t ∈ D.bundle i) : t < m := by
  apply mem_range.mp
  rw [← D.cover]
  exact mem_biUnion.mpr ⟨i, mem_univ _, ht⟩

/-- Smaller keys are preferred. On the finite set of turns every strict order
is represented by an injective key. Counting the weak lower contour gives
exactly the positive Borda scale m,m−1,...,1. -/
def score (m : Nat) (key : Nat → Nat) (p : Nat) : Nat :=
  ((range m).filter fun t => key p ≤ key t).card

def Admissible (i : Fin n) (key : Nat → Nat) : Prop :=
  Set.InjOn key (range m : Finset Nat) ∧
  ∀ p ∈ D.bundle i, ∀ t < m, p < t → key p < key t

/-- This is the admissible-ranking characterization of universality:
in chronological good labels, an observer's sincere own picks outrank every
later good; conversely chronological preferences of all other agents realize
any profile of this form. EFX is required after removal of every target good. -/
def Universal : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ key, D.Admissible i key →
  ∀ x ∈ D.bundle j,
    ∑ t ∈ (D.bundle j).erase x, score m key t ≤ ∑ t ∈ D.bundle i, score m key t

theorem score_le (key : Nat → Nat) (p : Nat) : score m key p ≤ m := by
  simpa only [score, card_range] using card_filter_le (range m) (fun t => key p ≤ key t)

theorem score_pos {p : Nat} (hp : p < m) (key : Nat → Nat) : 0 < score m key p := by
  apply card_pos.mpr
  exact ⟨p, mem_filter.mpr ⟨mem_range.mpr hp, le_rfl⟩⟩

theorem score_floor {i : Fin n} {key : Nat → Nat} (h : D.Admissible i key)
    {p : Nat} (hp : p ∈ D.bundle i) : m - p ≤ score m key p := by
  rw [← Nat.card_Ico p m]
  apply card_le_card
  intro t ht
  obtain ⟨hpt,htm⟩ := mem_Ico.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr htm, ?_⟩
  rcases hpt.eq_or_lt with rfl | hpt; exact le_rfl
  exact (h.2 p hp t htm hpt).le

theorem admissible_id (i : Fin n) : D.Admissible i id :=
  ⟨Function.injective_id.injOn, fun _ _ _ _ h => h⟩

theorem score_chrono (p : Nat) : score m id p = m - p := by
  rw [← Nat.card_Ico p m]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_range, id_eq, mem_Ico]
  exact and_comm

def front (m : Nat) (S : Finset Nat) (p : Nat) : Nat :=
  if p ∈ S then p else m+p

theorem front_inj (S : Finset Nat) : Set.InjOn (front m S) (range m : Finset Nat) := by
  intro p hp q hq he
  have hp' := mem_range.mp hp; have hq' := mem_range.mp hq
  unfold front at he
  split at he <;> split at he <;> omega

theorem front_admiss (S : Finset Nat) (i : Fin n)
    (h : ∀ p ∈ D.bundle i, ∀ t ∈ S, p < t → p ∈ S) :
    D.Admissible i (front m S) := by
  refine ⟨front_inj S, ?_⟩
  intro p hp t ht hpt
  have hpm := D.turn_lt hp
  unfold front
  by_cases a : p ∈ S <;> by_cases b : t ∈ S <;> simp only [a,b,ite_true,ite_false] <;> try omega
  exact False.elim (a (h p hp t b hpt))

theorem front_single_top {g : Nat} (hg : g < m) :
    score m (front m {g}) g = m := by
  change ((range m).filter _).card = m
  conv_rhs => rw [← card_range m]
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_range, front, mem_singleton, ite_true]
  by_cases h : t = g <;> simp only [h, ite_true, ite_false] <;> omega

theorem front_single_after {g p : Nat} (hgp : g < p) (_hp : p < m) :
    score m (front m {g}) p = m-p := by
  rw [← Nat.card_Ico p m]
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_range, front, mem_singleton, ne_of_gt hgp, ite_false, mem_Ico]
  by_cases h : t = g <;> simp only [h,ite_true,ite_false] <;> omega

theorem empty_forbids_pair (hu : D.Universal) {i j : Fin n}
    (hi : D.bundle i = ∅) (hj : 2 ≤ (D.bundle j).card) : False := by
  have hij : i ≠ j := by rintro rfl; simp [hi] at hj
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hj
  have H := hu i j hij id (D.admissible_id i) b hb
  simp only [hi,sum_empty] at H
  have ha' : a ∈ (D.bundle j).erase b := mem_erase.mpr ⟨hab,ha⟩
  have h' := single_le_sum (f := score m id) (fun t _ => Nat.zero_le _) ha'
  have := score_pos (D.turn_lt ha) id
  omega

/-- If a two-good rival started before my first pick, my chronological
bundle must be worth at least m. -/
theorem late_start_floor (hu : D.Universal) {i j : Fin n}
    (hij : i ≠ j) {g : Nat} (hg : g ∈ D.bundle j)
    (hj : 2 ≤ (D.bundle j).card) (hl : ∀ p ∈ D.bundle i, g < p) :
    m ≤ ∑ p ∈ D.bundle i, (m-p) := by
  let k := front m {g}
  have had : D.Admissible i k := D.front_admiss {g} i (by
    intro p hp t ht hpt
    have := hl p hp
    simp only [mem_singleton] at ht
    omega)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hj
  have hx : ∃ x ∈ D.bundle j, g ≠ x := by
    by_cases h : g = a; exact ⟨b,hb,h ▸ hab⟩
    exact ⟨a,ha,h⟩
  obtain ⟨x,hx,hgx⟩ := hx
  have H := hu i j hij k had x hx
  have H' := single_le_sum (f := score m k) (fun t _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hgx,hg⟩)
  have he : score m k g = m := front_single_top (D.turn_lt hg)
  have he' : (∑ p ∈ D.bundle i, score m k p) = ∑ p ∈ D.bundle i, (m-p) :=
    sum_congr rfl fun p hp => front_single_after (hl p hp) (D.turn_lt hp)
  omega

end Draft

end Borda
