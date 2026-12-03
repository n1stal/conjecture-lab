module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Reimer's disjoint upper cubes on the *original* finite rows. Reconstructed
from the classical up-compression proof. This source does not use a custom
axiom or import a claimed union-closed conjecture. -/
namespace FalgasRavry

open Finset
variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def UnionClosed (F : Family α) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def MapClosed (G : Family α) (v : Finset α → Finset α) : Prop :=
  ∀ X ∈ G, v X ∈ G

def rise (G : Family α) (i : α) (X : Finset α) : Finset α :=
  if insert i X ∈ G then X else insert i X

def press (G : Family α) (i : α) : Family α := G.image (rise G i)

theorem rise_contains (G : Family α) (i : α) (X : Finset α) :
    X ⊆ rise G i X := by
  unfold rise
  split
  · exact fun _ h => h
  · exact fun _ h => Finset.mem_insert_of_mem h

/-- The upper row of an old pair is always in the new image. -/
theorem upper_in_press {G : Family α} (i : α) {X : Finset α} (hX : X ∈ G) :
    insert i X ∈ press G i := by
  by_cases hs : insert i X ∈ G
  · apply Finset.mem_image.mpr
    refine ⟨insert i X, hs, ?_⟩
    simp [rise, hs]
  · exact Finset.mem_image.mpr ⟨X, hX, by simp [rise, hs]⟩

theorem retained_in_press {G : Family α} (i : α) {X : Finset α}
    (hX : X ∈ G) (h : insert i X ∈ G) : X ∈ press G i :=
  Finset.mem_image.mpr ⟨X, hX, by simp [rise, h]⟩

theorem press_up (G : Family α) (i : α) : MapClosed (press G i) (insert i) := by
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
  simpa [rise, apply_ite] using upper_in_press i hX

/-- One reusable invariant: every old row-map commuting with insertion of i
still preserves the image family.  We use this both for initial-coordinate
up-closure and for union with an ORIGINAL row. -/
theorem press_map {G : Family α} (i : α) (v : Finset α → Finset α)
    (hc : ∀ X, v (insert i X) = insert i (v X)) (hg : MapClosed G v) :
    MapClosed (press G i) v := by
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
  by_cases hs : insert i X ∈ G
  · simp only [rise, ite_eq_left hs]
    exact retained_in_press i (hg _ hX) ((hc X) ▸ hg _ hs)
  · simp only [rise, ite_eq_right hs, hc]
    exact upper_in_press i (hg _ hX)

/-- Compress the tail of the list first, tracking rather than merely counting rows. -/
def tracked (F : Family α) : List α → Finset α → Finset α
  | [], X => X
  | i :: l, X => rise (F.image (tracked F l)) i (tracked F l X)

def imageAt (F : Family α) (l : List α) : Family α := F.image (tracked F l)

@[simp] theorem imageAt_nil (F : Family α) : imageAt F [] = F := by
  ext X
  simp [imageAt, tracked]

theorem imageAt_cons (F : Family α) (i : α) (l : List α) :
    imageAt F (i :: l) = press (imageAt F l) i := by
  simp only [imageAt, press, Finset.image_image]
  rfl

theorem original_into {F : Family α} (l : List α) {A : Finset α} (hA : A ∈ F) :
    tracked F l A ∈ imageAt F l := Finset.mem_image.mpr ⟨A, hA, rfl⟩

theorem tracked_extends (F : Family α) (l : List α) (A : Finset α) :
    A ⊆ tracked F l A := by
  induction l with
  | nil => exact fun _ h => h
  | cons i l ih => exact ih.trans (rise_contains _ _ _)

theorem union_original_invariant {F : Family α} (hF : UnionClosed F)
    {B : Finset α} (hB : B ∈ F) (l : List α) :
    MapClosed (imageAt F l) (fun X => X ∪ B) := by
  induction l with
  | nil =>
    rw [imageAt_nil]
    exact fun X hX => hF X hX B hB
  | cons i l ih =>
    rw [imageAt_cons]
    exact press_map i _ (fun X => Finset.insert_union _ _ _) ih

theorem final_up_at (F : Family α) (l : List α) {i : α} (hi : i ∈ l) :
    MapClosed (imageAt F l) (insert i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [imageAt_cons]
    rcases List.mem_cons.mp hi with h | h
    · subst j
      exact press_up _ _
    · exact press_map j _ (fun X => Finset.insert_comm _ _ _) (ih h)

/-- If a rising row contains the original B, its original A already did. -/
theorem tracked_reflects {F : Family α} (hF : UnionClosed F)
    {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (l : List α)
    (h : B ⊆ tracked F l A) : B ⊆ A := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    apply ih
    let X := tracked F l A
    let G := imageAt F l
    have hx : X ∈ G := original_into l hA
    have hy : X ∪ B ∈ G := union_original_invariant hF hB l X hx
    change B ⊆ rise G i X at h
    change B ⊆ X
    by_cases hs : insert i X ∈ G
    · simpa [rise, hs] using h
    · simp only [rise, ite_eq_right hs] at h
      by_cases hiB : i ∈ B
      · have he : X ∪ B = insert i X := by
          ext q
          constructor
          · intro hq
            rcases Finset.mem_union.mp hq with t | t
            · exact Finset.mem_insert_of_mem t
            · exact h t
          · intro hq
            rcases Finset.mem_insert.mp hq with rfl | t
            · exact Finset.mem_union_right _ hiB
            · exact Finset.mem_union_left _ t
        exact (hs (he ▸ hy)).elim
      · intro q hq
        rcases Finset.mem_insert.mp (h hq) with he | hq'
        · exact (hiB (he ▸ hq)).elim
        · exact hq'

theorem tracked_injOn {F : Family α} (hF : UnionClosed F) (l : List α) :
    Set.InjOn (tracked F l) (↑F : Set (Finset α)) := by
  intro A hA B hB hab
  apply Finset.Subset.antisymm
  · apply tracked_reflects hF hB hA l
    rw [← hab]
    exact tracked_extends F l A
  · apply tracked_reflects hF hA hB l
    rw [hab]
    exact tracked_extends F l B

theorem intervals_disjoint {F : Family α} (hF : UnionClosed F)
    (l : List α) {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    Disjoint (Finset.Icc A (tracked F l A)) (Finset.Icc B (tracked F l B)) := by
  rw [Finset.disjoint_left]
  intro X hXA hXB
  obtain ⟨hAX, hXU⟩ := Finset.mem_Icc.mp hXA
  obtain ⟨hBX, hXV⟩ := Finset.mem_Icc.mp hXB
  apply hne
  exact Finset.Subset.antisymm
    (tracked_reflects hF hB hA l (hAX.trans hXV))
    (tracked_reflects hF hA hB l (hBX.trans hXU))

theorem uppercase [Fintype α] (F : Family α) :
    ∀ X ∈ imageAt F Finset.univ.toList,
      ∀ Y : Finset α, X ⊆ Y → Y ∈ imageAt F Finset.univ.toList := by
  intro X hX Y hXY
  have hh (Z : Finset α) : X ∪ Z ∈ imageAt F Finset.univ.toList := by
    induction Z using Finset.induction_on with
    | empty => simpa using hX
    | @insert i Z _ ih =>
      rw [Finset.union_insert]
      exact final_up_at F _ (by simp) _ ih
  simpa [Finset.union_eq_right.mpr hXY] using hh Y

/-- Exact count before applying a logarithm or Jensen: the disjoint cubes for
any residual R consume at most the size of the whole Boolean lattice. -/
theorem packing_count [Fintype α] {F R : Family α} (hF : UnionClosed F)
    (hR : R ⊆ F) (l : List α) :
    (∑ A ∈ R, 2 ^ ((tracked F l A).card - A.card)) ≤ 2 ^ Fintype.card α := by
  classical
  let boxes := fun A : Finset α => Finset.Icc A (tracked F l A)
  have hd : (↑R : Set (Finset α)).PairwiseDisjoint boxes := by
    intro A hA B hB hne
    exact intervals_disjoint hF l (hR hA) (hR hB) hne
  calc
    (∑ A ∈ R, 2 ^ ((tracked F l A).card - A.card)) =
        ∑ A ∈ R, (boxes A).card := by
          apply Finset.sum_congr rfl
          intro A _
          exact (Finset.card_Icc_finset (tracked_extends F l A)).symm
    _ = (R.biUnion boxes).card := (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card (Finset α) := Finset.card_le_univ _
    _ = 2 ^ Fintype.card α := Fintype.card_finset

end FalgasRavry
