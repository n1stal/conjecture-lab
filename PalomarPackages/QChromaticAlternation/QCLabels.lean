module
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V W C : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

def merge (f : V → W) (a b : V) : V → W :=
  fun v => if f v = f b then f a else f v

def Coarser {W' : Type*} (f : V → W) (g : V → W') : Prop :=
  ∀ x y, f x = f y → g x = g y

def SameClasses {W' : Type*} (f : V → W) (g : V → W') : Prop :=
  ∀ x y, f x = f y ↔ g x = g y

theorem coarser_merge (f : V → W) (a b : V) : Coarser f (merge f a b) := by
  intro x y h
  simp [merge, h]

@[simp] theorem merge_ab (f : V → W) (a b : V) : merge f a b a = merge f a b b := by
  simp [merge]

theorem coarser_merge_iff (f : V → W) (a b : V) (g : V → C) :
    Coarser (merge f a b) g ↔ Coarser f g ∧ g a = g b := by
  constructor
  · intro h
    refine ⟨fun x y hxy => h x y (coarser_merge f a b x y hxy), h a b (merge_ab f a b)⟩
  · rintro ⟨h,hg⟩ x y hxy
    unfold merge at hxy
    split at hxy <;> split at hxy
    · exact (h x b (by assumption)).trans (h y b (by assumption)).symm
    · exact (h x b (by assumption)).trans (hg.symm.trans (h a y hxy))
    · exact (h x a hxy).trans (hg.trans (h b y (by symm; assumption)))
    · exact h x y hxy

def foldMerge (f : V → W) : List (V × V) → V → W
  | [] => f
  | (a,b)::es => foldMerge (merge f a b) es

def Compatible (es : List (V × V)) (g : V → C) : Prop :=
  ∀ e ∈ es, g e.1 = g e.2

theorem foldMerge_spec (f : V → W) (es : List (V × V)) (g : V → C) :
    Coarser (foldMerge f es) g ↔ Coarser f g ∧ Compatible es g := by
  induction es generalizing f with
  | nil => simp [foldMerge, Compatible]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [foldMerge, ih, coarser_merge_iff]
    simp only [Compatible, List.mem_cons, forall_eq_or_imp, and_assoc]

def parts (f : V → W) : Finset W := univ.image f

def fiber (f : V → W) (w : W) : Finset V := univ.filter (fun v => f v = w)

@[simp] theorem mem_parts (f : V → W) (w : W) : w ∈ parts f ↔ ∃ v, f v = w := by
  simp [parts]

@[simp] theorem mem_fiber (f : V → W) (w : W) (v : V) : v ∈ fiber f w ↔ f v = w := by
  simp [fiber]

theorem card_fiber_pos (f : V → W) (w : W) (h : w ∈ parts f) : 0 < (fiber f w).card := by
  obtain ⟨v,hv⟩ := (mem_parts f w).mp h
  exact card_pos.mpr ⟨v,(mem_fiber f w v).mpr hv⟩

theorem parts_merge (f : V → W) (a b : V) (h : f a ≠ f b) :
    parts (merge f a b) = (parts f).erase (f b) := by
  ext w
  simp only [mem_parts, mem_erase]
  constructor
  · rintro ⟨v,hv⟩
    unfold merge at hv
    split at hv
    · subst w; exact ⟨h, ⟨a,rfl⟩⟩
    · subst w; exact ⟨by assumption, ⟨v,rfl⟩⟩
  · rintro ⟨hw, hmem⟩
    obtain ⟨v,hv⟩ := hmem
    refine ⟨v,?_⟩
    simp [merge,hv,hw]

theorem parts_card_merge (f : V → W) (a b : V) (h : f a ≠ f b) :
    (parts (merge f a b)).card + 1 = (parts f).card := by
  rw [parts_merge f a b h, card_erase_add_one ((mem_parts f (f b)).mpr ⟨b,rfl⟩)]

theorem coarser_refl (f : V → W) : Coarser f f := by intro x y h; exact h

theorem coarser_trans {W' W'' : Type*} (f : V → W) (g : V → W') (h : V → W'')
    (hfg : Coarser f g) (hgh : Coarser g h) : Coarser f h := by
  intro x y he
  exact hgh x y (hfg x y he)

theorem foldMerge_coarser (f : V → W) (es : List (V × V)) :
    Coarser f (foldMerge f es) := ((foldMerge_spec f es _).mp (coarser_refl _)).1

theorem foldMerge_compatible (f : V → W) (es : List (V × V)) :
    Compatible es (foldMerge f es) := ((foldMerge_spec f es _).mp (coarser_refl _)).2

theorem foldMerge_id_spec (es : List (V × V)) (g : V → C) :
    Coarser (foldMerge (id : V → V) es) g ↔ Compatible es g := by
  rw [foldMerge_spec]
  exact and_iff_right (by intro x y h; simpa using congrArg g h)
end QC
