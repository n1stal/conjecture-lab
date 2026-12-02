module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
@[expose] public section
namespace DowlingExtensions
open Finset
abbrev Vec (n : ℕ) := Fin n → ZMod 3
def supp {n : ℕ} (x : Vec n) : Finset (Fin n) := univ.filter (fun i => x i ≠ 0)
def Closed {n : ℕ} (B : Set (Vec n)) : Prop :=
  0 ∉ B ∧
  (∀ x ∈ B, -x ∈ B) ∧
  (∀ x ∈ B, ∀ y ∈ B, Disjoint (supp x) (supp y) → x+y ∈ B) ∧
  (∀ x ∈ B, ∀ y ∈ B, supp x = supp y → x ≠ y → x ≠ -y → x+y ∈ B)
def Atom {n : ℕ} (B : Set (Vec n)) (x : Vec n) : Prop :=
  x ∈ B ∧ ¬ ∃ a ∈ B, ∃ b ∈ B, Disjoint (supp a) (supp b) ∧ x=a+b
def Full {n : ℕ} (B : Set (Vec n)) : Set (Vec n) := {x | x∈B ∧ supp x=univ}
def Derived {n : ℕ} (B : Set (Vec n)) : Set (Vec n) :=
  Full B ∪ {z | ∃ x∈Full B, ∃ y∈Full B, x≠y ∧ x≠-y ∧ z=x+y}
def FreeAtom {n : ℕ} (B : Set (Vec n)) (x : Vec n) : Prop :=
  Atom B x ∧ x∉Derived B
@[simp] theorem mem_supp {n} (x : Vec n) (i : Fin n) : i∈supp x ↔ x i≠0 := by simp [supp]
theorem supp_neg {n} (x : Vec n) : supp (-x)=supp x := by ext i; simp
theorem supp_empty_iff {n} (x : Vec n) : supp x=∅ ↔ x=0 := by
  constructor
  · intro h; funext i; by_contra hn
    have : i∈supp x := (mem_supp x i).2 hn
    rw [h] at this
    simp at this
  · rintro rfl; simp [supp]
theorem supp_add_disjoint {n} (x y : Vec n) (h : Disjoint (supp x) (supp y)) :
    supp (x+y)=supp x∪supp y := by
  ext i
  by_cases hx : x i=0
  · simp [hx]
  · have hy : y i=0 := by
      by_contra hny
      exact (Finset.disjoint_left.mp h) ((mem_supp x i).2 hx) ((mem_supp y i).2 hny)
    simp [hy,hx]
theorem supp_sumdiff_disjoint {n} {x y : Vec n} (h : supp x=supp y) :
    Disjoint (supp (x+y)) (supp (x-y)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [mem_supp] at hi hj
  have hi' : x i ≠ 0 ↔ y i ≠ 0 := by rw [← mem_supp, ← mem_supp,h]
  change x i+y i≠0 at hi
  change x i-y i≠0 at hj
  have hscl : ∀ a b : ZMod 3, (a≠0 ↔ b≠0) → ¬ (a+b≠0 ∧ a-b≠0) := by decide
  exact hscl _ _ hi' ⟨hi,hj⟩
theorem atom_unique {n} {B : Set (Vec n)} (h : Closed B) {x y : Vec n}
    (hx : Atom B x) (hy : y∈B) (hs : supp x=supp y) : x=y ∨ x=-y := by
  by_contra hn
  push Not at hn
  have ha : x+y∈B := h.2.2.2 x hx.1 y hy hs hn.1 hn.2
  have hb : x-y∈B := by
    rw [sub_eq_add_neg]
    apply h.2.2.2 x hx.1 (-y) (h.2.1 y hy)
    · rw [supp_neg,hs]
    · exact hn.2
    · simpa using hn.1
  apply hx.2
  refine ⟨-(x+y),h.2.1 _ ha,-(x-y),h.2.1 _ hb,?_,?_⟩
  · rw [supp_neg,supp_neg]
    exact supp_sumdiff_disjoint hs
  · funext i
    change x i=-(x i+y i)+ -(x i-y i)
    exact (show ∀ a b:ZMod 3, a=-(a+b)+ -(a-b) by decide) _ _
theorem derived_subset {n} {B : Set (Vec n)} (h : Closed B) : Derived B ⊆ B := by
  intro x hx
  rcases hx with hx|⟨a,ha,b,hb,hab,han,rfl⟩
  · exact hx.1
  · exact h.2.2.2 a ha.1 b hb.1 (ha.2.trans hb.2.symm) hab han
theorem complementary_derived {n} {B : Set (Vec n)} (h : Closed B) {x y : Vec n}
    (hx : x∈B) (hy : y∈B) (hs : supp x = (supp y)ᶜ) : x∈Derived B := by
  have hd : Disjoint (supp x) (supp y) := by rw [hs]; exact disjoint_compl_left
  have hd' : Disjoint (supp x) (supp (-y)) := by rw [supp_neg]; exact hd
  have ha : x+y∈Full B := ⟨h.2.2.1 x hx y hy hd,by rw [supp_add_disjoint _ _ hd,hs]; simp⟩
  have hb : -(x-y)∈Full B := ⟨h.2.1 _ (by simpa [sub_eq_add_neg] using h.2.2.1 x hx (-y) (h.2.1 y hy) hd'),by
    rw [supp_neg,sub_eq_add_neg,supp_add_disjoint _ _ hd',supp_neg,hs]; simp⟩
  have hna : x+y ≠ x-y := by
    intro he
    have : y=0 := by
      funext i
      have hi := congrFun he i
      change x i+y i=x i-y i at hi
      exact (show ∀ u v:ZMod 3, u+v=u-v → v=0 by decide) _ _ hi
    exact h.1 (this ▸ hy)
  have hnb : x+y ≠ -(x-y) := by
    intro he
    have : x=0 := by
      funext i
      have hi := congrFun he i
      change x i+y i=-(x i-y i) at hi
      exact (show ∀ u v:ZMod 3, u+v=-(u-v) → u=0 by decide) _ _ hi
    exact h.1 (this ▸ hx)
  right
  refine ⟨-(x+y),?_, -(x-y), hb,?_,?_,?_⟩
  · exact ⟨h.2.1 _ ha.1,by rw [supp_neg,ha.2]⟩
  · intro he
    apply hna
    exact neg_injective he
  · intro he
    apply hnb
    simpa using congrArg Neg.neg he
  · funext i
    change x i=-(x i+y i)+ -(x i-y i)
    exact (show ∀ a b:ZMod 3, a=-(a+b)+ -(a-b) by decide) _ _
theorem freeAtom_unique {n} {B : Set (Vec n)} (h : Closed B) {x y : Vec n}
    (hx : FreeAtom B x) (hy : FreeAtom B y)
    (hs : supp x=supp y ∨ supp x=(supp y)ᶜ) : x=y ∨ x=-y := by
  rcases hs with hs|hs
  · exact atom_unique h hx.1 hy.1.1 hs
  · exact False.elim (hx.2 (complementary_derived h hx.1.1 hy.1.1 hs))
end DowlingExtensions
