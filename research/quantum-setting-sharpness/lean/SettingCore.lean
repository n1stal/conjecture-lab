module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SettingSharp
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {I J A : Type}

/-- Change only one output of a deterministic word. -/
def patch {D C : Type} (f : D → C) (i : D) (a : C) : D → C := by
  classical exact fun j => if j = i then a else f j

@[simp] theorem patch_same {D C : Type} (f : D → C) (i : D) (a : C) :
    patch f i a i = a := by classical simp [patch]

theorem patch_ne {D C : Type} (f : D → C) (a : C) {i j : D} (h : j ≠ i) :
    patch f i a j = f j := by classical simp [patch,h]

theorem sum_patch {D C : Type} [Fintype D] (f : D → C) (i : D) (a : C)
    (u : D → C → ℝ) :
    (∑ j, u j (patch f i a j)) = (∑ j, u j (f j)) + u i a - u i (f i) := by
  classical
  have h : (∑ j ∈ Finset.univ.erase i, u j (patch f i a j)) =
      ∑ j ∈ Finset.univ.erase i, u j (f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [patch_ne _ _ (Finset.mem_erase.mp hj).1]
  have p := Finset.sum_erase_add Finset.univ (fun j => u j (patch f i a j)) (Finset.mem_univ i)
  have q := Finset.sum_erase_add Finset.univ (fun j => u j (f j)) (Finset.mem_univ i)
  rw [h,patch_same] at p
  linarith

def bit (b : Bool) : ℝ := if b then 1 else 0
@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

structure AddForm (I A : Type) where
  c : ℝ
  u : I → A → ℝ

def AddForm.eval [Fintype I] (F : AddForm I A) (a : I → A) : ℝ :=
  F.c + ∑ x, F.u x (a x)

def AddForm.neg (F : AddForm I A) : AddForm I A :=
  ⟨-F.c,fun x a => -F.u x a⟩

theorem AddForm.neg_eval [Fintype I] (F : AddForm I A) (a : I → A) :
    F.neg.eval a = -F.eval a := by
  simp [AddForm.neg,AddForm.eval]
  ring

theorem AddForm.eval_patch [Fintype I] (F : AddForm I A) (a : I → A) (x : I) (c : A) :
    F.eval (patch a x c) = F.eval a + F.u x c - F.u x (a x) := by
  simp only [AddForm.eval]
  rw [sum_patch]
  ring

structure BellForm (I J A : Type) where
  h : AddForm I A
  ell : J → AddForm I A

abbrev Word (I J A : Type) := (I → A) × (J → Bool)

def BellForm.detScore [Fintype I] [Fintype J] (F : BellForm I J A) (s : Word I J A) : ℝ :=
  F.h.eval s.1 + ∑ y, bit (s.2 y) * (F.ell y).eval s.1

def BellForm.minPart [Fintype I] (F : BellForm I J A) (y : J) (a : I → A) : ℝ :=
  min 0 ((F.ell y).eval a)

def BellForm.minWord [Fintype I] (F : BellForm I J A) (a : I → A) : J → Bool := by
  classical exact fun y => decide ((F.ell y).eval a < 0)

theorem BellForm.minWord_eval [Fintype I] (F : BellForm I J A) (a : I → A) (y : J) :
    bit (F.minWord a y) * (F.ell y).eval a = F.minPart y a := by
  classical
  by_cases h : (F.ell y).eval a < 0
  · simp [BellForm.minWord,BellForm.minPart,h,min_eq_right h.le]
  · simp [BellForm.minWord,BellForm.minPart,h,min_eq_left (le_of_not_gt h)]

theorem BellForm.detScore_patch [Fintype I] [Fintype J] (F : BellForm I J A)
    (a : I → A) (b : J → Bool) (y : J) (d : Bool) :
    F.detScore (a, patch b y d) =
      F.detScore (a,b) + (bit d - bit (b y)) * (F.ell y).eval a := by
  simp only [BellForm.detScore]
  rw [sum_patch b y d (fun j v => bit v * (F.ell j).eval a)]
  ring

/-- The two exact construction properties and indispensable setting slopes.
No polyhedral or quantum assumption is part of this finite algebraic record. -/
structure NormalLaws [Fintype I] [Fintype J] (F : BellForm I J A) : Prop where
  cancel : ∀ a : I → A, F.h.eval a = -∑ y, F.minPart y a
  tie : ∀ (y : J) (H : AddForm I A),
    (∀ a : I → A, (F.ell y).eval a = 0 → H.eval a = 0) →
    ∃ k : ℝ, ∀ a : I → A, H.eval a = k * (F.ell y).eval a
  same : ∀ (k : J → ℝ) (H : AddForm I A),
    (∀ a : I → A, H.eval a = ∑ y, k y * F.minPart y a) →
    ∀ y z : J, k y = k z
  nz : ∀ y : J, ∃ a : I → A, (F.ell y).eval a ≠ 0

variable [Fintype I] [Fintype J]

theorem valid (F : BellForm I J A) (N : NormalLaws F) (s : Word I J A) :
    0 ≤ F.detScore s := by
  have h : (∑ y, F.minPart y s.1) ≤
      ∑ y, bit (s.2 y) * (F.ell y).eval s.1 := by
    apply Finset.sum_le_sum
    intro y _
    cases h : s.2 y <;>simp [BellForm.minPart,h,min_le_left,min_le_right]
  rw [BellForm.detScore,N.cancel]
  linarith

theorem tight_min (F : BellForm I J A) (N : NormalLaws F) (a : I → A) :
    F.detScore (a,F.minWord a) = 0 := by
  simp only [BellForm.detScore,N.cancel,BellForm.minWord_eval]
  ring

theorem tight_tie (F : BellForm I J A) (N : NormalLaws F) (a : I → A) (y : J)
    (h : (F.ell y).eval a = 0) (d : Bool) :
    F.detScore (a,patch (F.minWord a) y d) = 0 := by
  rw [BellForm.detScore_patch,tight_min _ N,h,mul_zero,add_zero]

/-- Exact full-word normal criterion: any Bell expression that vanishes on
every tight deterministic word is a common multiple on ALL words. -/
theorem normal (F H : BellForm I J A) (N : NormalLaws F) (y0 : J)
    (hH : ∀ s : Word I J A, F.detScore s = 0 → H.detScore s = 0) :
    ∃ k : ℝ, ∀ s : Word I J A, H.detScore s = k * F.detScore s := by
  classical
  have hz (y : J) (a : I → A) (h : (F.ell y).eval a = 0) :
      (H.ell y).eval a = 0 := by
    have p := hH _ (tight_tie F N a y h true)
    have q := hH _ (tight_tie F N a y h false)
    rw [BellForm.detScore_patch,bit_true] at p
    rw [BellForm.detScore_patch,bit_false] at q
    linarith
  choose k hk using fun y => N.tie y (H.ell y) (hz y)
  have hm (a : I → A) : H.h.eval a = -∑ y, k y * F.minPart y a := by
    have p := hH _ (tight_min F N a)
    simp only [BellForm.detScore,hk] at p
    have e : (∑ y, bit (F.minWord a y) * (k y * (F.ell y).eval a)) =
        ∑ y, k y * F.minPart y a := by
      apply Finset.sum_congr rfl
      intro y _
      rw [←F.minWord_eval a y]
      ring
    rw [e] at p
    linarith
  have hsame : ∀ y : J, k y = k y0 := fun y => N.same k H.h.neg
    (fun a => by rw [AddForm.neg_eval,hm];ring) y y0
  refine ⟨k y0,?_⟩
  intro s
  have he : H.h.eval s.1 = k y0 * F.h.eval s.1 := by
    rw [hm,N.cancel]
    simp_rw [hsame,←Finset.mul_sum]
    ring
  change H.h.eval s.1 + (∑ y, bit (s.2 y) * (H.ell y).eval s.1) =
    k y0 * (F.h.eval s.1 + ∑ y, bit (s.2 y) * (F.ell y).eval s.1)
  rw [he]
  have e : (∑ y, bit (s.2 y) * (H.ell y).eval s.1) =
      k y0 * ∑ y, bit (s.2 y) * (F.ell y).eval s.1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [hk,hsame]
    ring
  rw [e]
  ring

/-- Two tight words and a common tied Bob setting with a genuine changing
single-setting Alice coefficient. -/
structure DoubleTie (F : BellForm I J A) where
  s : Word I J A
  t : Word I J A
  x : I
  y : J
  sTight : F.detScore s = 0
  tTight : F.detScore t = 0
  sBit : s.2 y = false
  tBit : t.2 y = true
  sTie : (F.ell y).eval s.1 = 0
  tTie : (F.ell y).eval t.1 = 0
  different : (F.ell y).u x (s.1 x) ≠ (F.ell y).u x (t.1 x)

/-- A raw double-tie on two Alice words extends to two tight full words by
independently minimizing all other Bob bits. -/
def buildDoubleTie (F : BellForm I J A) (N : NormalLaws F)
    (a a' : I → A) (x : I) (y : J)
    (h : (F.ell y).eval a = 0) (h' : (F.ell y).eval a' = 0)
    (hd : (F.ell y).u x (a x) ≠ (F.ell y).u x (a' x)) : DoubleTie F where
  s := (a, patch (F.minWord a) y false)
  t := (a',patch (F.minWord a') y true)
  x := x
  y := y
  sTight := tight_tie F N a y h false
  tTight := tight_tie F N a' y h' true
  sBit := patch_same _ _ _
  tBit := patch_same _ _ _
  sTie := h
  tTie := h'
  different := hd
end
end SettingSharp
