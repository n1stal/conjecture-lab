module

public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Pancake
open scoped BigOperators

/-- Zero-based endpoint k identifies the prefix of length k+1. -/
def reverseAt {n : ℕ} (k p : Fin n) : Fin n :=
  ⟨if p.val ≤ k.val then k.val - p.val else p.val, by
    split
    · have := k.isLt
      omega
    · exact p.isLt⟩

@[simp] theorem reverseAt_val_le {n} (k p : Fin n) (h : p.val ≤ k.val) :
    (reverseAt k p).val = k.val - p.val := by simp [reverseAt,h]

@[simp] theorem reverseAt_val_gt {n} (k p : Fin n) (h : k.val < p.val) :
    (reverseAt k p).val = p.val := by simp [reverseAt, Nat.not_le.mpr h]

@[simp] theorem reverseAt_touched {n} (k p : Fin n) :
    (reverseAt k p).val ≤ k.val ↔ p.val ≤ k.val := by
  by_cases h : p.val ≤ k.val
  · rw [reverseAt_val_le k p h]
    omega
  · rw [reverseAt_val_gt k p (Nat.lt_of_not_ge h)]

@[simp] theorem reverseAt_involutive {n} (k : Fin n) : Function.Involutive (reverseAt k) := by
  intro p
  apply Fin.ext
  by_cases h : p.val ≤ k.val
  · rw [reverseAt_val_le k (reverseAt k p) ((reverseAt_touched k p).mpr h), reverseAt_val_le k p h]
    omega
  · have hp : k.val < p.val := Nat.lt_of_not_ge h
    have hq : k.val < (reverseAt k p).val := by
      rw [reverseAt_val_gt k p hp]
      exact hp
    rw [reverseAt_val_gt k _ hq, reverseAt_val_gt k p hp]

def reversePerm {n} (k : Fin n) : Equiv.Perm (Fin n) :=
  (reverseAt_involutive k).toPerm _

/-- A color is attached to each fixed label; pos sends labels to positions. -/
@[ext] structure Deck (m n : ℕ) where
  pos : Equiv.Perm (Fin n)
  color : Fin n → ZMod m

def Deck.flip {m n} (k : Fin n) (e : ZMod m) (g : Deck m n) : Deck m n where
  pos := g.pos.trans (reversePerm k)
  color i := g.color i + if (g.pos i).val ≤ k.val then e else 0

@[simp] theorem reversePerm_apply {n} (k p : Fin n) : reversePerm k p = reverseAt k p := rfl

@[simp] theorem Deck.flip_pos {m n} (k : Fin n) (e : ZMod m) (g : Deck m n) (i : Fin n) :
    (g.flip k e).pos i = reverseAt k (g.pos i) := rfl

@[simp] theorem Deck.flip_color {m n} (k : Fin n) (e : ZMod m) (g : Deck m n) (i : Fin n) :
    (g.flip k e).color i = g.color i + if (g.pos i).val ≤ k.val then e else 0 := rfl

@[simp] theorem Deck.flip_flip_neg {m n} (k : Fin n) (e : ZMod m) (g : Deck m n) :
    (g.flip k e).flip k (-e) = g := by
  apply Deck.ext
  · ext i
    simp only [Deck.flip_pos]
    exact congrArg Fin.val (reverseAt_involutive k (g.pos i))
  · funext i
    simp only [Deck.flip_color, Deck.flip_pos, reverseAt_touched]
    by_cases h : (g.pos i).val ≤ k.val <;> simp [h]

end Pancake
