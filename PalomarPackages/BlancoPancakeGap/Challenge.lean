module
public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section
namespace Pancake
open scoped BigOperators

/-- Zero-based endpoint k identifies the prefix of length k+1. -/
def reverseAt {n : ℕ} (k p : Fin n) : Fin n :=
  ⟨if p.val ≤ k.val then k.val - p.val else p.val,
    iteInduction (motive := fun z:ℕ => z<n)
      (fun _ => Nat.lt_of_le_of_lt (Nat.sub_le k.val p.val) k.isLt)
      (fun _ => p.isLt)⟩

@[simp] theorem reverseAt_val_le {n} (k p : Fin n) (h : p.val ≤ k.val) :
    (reverseAt k p).val = k.val - p.val := ite_eq_left h

@[simp] theorem reverseAt_val_gt {n} (k p : Fin n) (h : k.val < p.val) :
    (reverseAt k p).val = p.val := ite_eq_right (Nat.not_le.mpr h)

@[simp] theorem reverseAt_touched {n} (k p : Fin n) :
    (reverseAt k p).val ≤ k.val ↔ p.val ≤ k.val := by
  by_cases h : p.val ≤ k.val
  · rw [reverseAt_val_le k p h]
    omega
  · rw [reverseAt_val_gt k p (Nat.lt_of_not_ge h)]

@[simp] theorem reverseAt_involutive {n} (k : Fin n) : Function.Involutive (reverseAt k) :=
  fun p => Decidable.byCases
    (fun h : p.val ≤ k.val =>
      let he := reverseAt_val_le k p h
      let hl : (reverseAt k p).val ≤ k.val := he.symm ▸ Nat.sub_le k.val p.val
      Fin.ext ((reverseAt_val_le k (reverseAt k p) hl).trans
        ((congrArg (fun t => k.val - t) he).trans (Nat.sub_sub_self h))))
    (fun h : ¬ p.val ≤ k.val =>
      let hp := Nat.lt_of_not_ge h
      let he := reverseAt_val_gt k p hp
      let hl : k.val < (reverseAt k p).val := he.symm ▸ hp
      Fin.ext ((reverseAt_val_gt k (reverseAt k p) hl).trans he))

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

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [modelNZ : NeZero m]

def SchreierState (m n : ℕ) := Fin n × ZMod m

def schreierFlip (k : Fin n) (e : ZMod m) (s : SchreierState m n) : SchreierState m n :=
  (reverseAt k s.1, s.2 + if s.1.val ≤ k.val then e else 0)

def deckInner (f g : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, conj (f ⟨p,c⟩) * g ⟨p,c⟩

def deckNorm (f : Deck m n → ℂ) : ℝ := (deckInner f f).re

def deckMean (f : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, f ⟨p,c⟩

def schreierNorm (f:SchreierState m n→ℂ) : ℝ :=
  ∑ s:Fin n×ZMod m,Complex.normSq (f s)

def schreierMean (f:SchreierState m n→ℂ) : ℂ :=
  ∑ s:Fin n×ZMod m,f s

def sourceColors (m:ℕ):Finset (ZMod m):={1,-1}

def sourceFullLap (f:Deck m n→ℂ) (g:Deck m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (g.flip k e))

def sourceSchreierLap (f:SchreierState m n→ℂ) (g:SchreierState m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (schreierFlip k e g))

def sourceDeckEnergy (f:Deck m n→ℂ):ℝ:=(deckInner f (sourceFullLap f)).re

def sourceSchEnergy (f:SchreierState m n→ℂ):ℝ:=
  (∑s:Fin n×ZMod m,conj (f s)*sourceSchreierLap f s).re

def sourceFullRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:Deck m n→ℂ,deckMean f=0∧0<deckNorm f∧sourceDeckEnergy f/deckNorm f=t}

def sourceSchRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧sourceSchEnergy f/schreierNorm f=t}

/-- Blanco, arXiv:2608.15398v2, Conjecture 5.1, in the actual unnormalized generator convention. -/
theorem blanco_conjecture_5_1 (m n:ℕ) [modelNZ : NeZero m] (hm:2≤m) (hn:2≤n) :
    sInf (sourceFullRayleigh m n)=sInf (sourceSchRayleigh m n) ↔
      (m≤5∨(m=6∧7≤n)) := by
  sorry

end
end Pancake
