module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

namespace SuperStandardIncidence
abbrev Word (n : ℕ) := Fin n → Bool

def GameWin : (n : ℕ) → (Word n → Prop) → Word n → Prop
  | 0, F, a => F a
  | n+1, F, a =>
    if a 0 then
      GameWin n (fun x => F (Fin.cons false x)) (Fin.tail a) ∧
      GameWin n (fun x => F (Fin.cons true x)) (Fin.tail a)
    else
      GameWin n (fun x => F (Fin.cons false x)) (Fin.tail a) ∨
      GameWin n (fun x => F (Fin.cons true x)) (Fin.tail a)

def prefixCount {n : ℕ} (a : Word n) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < t ∧ a i = true).card

def weight {n : ℕ} (a : Word n) : ℕ := prefixCount a n

def Standard {n : ℕ} (a : Word n) : Prop :=
  ∀ t ≤ n, 2 * prefixCount a t ≤ t

def SuperStandard {n : ℕ} (a : Word n) : Prop :=
  Standard a ∧ ∀ t ≤ n, 2 * (weight a - prefixCount a t) ≤ n - t

def StdFamily (n k : ℕ) (a : Word n) : Prop :=
  weight a = k ∧ Standard a

def RowFamily (n k : ℕ) (a : Word n) : Prop :=
  weight a ≤ k ∧ SuperStandard a

def evalEntry {n : ℕ} (a b : Word n) : ℤ :=
  if ∀ i, a i = true → b i = true then 1 else 0

end SuperStandardIncidence
