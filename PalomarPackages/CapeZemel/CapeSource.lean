module
public import CapeWeight
public import Mathlib.Tactic.Ring

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv

/-- The source isobaric divided-difference operator on pair monomials all
of whose exponents are at most two. The nine possibilities follow by
expanding (x_i f - x_j s_i f)/(x_i-x_j). -/
def replaceTwo {n : ℕ} (η : Fin n → ℕ) (i j : Fin n)
    (a b : ℕ) : Fin n → ℕ :=
  Function.update (Function.update η i a) j b

def demazureStep {n : ℕ} (i j : Fin n) (f : (Fin n → ℕ) → ℤ)
    (η : Fin n → ℕ) : ℤ :=
  match η i, η j with
  | 0, 0 => f η
  | 0, 1 | 1, 0 => f (replaceTwo η i j 1 0)
  | 0, 2 | 2, 0 => f (replaceTwo η i j 2 0)
  | 1, 1 => f η + f (replaceTwo η i j 2 0) - f (replaceTwo η i j 0 2)
  | 1, 2 | 2, 1 => f (replaceTwo η i j 2 1)
  | 2, 2 => f η
  | _, _ => 0

def highestContent {n : ℕ} (k l : ℕ) : Fin n → ℕ :=
  fun i => (if i.val < k then 1 else 0) + (if i.val < l then 1 else 0)

def demazureCoefficient {n : ℕ} (word : List (Fin n × Fin n)) (k l : ℕ) :
    (Fin n → ℕ) → ℤ :=
  word.foldr (fun ij f => demazureStep ij.1 ij.2 f)
    (fun η => if η = highestContent k l then 1 else 0)

def wordPermutation {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | (i,j) :: xs => (wordPermutation xs).trans (Equiv.swap i j)

def inversionCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

def ReducedWord {n : ℕ} (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n)) : Prop :=
  wordPermutation word = w ∧ word.length = inversionCount w ∧
    ∀ ij ∈ word, ij.2.val = ij.1.val + 1

/-- The quadratic coefficient in the Cape–Zemel numerator, as the
presentation count minus the corresponding Demazure weight multiplicity.
The coefficient extraction is justified by their Theorem 3.9 and
Proposition 3.10. -/
def sourceMultiplicity {n : ℕ} (w : Equiv.Perm (Fin n))
    (word : List (Fin n × Fin n)) (k l : ℕ) (η : Fin n → ℕ) : ℤ :=
  ((allowedWeight w k l η).card : ℤ) - demazureCoefficient word k l η

end
end CapeZemel
