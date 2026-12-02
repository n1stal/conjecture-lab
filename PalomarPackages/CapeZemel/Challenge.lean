module
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


open scoped BigOperators
@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv

abbrev Column (n : ℕ) := Finset (Fin n)

abbrev Pair (n : ℕ) := Sym2 (Column n)

def weight {n : ℕ} : Pair n → Fin n → ℕ :=
  Sym2.lift ⟨fun U V i => (if i ∈ U then 1 else 0) + (if i ∈ V then 1 else 0),
    by intro U V; ext i; exact add_comm _ _⟩

def shape {n : ℕ} (P : Pair n) (k l : ℕ) : Prop :=
  ∃ U V : Column n, P = s(U,V) ∧ U.card = k ∧ V.card = l

def wPrefix {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) : Column n :=
  (Finset.univ.filter (fun i => i.val < k)).map w.toEmbedding

def columnAllowed {n : ℕ} (w : Equiv.Perm (Fin n)) (U : Column n) : Prop :=
  ∀ t : Fin n, ((wPrefix w U.card).filter (fun x => x ≤ t)).card ≤
    (U.filter (fun x => x ≤ t)).card

def allowed {n : ℕ} (w : Equiv.Perm (Fin n)) (P : Pair n) : Prop :=
  ∀ U ∈ P, columnAllowed w U

def fullPairs {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) : Finset (Pair n) := by
  classical
  exact Finset.univ.filter (fun P => shape P k l ∧ weight P = η)

abbrev WeightBasis {n : ℕ} (k l : ℕ) (η : Fin n → ℕ) :=
  ↥(fullPairs k l η)

def allowedWeight {n : ℕ} (w : Equiv.Perm (Fin n)) (k l : ℕ)
    (η : Fin n → ℕ) : Finset (WeightBasis k l η) := by
  classical
  exact Finset.univ.filter (fun P => allowed w P.val)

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

theorem source_conjecture62 {n : ℕ} (w : Equiv.Perm (Fin n))
    (word : List (Fin n × Fin n)) (k l : ℕ) (hr : ReducedWord w word)
    (hkl : k ≤ l) (hl : l ≤ n) (η : Fin n → ℕ) (hη : ∀ x, η x ≤ 2)
    (i j : Fin n) (hij : i < j) (hlt : η i < η j) :
    sourceMultiplicity w word k l η ≤
      sourceMultiplicity w word k l (η ∘ Equiv.swap i j) := by
  sorry

theorem sourceMultiplicity_independent {n : ℕ} (w : Equiv.Perm (Fin n))
    (word word' : List (Fin n × Fin n)) (k l : ℕ) (hr : ReducedWord w word)
    (hr' : ReducedWord w word') (hkl : k ≤ l) (hl : l ≤ n)
    (η : Fin n → ℕ) (hη : ∀ x, η x ≤ 2) :
    sourceMultiplicity w word k l η = sourceMultiplicity w word' k l η := by
  sorry

end
end CapeZemel

namespace CapeCubic
open scoped BigOperators
abbrev Content (n : ℕ) := Fin n → ℕ
abbrev Column (n : ℕ) := Finset (Fin n)

def wPrefix (w : Equiv.Perm (Fin n)) (k : ℕ) : Column n :=
  (Finset.univ.filter (fun j : Fin n => j.val < k)).image w

def allowed (w : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Column n) :=
  (Finset.univ.powersetCard k).filter fun U =>
    ∀ t : Fin n, ((wPrefix w k).filter (· ≤ t)).card ≤ (U.filter (· ≤ t)).card

def ct (U : Column n) : Content n := fun i => if i ∈ U then 1 else 0

def pairWeight (U V : Column n) : Content n := fun i => ct U i + ct V i

def tripleWeight (U V W : Column n) : Content n := fun i => ct U i + ct V i + ct W i

def pairs (w : Equiv.Perm (Fin n)) (k l : ℕ) (η : Content n) : Finset (Column n × Column n) :=
  ((allowed w k).product (allowed w l)).filter fun UV => pairWeight UV.1 UV.2 = η

def triples (w : Equiv.Perm (Fin n)) (p k l : ℕ) (τ : Content n) :
    Finset (Column n × Column n × Column n) :=
  ((allowed w p).product ((allowed w k).product (allowed w l))).filter
    fun UVW => tripleWeight UVW.1 UVW.2.1 UVW.2.2 = τ

/-- Source B for distinct heights, by Proposition 2.11. -/
def badPair (w : Equiv.Perm (Fin n)) (k l : ℕ) (η : Content n) : Prop :=
  (pairs w k l η).Nonempty ∧ (Finset.univ.filter (fun i => η i = 2)).card < k

instance (w : Equiv.Perm (Fin n)) (k l : ℕ) (η : Content n) : Decidable (badPair w k l η) :=
  inferInstanceAs (Decidable (_ ∧ _))

def candidate (w : Equiv.Perm (Fin n)) (p k l : ℕ) (τ : Content n) : Prop :=
  ((triples w p k l τ).filter fun t => badPair w p k (pairWeight t.1 t.2.1)).Nonempty ∧
  ((triples w p k l τ).filter fun t => badPair w p l (pairWeight t.1 t.2.2)).Nonempty ∧
  ((triples w p k l τ).filter fun t => badPair w k l (pairWeight t.2.1 t.2.2)).Nonempty

instance (w : Equiv.Perm (Fin n)) (p k l : ℕ) (τ : Content n) : Decidable (candidate w p k l τ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Matrix entry of the isobaric divided difference, degree ≤ 3 in each variable. -/
def kernel (a b c d : ℕ) : ℤ :=
  if a+b ≠ c+d then 0 else
    if a ≥ b then (if b ≤ c ∧ c ≤ a then 1 else 0)
    else (if a < c ∧ c < b then -1 else 0)

def replaceTwo (η : Content n) (i j : Fin n) (a b : ℕ) : Content n :=
  Function.update (Function.update η i a) j b

def step (i j : Fin n) (f : Content n → ℤ) (η : Content n) : ℤ :=
  (List.range 4).foldl (fun acc a =>
    (List.range 4).foldl (fun acc b =>
      let z := kernel a b (η i) (η j)
      if z = 0 then acc else acc + z * f (replaceTwo η i j a b)) acc) 0

def character (word : List (Fin n × Fin n)) (highest : Content n) (η : Content n) : ℤ :=
  (word.foldr (fun ij f => step ij.1 ij.2 f) (fun η => if η = highest then 1 else 0)) η

def hw2 (k l : ℕ) : Content n := fun i => (if i.val<k then 1 else 0)+(if i.val<l then 1 else 0)
def hw3 (p k l : ℕ) : Content n := fun i => (if i.val<p then 1 else 0)+hw2 k l i

def wordPermutation {n : ℕ} (word : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  word.foldr (fun ij w => w.trans (Equiv.swap ij.1 ij.2)) (Equiv.refl _)

def inversionCount (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

def ReducedWord (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n)) : Prop :=
  wordPermutation word = w ∧ word.length = inversionCount w ∧
    ∀ ij ∈ word, ij.2.val = ij.1.val + 1

def quad (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n)) (k l : ℕ)
    (η : Content n) : ℤ :=
  (pairs w k l η).card - character word (hw2 k l) η

def subtract (τ : Content n) (U : Column n) : Content n := fun i => τ i - ct U i

def correction (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n))
    (h k l : ℕ) (τ : Content n) : ℤ :=
  ∑ U ∈ (allowed w h).filter (fun U => ∀ i : Fin n, ct U i ≤ τ i),
    quad w word k l (subtract τ U)

/-- Coefficient of the cubic numerator for strict p<k<l, by extracting
degree three from K_w = (1-P_{w,2}+P_{w,3}+...) F_w. -/
def cubic (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n))
    (p k l : ℕ) (τ : Content n) : ℤ :=
  character word (hw3 p k l) τ - (triples w p k l τ).card +
    correction w word p k l τ + correction w word k p l τ + correction w word l p k τ

def witnessWord : List (Fin 6 × Fin 6) :=
  [(0,1),(1,2),(2,3),(1,2),(0,1),(3,4),(2,3),(1,2),(4,5),(3,4),(2,3),(1,2)]
def witnessW : Equiv.Perm (Fin 6) := wordPermutation witnessWord
def witnessTau : Content 6 := ![1,1,2,2,2,2]

theorem witness_not_candidate : ¬ candidate witnessW 1 4 5 witnessTau := by
  sorry

theorem witness_cubic : cubic witnessW witnessWord 1 4 5 witnessTau = 1 := by
  sorry

/-- Conjecture 6.4 fails in its necessary support direction even for distinct heights. -/
theorem not_source_conjecture64 : ¬ (∀ (n : ℕ) (w : Equiv.Perm (Fin n))
    (word : List (Fin n × Fin n)) (p k l : ℕ) (τ : Content n),
    ReducedWord w word → 0 < p → p < k → k < l → l ≤ n →
    (∀ i, τ i ≤ 3) → cubic w word p k l τ ≠ 0 →
    candidate w p k l τ) := by
  sorry

end CapeCubic
