module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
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

theorem kernel_factor {R : Type*} [CommRing R] (x y : R) (a b : ℕ)
    (ha : a ≤ 3) (hb : b ≤ 3) :
    (x-y) * (∑ c∈Finset.range 4, ∑ d∈Finset.range 4,
      (kernel a b c d : R) * x^c*y^d) =
      x^(a+1)*y^b - x^b*y^(a+1) := by
  interval_cases a <;> interval_cases b <;> norm_num [Finset.sum_range_succ, kernel] <;> ring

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

theorem witness_values : ∀ i : Fin 6, witnessW i = (![3,5,4,1,2,0] : Fin 6 → Fin 6) i := by decide

theorem witness_reduced : ReducedWord witnessW witnessWord := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

theorem witness_ambient : (triples witnessW 1 4 5 witnessTau).card = 4 := by decide

theorem witness_not_candidate : ¬ candidate witnessW 1 4 5 witnessTau := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_key : character witnessWord (hw3 1 4 5) witnessTau = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_correction :
  correction witnessW witnessWord 1 4 5 witnessTau = 2 ∧
  correction witnessW witnessWord 4 1 5 witnessTau = 0 ∧
  correction witnessW witnessWord 5 1 4 witnessTau = 2 := by decide

theorem witness_cubic : cubic witnessW witnessWord 1 4 5 witnessTau = 1 := by
  rw [cubic, witness_key, witness_ambient, witness_correction.1, witness_correction.2.1, witness_correction.2.2]
  decide

/-- Conjecture 6.4 fails in its necessary support direction even for distinct heights. -/
theorem not_source_conjecture64 : ¬ (∀ (n : ℕ) (w : Equiv.Perm (Fin n))
    (word : List (Fin n × Fin n)) (p k l : ℕ) (τ : Content n),
    ReducedWord w word → 0 < p → p < k → k < l → l ≤ n →
    (∀ i, τ i ≤ 3) → cubic w word p k l τ ≠ 0 →
    candidate w p k l τ) := by
  intro h
  exact witness_not_candidate (h 6 witnessW witnessWord 1 4 5 witnessTau
    witness_reduced (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [witness_cubic]; decide))
end CapeCubic
#print axioms CapeCubic.not_source_conjecture64
