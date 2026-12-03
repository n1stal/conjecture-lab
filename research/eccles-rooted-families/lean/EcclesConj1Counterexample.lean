import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
Source-only draft of a literal counterexample to Eccles (2013/2016),
Section 7, numbered Conjecture 1 (the root-specific count version).
This is independent of the dimension-free positive-gap theorem.

The finite families are actual Finsets of Finsets, and the rooting
predicate quantifies over the whole Boolean interval. The colex
initial family is defined by the ordinary binary code (larger coordinate
has larger binary place value), not by a substituted weight.
No source theorem or opaque premise is needed for the counterexample.
-/

namespace EcclesConj1

open Finset
open scoped BigOperators

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def RootAt {n : ℕ} (B : Family n) (A : Finset (Fin n)) (i : Fin n) : Prop :=
  i∈A ∧ ∀ X : Finset (Fin n), X⊆A → i∈X → X∈B

instance {n : ℕ} (B : Family n) (A : Finset (Fin n)) (i : Fin n) :
    Decidable (RootAt B A i) := by
  unfold RootAt
  infer_instance

def rootFamily {n : ℕ} (B : Family n) (i : Fin n) : Family n :=
  B.filter (fun A=>RootAt B A i)

def SimplyRooted {n : ℕ} (B : Family n) : Prop :=
  ∀ A : Finset (Fin n), A∈B → A.Nonempty → ∃ i : Fin n, RootAt B A i

instance {n : ℕ} (B : Family n) : Decidable (SimplyRooted B) := by
  unfold SimplyRooted
  infer_instance

def maxRootCount {n : ℕ} (B : Family n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => (rootFamily B i).card)

def weight {n : ℕ} (B : Family n) : ℕ :=
  ∑ A∈B, A.card

def binaryCode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ i∈A, 2^i.val

def colexInitial (n m : ℕ) : Family n :=
  Finset.univ.filter (fun A : Finset (Fin n) => binaryCode A < m)

/-- Actual quantified assertion from Eccles, numbered Conjecture 1;
the colex initial segment has length B.card on the same ground. -/
def conjecture : Prop :=
  ∀ (n : ℕ) (B : Family n), SimplyRooted B →
    weight B ≤ weight (colexInitial n B.card) + maxRootCount B

/-- Original notation: {1, 2, 12, 13, 24, 123, 124}; indices shifted
down by one for Fin 4. -/
def witness : Family 4 :=
  {{0}, {1}, {0,1}, {0,2}, {1,3}, {0,1,2}, {0,1,3}}

theorem witness_card : witness.card=7 := by decide +kernel

theorem witness_rooted : SimplyRooted witness := by decide +kernel

theorem witness_weight : weight witness=14 := by decide +kernel

theorem witness_root_counts :
    (rootFamily witness (0:Fin 4)).card=4 ∧
    (rootFamily witness (1:Fin 4)).card=4 ∧
    (rootFamily witness (2:Fin 4)).card=0 ∧
    (rootFamily witness (3:Fin 4)).card=0 := by
  decide +kernel

theorem witness_colex_literal :
    colexInitial 4 7 = {∅,{0},{1},{0,1},{2},{0,2},{1,2}} := by
  decide +kernel

theorem witness_colex_weight : weight (colexInitial 4 witness.card)=9 := by
  decide +kernel

theorem witness_max_root : maxRootCount witness=4 := by decide +kernel

theorem witness_violation :
    weight witness > weight (colexInitial 4 witness.card) + maxRootCount witness := by
  rw [witness_weight,witness_colex_weight,witness_max_root]
  decide +kernel

theorem conjecture_false : ¬conjecture := by
  intro h
  exact (not_le_of_gt witness_violation) (h 4 witness witness_rooted)

#print axioms witness_rooted
#print axioms witness_violation
#print axioms conjecture_false

end EcclesConj1
