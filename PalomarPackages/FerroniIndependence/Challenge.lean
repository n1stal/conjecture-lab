module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

abbrev Ground (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c

def K (D q j : ℕ) : ℕ := (q+D-j).choose D


def cls {a b c:ℕ} : Ground a b c → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def rankTwoIndep {a b c:ℕ} (I : Finset (Ground a b c)) : Prop :=
    I.card≤2 ∧ (I.image cls).card=I.card

/-- The integer points of the dilated independence polytope of a full-ground
finite matroid, in its usual rank-inequality description. We express the rank
bound by an independent subset of the given set, since the rank is the maximal
such cardinality. -/
def MatroidLattice {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (q:ℕ) :=
    { f : α→ℕ // ∀ S : Finset α, ∃ I⊆S, M.Indep I ∧ (∑ i∈S,f i)≤q*I.card }


/-- Ehrhart series numerator for the literal finite matroid independence polytope.
The denominator is (1-t)^(card ground+1). -/
def IsMatroidEhrhartNumerator {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (p : ℝ[X]) : Prop :=
  ∀ q:ℕ, (Nat.card (MatroidLattice M q):ℝ) =
    ∑ j ∈ range (p.natDegree+1), p.coeff j*(K (Fintype.card α) q j:ℝ)


/-- Existence of the rank-two matroid with the stated parallel classes
and explicit nonreal root of its Ehrhart numerator. -/
theorem ferroni_independence_counterexample :
    ∃ (M : Matroid (Ground 3 561 600)) (p : ℝ[X]),
      (∀ I : Finset (Ground 3 561 600), M.Indep I ↔ rankTwoIndep I) ∧
      IsMatroidEhrhartNumerator M p ∧
      ∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

theorem ferroni_independence_all_numerators (M : Matroid (Ground 3 561 600))
    (hM : ∀ I : Finset (Ground 3 561 600), M.Indep I ↔ rankTwoIndep I)
    (p : ℝ[X]) (hp : IsMatroidEhrhartNumerator M p) :
    ∃ z : ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

end FerroniIndependence
