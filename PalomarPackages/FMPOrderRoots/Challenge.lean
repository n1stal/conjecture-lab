module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
@[expose] public section
open Polynomial Finset Set
namespace FMPOrderRoots

/-- A literal finite poset relation: reflexive, antisymmetric, transitive. -/
def PosetAxioms {α:Type} (le : α→α→Prop) : Prop :=
  (∀ x, le x x) ∧ (∀ x y, le x y→le y x→x=y) ∧
    (∀ x y z, le x y→le y z→le x z)

/-- Weakly order-preserving maps into the q-element chain. -/
def OrderMaps {α:Type} (le : α→α→Prop) (q:ℕ) :=
  {f : α→Fin q // ∀ x y, le x y→f x≤f y}

/-- Order polynomial of a finite poset, by its defining sequence of counts. -/
def IsOrderPolynomial {α:Type} (le : α→α→Prop) (p:ℝ[X]) : Prop :=
  ∀ q:ℕ, p.eval (q:ℝ)=(Nat.card (OrderMaps le q):ℝ)

/-- The set of roots in the open interval consists of k distinct simple roots. -/
def HasExactlySimpleRoots (p:ℝ[X]) (k:ℕ) : Prop :=
  ∃ Z:Finset ℝ, Z.card=k ∧
    (∀ x:ℝ, x∈Ioo (0:ℝ) 1 ∧ p.eval x=0 ↔ x∈Z) ∧
    (∀ x∈Z, p.derivative.eval x≠0)


/-- Stronger answer: every root in (0,1) can be prescribed to lie above
any real threshold a with 0<a<1/2. -/
theorem fmp_all_simple_root_counts_near_half (k:ℕ) (a:ℝ)
    (ha:a∈Ioo (0:ℝ) (1/2)) :
    ∃ (α:Type) (_:Fintype α) (le:α→α→Prop) (p:ℝ[X]),
      PosetAxioms le ∧ IsOrderPolynomial le p ∧ HasExactlySimpleRoots p k ∧
      ∀ x∈Ioo (0:ℝ) 1, p.eval x=0→x∈Ioo a (1/2) := by sorry

/-- Every nonnegative number occurs as exactly that many distinct simple roots
of a finite poset order polynomial in (0,1). -/
theorem fmp_all_simple_root_counts (k:ℕ) :
    ∃ (α:Type) (_:Fintype α) (le:α→α→Prop) (p:ℝ[X]),
      PosetAxioms le ∧ IsOrderPolynomial le p ∧ HasExactlySimpleRoots p k := by sorry

end FMPOrderRoots
