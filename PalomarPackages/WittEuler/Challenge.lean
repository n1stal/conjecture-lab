module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

universe wittFieldU

namespace WittEuler
open Polynomial
variable (K : Type wittFieldU) [kField : Field K] [kCharZero : CharZero K]

/-- Algebraic vector fields on the affine line over K. -/
abbrev Witt : Type _ := Derivation K K[X] K[X]

/-- The universal enveloping algebra of the one-sided Witt algebra. -/
abbrev U : Type _ := UniversalEnvelopingAlgebra K (Witt K)

/-- The Euler derivation t d/dt. -/
noncomputable def e0 : Witt K := (X : K[X]) • Polynomial.derivative'

/-- The degree-zero part: the actual centralizer of the Euler derivation. -/
noncomputable def degZero : Subalgebra K (U K) :=
  Subalgebra.centralizer K {UniversalEnvelopingAlgebra.ι K (e0 K)}


/-- Over every characteristic-zero field, the Euler centralizer of the
universal enveloping algebra of the one-sided Witt algebra is not
right Noetherian. -/
theorem not_right_noetherian (K : Type wittFieldU) [kField : Field K] [kCharZero : CharZero K] :
    ¬ IsNoetherianRing (MulOpposite (degZero K)) :=
  sorry

theorem conjecture_false (K : Type wittFieldU) [kField : Field K] [kCharZero : CharZero K] :
    ¬ (IsNoetherianRing (degZero K) ∧ IsNoetherianRing (MulOpposite (degZero K))) :=
  sorry

/-- The canonical antipode preserves degree zero, so left Noetherianity also fails. -/
theorem not_left_noetherian (K : Type wittFieldU) [kField : Field K] [kCharZero : CharZero K] :
    ¬ IsNoetherianRing (degZero K) := by
  sorry

end WittEuler
