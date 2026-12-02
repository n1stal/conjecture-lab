module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace BinaryTwoClub
open Module Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [hField:Field K] [hFinite:Fintype K] [hChar:CharP K 2] [hAlg:Algebra (ZMod 2) K]

def IsTwoClub (n:ℕ)(U:Submodule (ZMod 2) (K×K)) : Prop :=
  finrank (ZMod 2) U=n ∧
    ∃ P:Submodule K (K×K), finrank K P=1 ∧
      finrank (ZMod 2) ↥(U⊓P.restrictScalars (ZMod 2))=2 ∧
      ∀ Q:Submodule K (K×K), finrank K Q=1 → Q≠P →
        finrank (ZMod 2) ↥(U⊓Q.restrictScalars (ZMod 2))≤1

end

theorem no_binary_two_club {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(hn:6≤n)(hc:Fintype.card K=2^n)
    (U:Submodule (ZMod 2) (K×K)) : ¬ IsTwoClub n U  := by
  sorry

end BinaryTwoClub
