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

def IsClub (k:ℕ) (n:ℕ)(U:Submodule (ZMod 2) (K×K)) : Prop :=
  finrank (ZMod 2) U=n ∧
    ∃ P:Submodule K (K×K), finrank K P=1 ∧
      finrank (ZMod 2) ↥(U⊓P.restrictScalars (ZMod 2))=k ∧
      ∀ Q:Submodule K (K×K), finrank K Q=1 → Q≠P →
        finrank (ZMod 2) ↥(U⊓Q.restrictScalars (ZMod 2))≤1

def pointWeight (U:Submodule (ZMod 2) (K×K))(P:Submodule K (K×K)) : ℕ :=
  finrank (ZMod 2) ↥(U⊓P.restrictScalars (ZMod 2))

def linearSetCount (U:Submodule (ZMod 2) (K×K)) : ℕ :=
  Nat.card {P:Submodule K (K×K) // finrank K P=1 ∧ 0<pointWeight U P}

def NonScattered (U:Submodule (ZMod 2) (K×K)) : Prop :=
  ∃P:Submodule K (K×K),finrank K P=1∧2≤pointWeight U P

end

end BinaryTwoClub
