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

theorem no_binary_two_club {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(hn:6≤n)(hc:Fintype.card K=2^n)
    (U:Submodule (ZMod 2) (K×K)) : ¬ IsTwoClub n U  := by
  sorry

theorem binary_club_weight_bound {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (k n:ℕ)(hk:2≤k)(hc:Fintype.card K=2^n)
    (U:Submodule (ZMod 2) (K×K))(hu:IsClub k n U) : n≤2^k+1  := by
  sorry

theorem binary_linear_set_nonscattered_gap {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(hc:Fintype.card K=2^n)(U:Submodule (ZMod 2) (K×K))
    (hr:finrank (ZMod 2) U=n)(hu:NonScattered U) : linearSetCount U+n≤2^n+2  := by
  sorry

end BinaryTwoClub
