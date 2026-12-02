module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
noncomputable section
abbrev Vec (n : ℕ) := Fin n → ZMod 3
abbrev PairSupport {n : ℕ} (p : Fin n) := {s : Finset (Fin n) // p∈s}

def exponent {n : ℕ} (p : Fin n) : ℕ :=
    2^n + ∑ s : PairSupport p, (max s.val.card (n-s.val.card)+2)

section Field
variable {K : Type*} [kField : Field K]
abbrev KV (K : Type*) (n : ℕ) := Fin n → K
def ksupp {n : ℕ} (x : KV K n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i=>x i≠0)

def ksparse {n : ℕ} (U : Submodule K (KV K n)) : Submodule K (KV K n) :=
  span K {x : KV K n | (ksupp x).card ≤ 2 ∧ x ∈ U}

end Field
abbrev DSub (n:ℕ) := Submodule (ZMod 3) (Vec n)
def IsHyper {n:ℕ} (U:DSub n) : Prop :=
  finrank (ZMod 3) U+1=n ∧ ksparse U=U
def Modular {n:ℕ} (U V:DSub n) : Prop :=
  finrank (ZMod 3) ↥(ksparse (U⊓V))+2=n
def IsSubclass {n:ℕ} (S:Set (DSub n)) : Prop :=
  (∀ U∈S,IsHyper U) ∧
  (∀ U∈S,∀ V∈S, U≠V→Modular U V→∀ W,IsHyper W→ksparse (U⊓V)≤W→W∈S)

def subclassCard (n:ℕ) : ℕ := Nat.card {S:Set (DSub n)//IsSubclass S}

theorem subclass_count {n:ℕ} (p:Fin n) : Nat.card {S:Set (DSub n)//IsSubclass S} ≤ 2^(exponent p) := by sorry
theorem subclass_log_upper (ε:ℝ) (hε:0<ε) :
    ∃N:ℕ,∀n≥N, Real.log (subclassCard n : ℝ)/Real.log 2≤(1/2+ε)*n*2^(n-1) := by sorry
end
end DowlingExtensions
