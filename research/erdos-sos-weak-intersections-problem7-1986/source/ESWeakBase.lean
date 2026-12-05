module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical
open Module

universe u
/-- The literal weak-intersection condition of Erdős--Sós (1986),
p.61: every pair of distinct rows contains a whole allowed hyperedge
in its actual common intersection. -/
def WeakOK {α:Type u} [DecidableEq α] (B F : Finset (Finset α)) : Prop :=
  ∀ S∈F,∀ T∈F,S≠T→∃ E∈B,E⊆S∩T

/-- Uniform hypergraph, including all possible ground sizes. -/
def Uniform {α:Type u} (r:ℕ) (B:Finset (Finset α)) : Prop :=
  ∀ E∈B,E.card=r

/-- Binary matrix representation assigning each prescribed hyperedge
linearly independent columns. No requirement on unprescribed minors. -/
def Representable {α:Type u} (r:ℕ) (B:Finset (Finset α)) : Prop :=
  ∃ M:α→(Fin r→ZMod 2),∀ E∈B,LinearIndependent (ZMod 2) (fun e:E=>M e.val)

end ErdosSos1986
