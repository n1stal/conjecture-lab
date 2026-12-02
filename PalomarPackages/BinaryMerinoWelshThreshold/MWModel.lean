module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace BinaryMW
open Matroid Module
noncomputable section
abbrev F := ZMod 2
abbrev Columns (n r:ℕ) := Fin n→Fin r→F

def binaryRep {E:Type*} (M:Matroid E) : Prop :=
  M.E=Set.univ ∧ ∃ r:ℕ,∃ v:E→Fin r→F,∀ X:Set E,M.Indep X ↔ LinearIndepOn F v X

def admissible {E:Type*} (M:Matroid E) : Prop := (∀ e,¬M.IsLoop e) ∧ (∀ e,¬M.IsColoop e)

def tutte {E:Type*} [hE:Fintype E] (M:Matroid E) (x y:ℝ) : ℝ :=
  ∑ B:Finset E,(x-1)^(M.eRank.toNat-(M.eRk (B:Set E)).toNat)*
    (y-1)^(B.card-(M.eRk (B:Set E)).toNat)

def rk {n r:ℕ} (A:Columns n r) (S:Finset (Fin n)) : ℕ :=
  Module.finrank F (Submodule.span F (A '' (S:Set (Fin n))))

def fullBases {n r:ℕ} (A:Columns n r) : ℕ :=
  ((Finset.univ : Finset (Fin (n))).powersetCard r |>.filter (fun S=>rk A S=r)).card

def avg {X:Type*} [hX:Fintype X] (f:X→ℝ) : ℝ := (∑x,f x)/Fintype.card X

def liftAxis {n r:ℕ} (A:Columns n r) (x:ℝ) : ℝ :=
  ∑ S:Finset (Fin n), (x-1)^(r-rk A S)

def rightAxis {n r:ℕ} (A:Columns n r) (x:ℝ) : ℝ :=
  ∑ S:Finset (Fin n), (x*x-1)^S.card/(x-1)^rk A S

end
end BinaryMW
