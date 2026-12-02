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

theorem binary_merino_welsh_sharp_lower (y:ℝ) (hy:2≤y) (hc:y^3<9*(y-1)) :
    ∃ n:ℕ, ∃ M:Matroid (Fin n × Bool), binaryRep M ∧ admissible M ∧
      ∀ x:ℝ,0≤x→x≤y→tutte M x 0*tutte M 0 x < (tutte M 1 1)^2 := by
  sorry

end
end BinaryMW
