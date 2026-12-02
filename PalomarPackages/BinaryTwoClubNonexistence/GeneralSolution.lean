module
public import GeneralAlgebra
public import ManyLabelsFin
public import TwoClubSolution
@[expose] public section
namespace BinaryTwoClub
open Module

/-- Uniform obstruction for arbitrary heavy-point weight in a maximal-rank binary club. -/
theorem binary_club_weight_bound {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (k n:ℕ)(hk:2≤k)(hc:Fintype.card K=2^n)
    (U:Submodule (ZMod 2) (K×K))(hu:IsClub k n U) : n≤2^k+1 := by
  by_contra! hn
  obtain ⟨B,a,ha,h⟩:=general_club_matrix_data hk (show 2^k+2≤n by omega) hc U hu
  have hp:4≤2^k:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  exact many_label_principal_impossible_fin (2^k-1) (by omega) B a ha h

theorem two_club_definition_agrees {K:Type*} [hK:Field K]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(U:Submodule (ZMod 2) (K×K)) :
    IsTwoClub n U ↔ IsClub 2 n U := Iff.rfl

#print axioms binary_club_weight_bound
end BinaryTwoClub
