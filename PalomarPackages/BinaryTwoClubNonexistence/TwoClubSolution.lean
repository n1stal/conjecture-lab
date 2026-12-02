module
public import ClubGraph
public import ClubAlgebra
@[expose] public section
namespace BinaryTwoClub
open Module

/-- Binary projective line clubs of full field degree with exactly one weight-two point
cannot exist in degree at least six (Finite Geometry and its Applications,
lecture notes Problem 5.0.7). -/
theorem no_binary_two_club {K:Type*} [hK:Field K] [hF:Fintype K] [hP:CharP K 2]
    [hA:Algebra (ZMod 2) K] (n:ℕ)(hn:6≤n)(hc:Fintype.card K=2^n)
    (U:Submodule (ZMod 2) (K×K)) : ¬ IsTwoClub n U := by
  intro hu
  classical
  obtain ⟨f,u,v,w,hu0,hv0,huv,_,_,_,h⟩:=club_slopes n U hc hu
  exact normalized_slope_impossible hn hc (Module.finBasisOfFinrankEq (ZMod 2) K (field_finrank_two hc)) f u v w hu0 hv0 huv h

#print axioms no_binary_two_club
end BinaryTwoClub
