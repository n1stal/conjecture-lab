module
public import GeoAggregateFinalHelpers
public import GeoPlaneOrdFlags
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

theorem geo_disproof :
    chainCoeff (LWW.incidenceMatroid geo_incidence) 2 ^ 2 <
      chainCoeff (LWW.incidenceMatroid geo_incidence) 1 *
      chainCoeff (LWW.incidenceMatroid geo_incidence) 3 := by
  classical
  refine incidence_disproof_aggregate geo_incidence ?_
    (familyFinset ordLineFamily) (familyFinset tagPairFamily)
    (familyFinset (Set.range geoPlaneSet)) (familyFinset taggedVertFamily)
    (familyFinset smallPlaneFamily) ?_ ?_
    ordinaryLines_card_le tagPairs_card_le ordinaryPlanes_card_lo ordinaryPlanes_card_hi
    verticalPlanes_card_hi smallPlanes_card_ge smallPlanes_card_le
    ordinaryLines_member_card_le tagPairs_member_card_le ordinary_plane_line_upper
    verticalPlanes_member_line_le smallPlanes_member_line_le ordinary_plane_incidence_lower
  · rw [LWW.incidence_rank_eq_four]
    rfl
  · rw [geoLines_union,family_union]
  · rw [geoPlanes_union,family_union,family_union]

/-- Lazzaro–Wakefield–Weiss Conjecture 4.7 is false: a simple rank-four matroid has
  a strict log-concavity failure at the three lowest positive-degree coefficients. -/
theorem lazzaro_wakefield_weiss_counterexample :
    ∃ M:Matroid E, M.E=Set.univ ∧ M.eRank.toNat=4 ∧
      chainCoeff M 2 ^ 2 < chainCoeff M 1 * chainCoeff M 3 := by
  refine ⟨LWW.incidenceMatroid geo_incidence,by simp,?_,geo_disproof⟩
  rw [LWW.incidence_rank_eq_four]
  rfl

#print axioms lazzaro_wakefield_weiss_counterexample
end
end ChainChar
