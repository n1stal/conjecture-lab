module
public import GeoAggregateGeneric
public import GeoPlaneOtherFlags
public import GeoVerticalCount
public import AffineCountTriples
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

theorem ordinaryLines_card_le : (familyFinset ordLineFamily).card ≤ 2*q^6 := by
  rw [ordLineFamily,family_range_eq _ geoLine_inj]
  exact affine_line_upper

theorem ordinaryPlanes_card_lo : q^6 ≤ (familyFinset (Set.range geoPlaneSet)).card := by
  rw [family_range_eq _ planeSet_inj]
  exact affine_plane_lower

theorem ordinaryPlanes_card_hi : (familyFinset (Set.range geoPlaneSet)).card ≤ 2*q^6 := by
  rw [family_range_eq _ planeSet_inj]
  exact affine_plane_upper

theorem verticalPlanes_card_hi : (familyFinset taggedVertFamily).card≤2*q^6 := by
  unfold taggedVertFamily
  refine (family_range_le _).trans ?_
  rw [Nat.card_prod,K_card]
  calc
    _ ≤ (2*q^4)*q^2 := Nat.mul_le_mul_right _ vertical_count_upper
    _ = _ := by ring

theorem ordinaryLines_member_card_le (L:Finset E) (hL:L∈familyFinset ordLineFamily) : L.card≤q := by
  rw [mem_familyFinset] at hL
  change ∃ A:GeoFlat 1,geoLineSet A=(L:Set E) at hL
  obtain ⟨A,hA⟩:=hL
  rw [←Set.ncard_coe_finset,←hA,geoLine_card]

theorem tagPairs_member_card_le (L:Finset E)(hL:L∈familyFinset tagPairFamily) : L.card≤2 := by
  rw [mem_familyFinset] at hL
  obtain ⟨x,y,hxy,_,h⟩:=hL
  rw [←Set.ncard_coe_finset,h,Set.ncard_pair hxy]

theorem verticalPlanes_member_line_le (H:Finset E)(hH:H∈familyFinset taggedVertFamily) :
    ((familyFinset geoLines).filter (·⊆H)).card≤q+1 := by
  rw [mem_familyFinset] at hH
  change ∃ x:{A:GeoFlat 1//vertical A}×K,verticalSet x.1.val x.2=(H:Set E) at hH
  obtain ⟨x,hx⟩ := hH
  exact vertical_plane_lines_le x.1.val x.2 H hx.symm

theorem smallPlanes_member_line_le (H:Finset E)(hH:H∈familyFinset smallPlaneFamily) :
    ((familyFinset geoLines).filter (·⊆H)).card≤3 := by
  rw [mem_familyFinset] at hH
  obtain ⟨x,y,z,hxy,hxz,hyz,_,h⟩ := hH
  apply small_plane_lines_le
  rw [←Set.ncard_coe_finset,h,Set.ncard_insert_of_notMem,Set.ncard_pair hyz]
  simp [hxy,hxz]

end
end ChainChar
