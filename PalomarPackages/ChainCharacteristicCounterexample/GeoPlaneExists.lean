module
public import GeoPlaneUnique
@[expose] public section
namespace ChainChar
open Set
set_option maxHeartbeats 1000000

theorem planes_exists (I:Set E)(hI:I.ncard=3)(hn:∀L∈geoLines,¬I⊆L) : ∃! H:Set E,H∈geoPlanes∧I⊆H := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩:=Set.ncard_eq_three.mp hI
  suffices ∃! H:Set E,H∈geoPlanes∧x∈H∧y∈H∧z∈H by simpa [Set.insert_subset_iff] using this
  cases x with
  | inl p => cases y with
    | inl s => cases z with
      | inl t =>
        have h:p≠s:=fun hp=>hxy (congrArg Sum.inl hp)
        apply ordinary_triple_plane h
        intro ht
        exact hn (geoLineSet (spanLine p s h)) (Or.inl ⟨_,rfl⟩) (by
          intro u hu; rcases hu with rfl|rfl|rfl
          · exact (mem_geoLineSet _ _).2 (spanLine_left _ _ _)
          · exact (mem_geoLineSet _ _).2 (spanLine_right _ _ _)
          · exact (mem_geoLineSet _ _).2 ht)
      | inr b => exact mixed_triple_plane b (fun hp=>hxy (congrArg Sum.inl hp))
    | inr b => cases z with
      | inl t => simpa only [and_assoc,and_comm,and_left_comm] using mixed_triple_plane b (fun hp=>hxz (congrArg Sum.inl hp))
      | inr c => exact two_tag_triple_plane _ b c hxy hxz (fun he=>hyz (congrArg Sum.inr he))
  | inr b => cases y with
    | inl s => cases z with
      | inl t => simpa only [and_assoc,and_comm,and_left_comm] using mixed_triple_plane b (fun hp=>hyz (congrArg Sum.inl hp))
      | inr c => simpa only [and_assoc,and_comm,and_left_comm] using two_tag_triple_plane (Sum.inl s) b c hxy.symm hyz (fun he=>hxz (congrArg Sum.inr he))
    | inr c => cases z with
      | inl t => simpa only [and_assoc,and_comm,and_left_comm] using two_tag_triple_plane (Sum.inl t) b c hxz.symm hyz.symm (fun he=>hxy (congrArg Sum.inr he))
      | inr d => exact two_tag_triple_plane _ c d hxy hxz (fun he=>hyz (congrArg Sum.inr he))

end ChainChar
