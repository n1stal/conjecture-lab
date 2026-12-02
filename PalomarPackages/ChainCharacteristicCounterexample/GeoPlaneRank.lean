module
public import GeoPlaneExists
public import IncidenceFlats
@[expose] public section
namespace ChainChar
open Set
set_option maxHeartbeats 1200000

theorem geo_distinct_points {d:ℕ}(A:GeoFlat d)(hd:0<d) : ∃p s:V,p∈A.val∧s∈A.val∧p≠s := by
  obtain ⟨p,hp⟩:=A.property.1
  by_contra! hn
  have hh : (A.val:Set V)⊆{p} := by
    intro x hx; exact (hn p x hp hx).symm
  have hc:=Set.ncard_le_ncard hh
  rw [geo_card,Set.ncard_singleton] at hc
  have := Nat.pow_le_pow_right (by decide : 1≤q) hd
  norm_num [q] at this hc
  omega

theorem geo_indep_triple (A:GeoFlat 2) : ∃p s t:V,∃h:p≠s,p∈A.val∧s∈A.val∧t∈A.val∧t∉(spanLine p s h).val := by
  obtain ⟨p,s,hp,hs,h⟩:=geo_distinct_points A (by decide)
  have hn : ¬ ((A.val:Set V)⊆(spanLine p s h).val) := by
    intro hh
    have hc := Set.ncard_le_ncard hh
    rw [geo_card,geo_card] at hc
    norm_num [q] at hc
  obtain ⟨t,ht,hout⟩:=Set.not_subset.mp hn
  exact ⟨p,s,t,h,hp,hs,ht,hout⟩

theorem triple_card {x y z:E}(hxy:x≠y)(hxz:x≠z)(hyz:y≠z):({x,y,z}:Set E).ncard=3 := by
  exact Set.ncard_eq_three.mpr ⟨_,_,_,hxy,hxz,hyz,rfl⟩

theorem ordinary_three_noncol {p s t:V}(h:p≠s)(ht:t∉(spanLine p s h).val) :
    ({Sum.inl p,Sum.inl s,Sum.inl t}:Set E).ncard=3 ∧ ∀L∈geoLines,¬ ({Sum.inl p,Sum.inl s,Sum.inl t}:Set E)⊆L := by
  have hpt:p≠t := fun he=>ht (he ▸ spanLine_left p s h)
  have hst:s≠t := fun he=>ht (he ▸ spanLine_right p s h)
  refine ⟨triple_card (by simpa) (by simpa) (by simpa),?_⟩
  intro L hL hsub
  have he := line_unique_of_ordinary h hL (hsub (by simp)) (hsub (by simp))
  exact ht ((mem_geoLineSet _ _).1 (he ▸ hsub (by simp)))

theorem mixed_three_noncol {p s:V}(h:p≠s)(b:K) :
    ({Sum.inl p,Sum.inl s,Sum.inr b}:Set E).ncard=3 ∧ ∀L∈geoLines,¬ ({Sum.inl p,Sum.inl s,Sum.inr b}:Set E)⊆L := by
  refine ⟨triple_card (by simpa) (by simp) (by simp),?_⟩
  intro L hL hsub
  have he := line_unique_of_ordinary h hL (hsub (by simp)) (hsub (by simp))
  exact tag_not_geoLine _ b (he ▸ hsub (by simp))

theorem two_tag_three_noncol {x:E}{b c:K}(hxb:x≠Sum.inr b)(hxc:x≠Sum.inr c)(hbc:b≠c) :
    ({x,Sum.inr b,Sum.inr c}:Set E).ncard=3 ∧ ∀L∈geoLines,¬ ({x,Sum.inr b,Sum.inr c}:Set E)⊆L := by
  refine ⟨triple_card hxb hxc (by simpa),?_⟩
  intro L hL hsub
  have he := line_unique_of_tag (x:=Sum.inr b) (y:=Sum.inr c) (by simpa) (Or.inl ⟨_,rfl⟩) hL (hsub (by simp)) (hsub (by simp))
  have hx : x∈({Sum.inr b,Sum.inr c}:Set E) := he ▸ hsub (by simp)
  rcases hx with he|he
  · exact hxb he
  · exact hxc he

theorem planes_triple (H:Set E)(hH:H∈geoPlanes) : ∃I⊆H,I.ncard=3 ∧ ∀L∈geoLines,¬ I⊆L := by
  rcases hH with ⟨A,rfl⟩|⟨A,b,_,rfl⟩|⟨x,y,z,hxy,hxz,hyz,⟨b,c,rfl,rfl⟩,rfl⟩
  · obtain ⟨p,s,t,h,hp,hs,ht,hout⟩:=geo_indep_triple A
    refine ⟨{Sum.inl p,Sum.inl s,Sum.inl t},?_,ordinary_three_noncol h hout⟩
    intro x hx; rcases hx with rfl|rfl|rfl <;> simpa
  · obtain ⟨p,s,hp,hs,h⟩:=geo_distinct_points A (by decide)
    refine ⟨{Sum.inl p,Sum.inl s,Sum.inr b},?_,mixed_three_noncol h b⟩
    intro x hx; rcases hx with rfl|rfl|rfl <;> simp_all
  · exact ⟨_,Set.Subset.rfl,two_tag_three_noncol hxy hxz (fun he=>hyz (congrArg Sum.inr he))⟩

theorem ambient_card : Nat.card E=q^4+q^2 := by
  rw [Nat.card_eq_fintype_card]
  simp [E,V,K,ZMod.card]
  norm_num [q]

theorem plane_proper (H:Set E)(hH:H∈geoPlanes) : H≠Set.univ := by
  intro he
  have hU : (Set.univ:Set E).ncard=q^4+q^2 := by rw [←Nat.card_coe_set_eq,Equiv.Set.univ _ |> Nat.card_congr,ambient_card]
  rcases hH with ⟨A,hA⟩|⟨A,b,_,hA⟩|⟨x,y,z,hxy,hxz,hyz,_,hA⟩
  · have h := planeSet_card A
    rw [hA,he,hU] at h
    norm_num [q] at h
  · have h:=verticalSet_card A b
    rw [←hA,he,hU] at h
    norm_num [q] at h
  · have h:=triple_card hxy hxz hyz
    rw [←hA,he,hU] at h
    norm_num [q] at h

theorem planes_nonempty : geoPlanes.Nonempty := ⟨geoPlaneSet (graphGeo 0 0 0),Or.inl ⟨_,rfl⟩⟩

theorem geo_incidence : LWW.Incidence4 geoLines geoPlanes where
  line_card := lines_card
  line_exists := lines_exists
  plane_closed := plane_closed
  plane_exists := planes_exists
  plane_triple := planes_triple
  plane_proper := plane_proper
  nonempty_planes := planes_nonempty

end ChainChar
