module
public import GeoPlaneBasic
@[expose] public section
namespace ChainChar
set_option maxHeartbeats 2000000
open Set

theorem ordinary_triple_plane {p s t:V}(h:p≠s)(ht:t∉(spanLine p s h).val) :
    ∃! H:Set E,H∈geoPlanes∧Sum.inl p∈H∧Sum.inl s∈H∧Sum.inl t∈H := by
  let A:=spanPlane p s t h ht
  have hm : ∀z∈({t,p,s}:Set V),z∈A.val := subset_affineSpan _ _
  refine ⟨geoPlaneSet A,⟨Or.inl ⟨_,rfl⟩,by simp [hm],by simp [hm],by simp [hm]⟩,?_⟩
  intro H hH
  rcases hH.1 with ⟨B,rfl⟩|⟨B,b,_,rfl⟩|⟨x,y,z,hxy,hxz,hyz,⟨b,c,rfl,rfl⟩,rfl⟩
  · rw [←spanPlane_unique (h:=h) (hz:=ht) ((ordinary_mem_plane _ _).1 hH.2.1) ((ordinary_mem_plane _ _).1 hH.2.2.1) ((ordinary_mem_plane _ _).1 hH.2.2.2)]
  · have he:=spanLine_unique (h:=h) ((ordinary_mem_vertical _ _ _).1 hH.2.1) ((ordinary_mem_vertical _ _ _).1 hH.2.2.1)
    exact False.elim (ht (he.symm ▸ (ordinary_mem_vertical _ _ _).1 hH.2.2.2))
  · have hp : Sum.inl p=x := by simpa using hH.2.1
    have hs : Sum.inl s=x := by simpa using hH.2.2.1
    exact False.elim (h (Sum.inl_injective (hp.trans hs.symm)))

theorem mixed_triple_plane {p s:V}(b:K)(h:p≠s) :
    ∃! H:Set E,H∈geoPlanes∧Sum.inl p∈H∧Sum.inl s∈H∧Sum.inr b∈H := by
  by_cases hv:p.1=s.1
  · let A:=spanLine p s h
    refine ⟨verticalSet A b,⟨Or.inr (Or.inl ⟨A,b,spanLine_vertical.mpr hv,rfl⟩),by simpa [A] using spanLine_left p s h,by simpa [A] using spanLine_right p s h,by simp⟩,?_⟩
    intro H hH
    rcases hH.1 with ⟨B,rfl⟩|⟨B,d,_,rfl⟩|⟨x,y,z,hxy,hxz,hyz,⟨b',c,rfl,rfl⟩,rfl⟩
    · obtain ⟨a,c,he⟩:= (tag_mem_plane B b).1 hH.2.2.2
      have hp := (ordinary_mem_plane _ _).1 hH.2.1
      have hs := (ordinary_mem_plane _ _).1 hH.2.2.1
      rw [he,mem_graphPlane] at hp hs
      rw [hv] at hp
      exact False.elim (h (Prod.ext hv (hp.trans hs.symm)))
    · have he:=spanLine_unique (h:=h) ((ordinary_mem_vertical _ _ _).1 hH.2.1) ((ordinary_mem_vertical _ _ _).1 hH.2.2.1)
      have hb: b=d := (tag_mem_vertical _ _ _).1 hH.2.2.2
      rw [←he,←hb]
    · have hp : Sum.inl p=x := by simpa using hH.2.1
      have hs : Sum.inl s=x := by simpa using hH.2.2.1
      exact False.elim (h (Sum.inl_injective (hp.trans hs.symm)))
  · obtain ⟨ac,hac,hu⟩:=graph_through_two p.1 s.1 p.2 s.2 b (Ne.symm hv)
    let A:=graphGeo ac.1 b ac.2
    refine ⟨geoPlaneSet A,⟨Or.inl ⟨A,rfl⟩,?_⟩,?_⟩
    · refine ⟨(ordinary_mem_plane _ _).2 ((mem_graphPlane _ _ _ _).2 hac.1.symm),(ordinary_mem_plane _ _).2 ((mem_graphPlane _ _ _ _).2 hac.2.symm),(tag_mem_plane _ _).2 ⟨_,_,rfl⟩⟩
    · intro H hH
      rcases hH.1 with ⟨B,rfl⟩|⟨B,d,hvB,rfl⟩|⟨x,y,z,hxy,hxz,hyz,⟨b',c,rfl,rfl⟩,rfl⟩
      · obtain ⟨a,c,he⟩:= (tag_mem_plane B b).1 hH.2.2.2
        have hp := (ordinary_mem_plane _ _).1 hH.2.1
        have hs := (ordinary_mem_plane _ _).1 hH.2.2.1
        rw [he,mem_graphPlane] at hp hs
        have hac' := hu (a,c) ⟨hp.symm,hs.symm⟩
        have hBA:B=A := Subtype.ext (by rw [he]; exact congrArg (fun t:K×K=>graphPlane t.1 b t.2) hac')
        rw [hBA]
      · exact False.elim (hv (hvB p s ((ordinary_mem_vertical _ _ _).1 hH.2.1) ((ordinary_mem_vertical _ _ _).1 hH.2.2.1)))
      · have hp : Sum.inl p=x := by simpa using hH.2.1
        have hs : Sum.inl s=x := by simpa using hH.2.2.1
        exact False.elim (h (Sum.inl_injective (hp.trans hs.symm)))

theorem two_tag_triple_plane (x:E)(b c:K)(hxb:x≠Sum.inr b)(hxc:x≠Sum.inr c)(hbc:b≠c) :
    ∃! H:Set E,H∈geoPlanes∧x∈H∧Sum.inr b∈H∧Sum.inr c∈H := by
  refine ⟨{x,Sum.inr b,Sum.inr c},⟨Or.inr (Or.inr ⟨_,_,_,hxb,hxc,(fun he=>hbc (Sum.inr_injective he)),⟨_,_,rfl,rfl⟩,rfl⟩),by simp,by simp,by simp⟩,?_⟩
  intro H hH
  rcases hH.1 with ⟨B,rfl⟩|⟨B,d,_,rfl⟩|⟨u,v,w,huv,huw,hvw,_,rfl⟩
  · exact False.elim (hbc (tag_unique _ ((tag_mem_plane _ _).1 hH.2.2.1) ((tag_mem_plane _ _).1 hH.2.2.2)))
  · exact False.elim (hbc (((tag_mem_vertical _ _ _).1 hH.2.2.1).trans ((tag_mem_vertical _ _ _).1 hH.2.2.2).symm))
  · have hs : ({x,Sum.inr b,Sum.inr c}:Set E)⊆{u,v,w} := by
      intro z hz; rcases hz with rfl|rfl|rfl
      · exact hH.2.1
      · exact hH.2.2.1
      · exact hH.2.2.2
    have h1 : ({x,Sum.inr b,Sum.inr c}:Set E).ncard=3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hxb,hxc]),Set.ncard_pair (by simp [hbc])]
    have h2 : ({u,v,w}:Set E).ncard=3 := by rw [Set.ncard_insert_of_notMem (by simp [huv,huw]),Set.ncard_pair hvw]
    exact (Set.eq_of_subset_of_ncard_le hs (by rw [h1,h2])).symm

end ChainChar
