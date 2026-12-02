module
public import GeoLine
@[expose] public section
namespace ChainChar
open Set
@[simp] theorem ordinary_mem_plane (A:GeoFlat 2)(p:V) : Sum.inl p∈geoPlaneSet A ↔ p∈A.val := by simp [geoPlaneSet]
@[simp] theorem tag_mem_plane (A:GeoFlat 2)(b:K) : Sum.inr b∈geoPlaneSet A ↔ b∈tagSet A := by simp [geoPlaneSet]
@[simp] theorem ordinary_mem_vertical (A:GeoFlat 1)(b:K)(p:V) : Sum.inl p∈verticalSet A b ↔ p∈A.val := by simp [verticalSet,mem_geoLineSet]
@[simp] theorem tag_mem_vertical (A:GeoFlat 1)(b b':K) : Sum.inr b'∈verticalSet A b ↔ b'=b := by simp [verticalSet]

theorem tag_unique (A:GeoFlat 2) {b b':K}(h:b∈tagSet A)(h':b'∈tagSet A) : b=b' := by
  obtain ⟨a,c,ha⟩:=h; obtain ⟨a',c',ha'⟩:=h'
  exact (graphPlane_unique (ha.symm.trans ha')).2.1

theorem tag_graph (a b c:K) : tagSet (graphGeo a b c)={b} := by
  ext b'; constructor
  · intro hb; exact tag_unique _ hb ⟨a,c,rfl⟩
  · intro hb; change b'=b at hb; subst b'; exact ⟨a,c,rfl⟩

theorem planeSet_inj : Function.Injective geoPlaneSet := by
  intro A B h; apply Subtype.ext; ext p
  simpa using Set.ext_iff.mp h (Sum.inl p)

theorem planeSet_card (A:GeoFlat 2) : (geoPlaneSet A).ncard ≤ q^2+1 := by
  have h:=Set.ncard_union_le (Sum.inl '' (A.val:Set V)) (Sum.inr '' tagSet A)
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,Set.ncard_image_of_injective _ Sum.inr_injective,geo_card] at h
  have ht : (tagSet A).ncard≤1 := Set.ncard_le_one_iff_subsingleton.mpr (fun _ ha _ hb=>tag_unique A ha hb)
  exact h.trans (Nat.add_le_add_left ht _)

theorem verticalSet_card (A:GeoFlat 1)(b:K) : (verticalSet A b).ncard=q+1 := by
  rw [verticalSet,Set.union_singleton,Set.ncard_insert_of_notMem (tag_not_geoLine _ _),geoLine_card]

theorem line_in_plane {A:GeoFlat 2}{L:Set E}{x y:E}(hxy:x≠y)(hx:x∈geoPlaneSet A)(hy:y∈geoPlaneSet A)(hL:L∈geoLines)(h1:x∈L)(h2:y∈L) : L⊆geoPlaneSet A := by
  cases x with
  | inl p => cases y with
    | inl p' =>
      have hp:p≠p':=fun he=>hxy (congrArg Sum.inl he)
      rw [line_unique_of_ordinary hp hL h1 h2]
      rintro _ ⟨z,hz,rfl⟩
      exact (ordinary_mem_plane _ _).2 (spanLine_le ((ordinary_mem_plane _ _).1 hx) ((ordinary_mem_plane _ _).1 hy) hz)
    | inr b => rw [line_unique_of_tag hxy (Or.inr ⟨_,rfl⟩) hL h1 h2]; intro z hz; rcases hz with rfl|rfl <;> assumption
  | inr b => rw [line_unique_of_tag hxy (Or.inl ⟨_,rfl⟩) hL h1 h2]; intro z hz; rcases hz with rfl|rfl <;> assumption

theorem line_in_vertical {A:GeoFlat 1}{b:K}{L:Set E}{x y:E}(hxy:x≠y)(hx:x∈verticalSet A b)(hy:y∈verticalSet A b)(hL:L∈geoLines)(h1:x∈L)(h2:y∈L) : L⊆verticalSet A b := by
  cases x with
  | inl p => cases y with
    | inl p' =>
      have hp:p≠p':=fun he=>hxy (congrArg Sum.inl he)
      rw [line_unique_of_ordinary hp hL h1 h2,spanLine_unique ((ordinary_mem_vertical _ _ _).1 hx) ((ordinary_mem_vertical _ _ _).1 hy)]
      exact Set.subset_union_left
    | inr t => rw [line_unique_of_tag hxy (Or.inr ⟨_,rfl⟩) hL h1 h2]; intro z hz; rcases hz with rfl|rfl <;> assumption
  | inr t => rw [line_unique_of_tag hxy (Or.inl ⟨_,rfl⟩) hL h1 h2]; intro z hz; rcases hz with rfl|rfl <;> assumption

theorem plane_closed (H:Set E)(hH:H∈geoPlanes)(L:Set E)(hL:L∈geoLines)(x y:E)(hxy:x≠y)(hx:x∈H)(hy:y∈H)(h1:x∈L)(h2:y∈L) : L⊆H := by
  rcases hH with ⟨A,rfl⟩|⟨A,b,_,rfl⟩|⟨u,v,w,huv,huw,hvw,⟨b,c,rfl,rfl⟩,rfl⟩
  · exact line_in_plane hxy hx hy hL h1 h2
  · exact line_in_vertical hxy hx hy hL h1 h2
  · have ht : (∃ b:K,x=Sum.inr b)∨(∃ b:K,y=Sum.inr b) := by
      rcases hx with rfl|rfl|rfl
      · rcases hy with he|rfl|rfl
        · exact False.elim (hxy he.symm)
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inl ⟨_,rfl⟩
    rw [line_unique_of_tag hxy ht hL h1 h2]
    intro z hz; rcases hz with rfl|rfl <;> assumption

end ChainChar
