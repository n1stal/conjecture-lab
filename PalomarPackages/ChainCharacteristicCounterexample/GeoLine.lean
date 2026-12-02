module
public import GeoCard
@[expose] public section
namespace ChainChar
open Set

theorem mem_geoLineSet (A:GeoFlat 1)(p:V) : Sum.inl p∈geoLineSet A ↔ p∈A.val := by simp [geoLineSet]
@[simp] theorem tag_not_geoLine (A:GeoFlat 1)(b:K) : Sum.inr b∉geoLineSet A := by simp [geoLineSet]

theorem geoLine_card (A:GeoFlat 1) : (geoLineSet A).ncard=q := by
  rw [geoLineSet,Set.ncard_image_of_injective _ Sum.inl_injective,geo_card]; simp

theorem geoLine_inj : Function.Injective geoLineSet := by
  intro A B h; apply Subtype.ext; ext p; simpa [mem_geoLineSet] using Set.ext_iff.mp h (Sum.inl p)

theorem geoLine_pair_mem (A:GeoFlat 1) {p p':V}(hp:p∈A.val)(hp':p'∈A.val) : Sum.inl p∈geoLineSet A ∧ Sum.inl p'∈geoLineSet A := ⟨(mem_geoLineSet A p).2 hp,(mem_geoLineSet A p').2 hp'⟩

theorem lines_card (L:Set E)(hL:L∈geoLines) : 2≤L.ncard := by
  rcases hL with ⟨A,rfl⟩|⟨x,y,hxy,_,rfl⟩
  · rw [geoLine_card]; decide
  · rw [Set.ncard_pair hxy]

theorem lines_ordinary_pair {p p':V}(h:p≠p') : ∃! L:Set E,L∈geoLines∧Sum.inl p∈L∧Sum.inl p'∈L := by
  refine ⟨geoLineSet (spanLine p p' h),⟨Or.inl ⟨_,rfl⟩,geoLine_pair_mem _ (spanLine_left _ _ _) (spanLine_right _ _ _)⟩,?_⟩
  intro L hL
  rcases hL.1 with ⟨A,rfl⟩|⟨x,y,hxy,ht,rfl⟩
  · rw [←spanLine_unique (h:=h) ((mem_geoLineSet _ _).1 hL.2.1) ((mem_geoLineSet _ _).1 hL.2.2)]
  · rcases ht with ⟨b,rfl⟩|⟨b,rfl⟩
    · have ha : Sum.inl p=y := by simpa using hL.2.1
      have hb : Sum.inl p'=y := by simpa using hL.2.2
      exact False.elim (h (Sum.inl_injective (ha.trans hb.symm)))
    · have ha : Sum.inl p=x := by simpa using hL.2.1
      have hb : Sum.inl p'=x := by simpa using hL.2.2
      exact False.elim (h (Sum.inl_injective (ha.trans hb.symm)))

theorem tag_pair_line (x y:E)(h:x≠y)(ht:(∃b:K,x=Sum.inr b)∨(∃b:K,y=Sum.inr b)) :
    ∃! L:Set E,L∈geoLines∧x∈L∧y∈L := by
  refine ⟨{x,y},⟨Or.inr ⟨_,_,h,ht,rfl⟩,by simp,by simp⟩,?_⟩
  intro L hL
  rcases hL.1 with ⟨A,rfl⟩|⟨u,v,huv,_,rfl⟩
  · rcases ht with ⟨b,rfl⟩|⟨b,rfl⟩
    · exact False.elim (tag_not_geoLine _ _ hL.2.1)
    · exact False.elim (tag_not_geoLine _ _ hL.2.2)
  · have hs : ({x,y}:Set E)⊆{u,v} := by intro z hz; rcases hz with rfl|rfl; exact hL.2.1; exact hL.2.2
    apply (Set.eq_of_subset_of_ncard_le hs (by rw [Set.ncard_pair h,Set.ncard_pair huv])).symm

theorem lines_exists (x y:E)(h:x≠y) : ∃! L:Set E,L∈geoLines∧x∈L∧y∈L := by
  cases x with
  | inl p => cases y with
    | inl p' => exact lines_ordinary_pair (fun he => h (congrArg Sum.inl he))
    | inr b => exact tag_pair_line _ _ h (Or.inr ⟨_,rfl⟩)
  | inr b => exact tag_pair_line _ _ h (Or.inl ⟨_,rfl⟩)

theorem line_unique_of_ordinary {L:Set E}{p p':V}(hp:p≠p')(hL:L∈geoLines)(h1:Sum.inl p∈L)(h2:Sum.inl p'∈L) : L=geoLineSet (spanLine p p' hp) := by
  have h:=lines_ordinary_pair hp
  obtain ⟨M,hm,hu⟩:=h
  exact (hu _ ⟨hL,h1,h2⟩).trans (hu _ ⟨Or.inl ⟨_,rfl⟩,geoLine_pair_mem _ (spanLine_left _ _ _) (spanLine_right _ _ _)⟩).symm

theorem line_unique_of_tag {L:Set E}{x y:E}(h:x≠y)(ht:(∃b:K,x=Sum.inr b)∨(∃b:K,y=Sum.inr b))(hL:L∈geoLines)(h1:x∈L)(h2:y∈L) : L={x,y} := by
  obtain ⟨M,hm,hu⟩:=tag_pair_line x y h ht
  exact (hu _ ⟨hL,h1,h2⟩).trans (hu _ ⟨Or.inr ⟨_,_,h,ht,rfl⟩,by simp,by simp⟩).symm

end ChainChar
