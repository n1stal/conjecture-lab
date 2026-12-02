module
public import GeoPlaneRank
public import GeoAggregateBase
public import AffineCountPairs
public import IncidenceFlagBridge
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1500000

def ordInside (A:GeoFlat 2) : Finset (Finset E) := familyFinset (Set.range (fun L:ContainedLines (A.val:Set V)=>geoLineSet L.val))
def pairInside (A:GeoFlat 2) : Finset (Finset E) := familyFinset (Set.range (fun x:↥(A.val:Set V)×↥(tagSet A)=>({Sum.inl x.1.val,Sum.inr x.2.val}:Set E)))

theorem ordInside_card (A:GeoFlat 2) : (ordInside A).card=q^2+q := by
  rw [ordInside,family_card, Nat.card_coe_set_eq,Set.ncard_range_of_injective (fun L L' h=>Subtype.ext (geoLine_inj h))]
  exact affine_lines_inside_count A

theorem pairInside_card (A:GeoFlat 2) : (pairInside A).card≤q^2 := by
  unfold pairInside
  refine (family_range_le _).trans ?_
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,geo_card]
  have ht:(tagSet A).ncard≤1 := Set.ncard_le_one_iff_subsingleton.mpr (fun _ ha _ hb=>tag_unique A ha hb)
  exact (Nat.mul_le_mul_left _ ht).trans_eq (Nat.mul_one _)

theorem ordInside_member (A:GeoFlat 2)(L:Finset E)(hL:L∈ordInside A) : L.card=q := by
  change L∈familyFinset (Set.range (fun L:ContainedLines (A.val:Set V)=>geoLineSet L.val)) at hL
  rw [mem_familyFinset] at hL
  change ∃ P:ContainedLines (A.val:Set V),geoLineSet P.val=(L:Set E) at hL
  obtain ⟨P,hP⟩ := hL
  have h := geoLine_card P.val
  rw [hP,Set.ncard_coe_finset] at h
  exact h

theorem ordInside_set_subset (A:GeoFlat 2) :
    Set.range (fun L:ContainedLines (A.val:Set V)=>geoLineSet L.val) ⊆ {L | L∈geoLines ∧ L⊆geoPlaneSet A} := by
  rintro L ⟨P,rfl⟩
  refine ⟨Or.inl ⟨_,rfl⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact (ordinary_mem_plane _ _).2 (P.property hp)

theorem ordInside_subset (A:GeoFlat 2)(H:Finset E)(hH:(H:Set E)=geoPlaneSet A) :
    ordInside A ⊆ (familyFinset geoLines).filter (·⊆H) := by
  rw [family_subfilter,hH]
  exact family_mono (ordInside_set_subset A)

theorem inside_set_subset_union (A:GeoFlat 2) :
    {L:Set E | L∈geoLines ∧ L⊆geoPlaneSet A} ⊆
      Set.range (fun L:ContainedLines (A.val:Set V)=>geoLineSet L.val) ∪
      Set.range (fun x:↥(A.val:Set V)×↥(tagSet A)=>({Sum.inl x.1.val,Sum.inr x.2.val}:Set E)) := by
  rintro L ⟨hL,hsub⟩
  rcases hL with ⟨P,rfl⟩|⟨x,y,hxy,ht,rfl⟩
  · refine Or.inl ⟨⟨P,?_⟩,rfl⟩
    intro p hp; exact (ordinary_mem_plane _ _).1 (hsub ((mem_geoLineSet _ _).2 hp))
  · have hx:x∈geoPlaneSet A := hsub (Set.mem_insert _ _)
    have hy:y∈geoPlaneSet A := hsub (Set.mem_insert_of_mem _ rfl)
    apply Or.inr
    cases x with
    | inl p => cases y with
      | inl s => simp at ht
      | inr b => exact ⟨(⟨p,(ordinary_mem_plane _ _).1 hx⟩,⟨b,(tag_mem_plane _ _).1 hy⟩),rfl⟩
    | inr b => cases y with
      | inl p => exact ⟨(⟨p,(ordinary_mem_plane _ _).1 hy⟩,⟨b,(tag_mem_plane _ _).1 hx⟩),Set.pair_comm _ _⟩
      | inr c => exact False.elim (hxy (congrArg Sum.inr (tag_unique A ((tag_mem_plane _ _).1 hx) ((tag_mem_plane _ _).1 hy))))

theorem inside_subset_union (A:GeoFlat 2)(H:Finset E)(hH:(H:Set E)=geoPlaneSet A) :
    (familyFinset geoLines).filter (·⊆H) ⊆ ordInside A ∪ pairInside A := by
  rw [family_subfilter,hH,ordInside,pairInside,←family_union]
  exact family_mono (inside_set_subset_union A)

theorem ordinary_plane_line_upper (H:Finset E)(hH:H∈familyFinset (Set.range geoPlaneSet)) :
    ((familyFinset geoLines).filter (·⊆H)).card≤2*q^2+q := by
  rw [mem_familyFinset] at hH
  change ∃ A:GeoFlat 2,geoPlaneSet A=(H:Set E) at hH
  obtain ⟨A,hA⟩ := hH
  have h:=card_le_card (inside_subset_union A H hA.symm)
  have hc:=card_union_le (ordInside A) (pairInside A)
  have hp:=pairInside_card A
  rw [ordInside_card] at hc
  omega

theorem sum_card_eq_mul_generic {α:Type*} (T:Finset (Finset α))(m:ℕ)(h:∀L∈T,L.card=m) :
    (∑ L∈T,(L.card:ℤ))=(T.card:ℤ)*m := by
  calc
    _ = ∑_L∈T,(m:ℤ) := sum_congr rfl (fun L hL=>by rw [h L hL])
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem ordinary_plane_incidence_lower (H:Finset E)(hH:H∈familyFinset (Set.range geoPlaneSet)) :
    (q:ℤ)^3 ≤ 2*((∑L∈(familyFinset geoLines).filter (·⊆H),(L.card:ℤ))-(H.card:ℤ)) := by
  rw [mem_familyFinset] at hH
  change ∃ A:GeoFlat 2,geoPlaneSet A=(H:Set E) at hH
  obtain ⟨A,hA⟩ := hH
  have hs := sum_le_sum_of_subset_of_nonneg (ordInside_subset A H hA.symm) (fun L _ _=>Int.natCast_nonneg L.card)
  have hsum : ∑L∈ordInside A,(L.card:ℤ) = (q:ℤ)*((q:ℤ)^2+q) := by
    rw [sum_card_eq_mul_generic (ordInside A) q (ordInside_member A),ordInside_card]
    push_cast
  rw [hsum] at hs
  have hc:=planeSet_card A
  rw [hA,Set.ncard_coe_finset] at hc
  have hz : (H.card:ℤ)≤(q:ℤ)^2+1 := by exact_mod_cast hc
  norm_num [q] at *
  omega

end
end ChainChar
