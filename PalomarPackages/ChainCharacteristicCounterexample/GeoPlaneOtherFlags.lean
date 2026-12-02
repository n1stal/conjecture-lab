module
public import GeoPlaneRank
public import IncidenceFlagBridge
public import Mathlib.Data.Fintype.Option
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

abbrev ContainedGeoLines (H:Set E) := {L:Set E//L∈geoLines ∧ L⊆H}

def verticalContained (A:GeoFlat 1)(b:K) :
  Option (A.val:Set V) → ContainedGeoLines (verticalSet A b)
  | none => ⟨geoLineSet A,Or.inl ⟨A,rfl⟩,Set.subset_union_left⟩
  | some p => ⟨{Sum.inl p.val,Sum.inr b},
      Or.inr ⟨_,_,by simp,Or.inr ⟨_,rfl⟩,rfl⟩,
      by intro x hx; rcases hx with rfl|rfl <;> simp⟩

theorem verticalContained_surj (A:GeoFlat 1)(b:K) :
    Function.Surjective (verticalContained A b) := by
  rintro ⟨L,hL,hsub⟩
  rcases hL with ⟨B,rfl⟩|⟨x,y,hxy,ht,rfl⟩
  · have hBA : B.val≤A.val := by
      intro p hp
      exact (ordinary_mem_vertical A b p).mp (hsub ((mem_geoLineSet B p).mpr hp))
    exact ⟨none,Subtype.ext (congrArg geoLineSet (geo_eq_of_le hBA).symm)⟩
  · have hx : x∈verticalSet A b := hsub (by simp)
    have hy : y∈verticalSet A b := hsub (by simp)
    cases x with
    | inl p =>
      cases y with
      | inl p' => simp at ht
      | inr c =>
        have hc : c=b := (tag_mem_vertical A b c).mp hy
        subst c
        exact ⟨some ⟨p,(ordinary_mem_vertical A b p).mp hx⟩,rfl⟩
    | inr c =>
      have hc : c=b := (tag_mem_vertical A b c).mp hx
      subst c
      cases y with
      | inl p =>
        refine ⟨some ⟨p,(ordinary_mem_vertical A b p).mp hy⟩,?_⟩
        apply Subtype.ext
        exact Set.pair_comm _ _
      | inr c =>
        have hc : c=b := (tag_mem_vertical A b c).mp hy
        subst c
        exact False.elim (hxy rfl)

theorem vertical_plane_lines_le (A:GeoFlat 1)(b:K)(H:Finset E)
    (hH:(H:Set E)=verticalSet A b) :
    ((familyFinset geoLines).filter (·⊆H)).card≤q+1 := by
  rw [family_subfilter_card,hH]
  have h := Nat.card_le_card_of_surjective _ (verticalContained_surj A b)
  let := Fintype.ofFinite (A.val:Set V)
  have ho : Nat.card (Option (A.val:Set V))=q+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,geo_card,pow_one]
  exact h.trans_eq ho

theorem small_plane_lines_le (H:Finset E)(hH:H.card=3) :
    ((familyFinset geoLines).filter (·⊆H)).card≤3 := by
  have hsub : (familyFinset geoLines).filter (·⊆H) ⊆ H.powersetCard 2 := by
    intro L hL
    rw [familyFinset_subset_iff] at hL
    have h : (L:Set E)∈geoLines ∧ (L:Set E)⊆(H:Set E) := hL
    have hsz : L.card≤3 := by
      exact (card_le_card (Finset.coe_subset.mp h.2)).trans_eq hH
    rcases h.1 with ⟨A,ha⟩|⟨x,y,hxy,_,he⟩
    · have hcard : L.card=q := by
        rw [←Set.ncard_coe_finset,←ha,geoLine_card]
      norm_num [q] at hcard
      omega
    · have hcard : L.card=2 := by
        rw [←Set.ncard_coe_finset,he,Set.ncard_pair hxy]
      exact mem_powersetCard.mpr ⟨Finset.coe_subset.mp h.2,hcard⟩
  exact (card_le_card hsub).trans_eq (by rw [card_powersetCard,hH]; decide)

section
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {Ls Hs : Set (Set α)}

theorem plane_card_le_sum_generic (D:LWW.Incidence4 Ls Hs)
    (H:Finset α)(hH:H∈familyFinset Hs) :
    H.card≤∑ L∈(familyFinset Ls).filter (·⊆H),L.card := by
  classical
  rw [mem_familyFinset] at hH
  obtain ⟨I,hIH,hI,_⟩ := D.plane_triple _ hH
  have hc : 3≤H.card := by
    have h:=Set.ncard_le_ncard hIH
    simpa [hI] using h
  let Fs := (familyFinset Ls).filter (·⊆H)
  have hsub : H⊆Fs.biUnion id := by
    intro x hx
    obtain ⟨y,hy,hn⟩ : ∃y∈H,x≠y := by
      by_contra! h
      have hh : H⊆{x} := by intro y hy; exact mem_singleton.mpr (h y hy).symm
      have hle := card_le_card hh
      simp at hle
      omega
    obtain ⟨L,hL,_⟩ := D.line_exists x y hn
    have hLH : L⊆(H:Set α) :=
      D.plane_closed (H:Set α) hH L hL.1 x y hn hx hy hL.2.1 hL.2.2
    let LF := (Set.toFinite L).toFinset
    have hm : LF∈Fs := by
      apply (familyFinset_subset_iff _ _ _).mpr
      simpa [LF] using And.intro hL.1 hLH
    exact mem_biUnion.mpr ⟨LF,hm,by simpa [LF] using hL.2.1⟩
  exact (card_le_card hsub).trans card_biUnion_le

theorem plane_card_le_sum_generic_int (D:LWW.Incidence4 Ls Hs)
    (H:Finset α)(hH:H∈familyFinset Hs) :
    0≤(∑ L∈(familyFinset Ls).filter (·⊆H),(L.card:ℤ))-(H.card:ℤ) := by
  have h := plane_card_le_sum_generic D H hH
  exact sub_nonneg.mpr (by exact_mod_cast h)
end

#print axioms vertical_plane_lines_le
#print axioms small_plane_lines_le
#print axioms plane_card_le_sum_generic_int
end
end ChainChar
