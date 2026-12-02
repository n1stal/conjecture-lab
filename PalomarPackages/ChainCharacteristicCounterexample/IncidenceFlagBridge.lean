module
public import IncidenceFlats
public import ChainFlags
@[expose] public section

namespace ChainChar
open Finset
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {Ls Hs : Set (Set E)} (D : LWW.Incidence4 Ls Hs)

theorem mem_rankFlats_actual (M : Matroid E) (r : ℕ) (F : Finset E) :
    F ∈ rankFlats M r ↔ M.IsFlat (↑F:Set E) ∧ M.eRk (↑F:Set E) = r := by
  rw [mem_rankFlats]
  have hc : cl M F=F ↔ M.IsFlat (↑F:Set E) := by
    rw [Matroid.isFlat_iff_closure_eq]
    constructor
    · intro h
      rw [←coe_cl,h]
    · intro h
      apply Finset.coe_injective
      rwa [coe_cl]
  rw [hc]
  apply and_congr_right
  intro _
  unfold rk
  have hnt : M.eRk (↑F:Set E) ≠ ⊤ := ne_of_lt ((M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top)
  constructor
  · intro h
    rw [← ENat.natCast_toNat hnt,h]
  · intro h
    simp [h]

noncomputable def familyFinset (S : Set (Set E)) : Finset (Finset E) := by
  classical
  exact univ.filter (fun F => (↑F:Set E) ∈ S)

omit [DecidableEq E] in
@[simp] theorem mem_familyFinset (S : Set (Set E)) (F : Finset E) :
    F ∈ familyFinset S ↔ (↑F:Set E) ∈ S := by
  classical
  simp [familyFinset]

theorem incidence_rankFlats_one :
    rankFlats (LWW.incidenceMatroid D) 1 = univ.image (fun e:E => ({e}:Finset E)) := by
  ext F
  rw [mem_rankFlats_actual,Nat.cast_one,LWW.incidence_flat_one D]
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    apply coe_injective
    simpa using ha.symm
  · rintro ⟨a,rfl⟩
    exact ⟨a,by simp⟩

theorem incidence_rankFlats_two :
    rankFlats (LWW.incidenceMatroid D) 2 = familyFinset Ls := by
  ext F
  rw [mem_rankFlats_actual,Nat.cast_ofNat,LWW.incidence_flat_two D,mem_familyFinset]

theorem incidence_rankFlats_three :
    rankFlats (LWW.incidenceMatroid D) 3 = familyFinset Hs := by
  ext F
  rw [mem_rankFlats_actual,Nat.cast_ofNat,LWW.incidence_flat_three D,mem_familyFinset]

omit [Fintype E] [DecidableEq E] in
theorem singleton_injective : Function.Injective (fun e:E => ({e}:Finset E)) := by
  intro a b hab
  simpa using hab

theorem incidence_point_count :
    flatCount (LWW.incidenceMatroid D) 1 = Fintype.card E := by
  unfold flatCount
  rw [incidence_rankFlats_one D,card_image_of_injective _ singleton_injective]
  simp

theorem incidence_point_filter (G : Finset E) :
    (rankFlats (LWW.incidenceMatroid D) 1).filter (· ⊆ G) =
      G.image (fun e:E => ({e}:Finset E)) := by
  rw [incidence_rankFlats_one D]
  ext F
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨a,by simpa using h,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,by simpa using ha⟩

theorem incidence_point_filter_card (G : Finset E) :
    ((rankFlats (LWW.incidenceMatroid D) 1).filter (· ⊆ G)).card = G.card := by
  rw [incidence_point_filter D G,card_image_of_injective _ singleton_injective]

noncomputable def familyEquiv (S : Set (Set E)) :
    {F : Finset E // F ∈ familyFinset S} ≃ S where
  toFun F := ⟨(↑F.val : Set E),(mem_familyFinset S F.val).1 F.property⟩
  invFun L := ⟨(Set.toFinite L.val).toFinset,(mem_familyFinset S (Set.toFinite L.val).toFinset).2 (by simpa only [Set.Finite.coe_toFinset] using L.property)⟩
  left_inv F := by ext; simp
  right_inv L := by ext; simp

omit [DecidableEq E] in
theorem family_card (S : Set (Set E)) : (familyFinset S).card = Nat.card S := by
  rw [← Nat.card_congr (familyEquiv S),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem familyFinset_subset_iff (S : Set (Set E)) (G F : Finset E) :
    F ∈ (familyFinset S).filter (· ⊆ G) ↔ (↑F:Set E)∈S ∧ (↑F:Set E)⊆(↑G:Set E) := by
  simp

theorem family_subfilter (S : Set (Set E)) (G : Finset E) :
    (familyFinset S).filter (· ⊆ G) = familyFinset {F | F∈S ∧ F⊆(↑G:Set E)} := by
  ext F
  simp

theorem family_subfilter_card (S : Set (Set E)) (G : Finset E) :
    ((familyFinset S).filter (· ⊆ G)).card = Nat.card {F : Set E // F∈S ∧ F⊆(↑G:Set E)} := by
  rw [family_subfilter,family_card]
  rfl

#print axioms incidence_rankFlats_one
#print axioms incidence_rankFlats_two
#print axioms incidence_rankFlats_three
#print axioms family_subfilter_card
end ChainChar
