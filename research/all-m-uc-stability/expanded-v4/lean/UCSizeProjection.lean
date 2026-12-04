import FRRising

/-! Source prepared for guarded replay. Actual finite families, original rising
rows and literal coordinate projections. No numerical or stability hypotheses. -/
namespace UCSizeStability
open Finset FalgasRavry
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

def upperMissing (F : Family α) (l : List α) (A : Finset α) : Finset α :=
  univ \ tracked F l A

def projected (F : Family α) (J : Finset α) : Family α :=
  F.image (fun A => A ∩ J)

def goodRows (F : Family α) (l : List α) (J : Finset α) : Family α :=
  F.filter (fun A => upperMissing F l A ⊆ J)

omit [Fintype α] in
theorem projected_unionClosed {F : Family α} (hF : UnionClosed F) (J : Finset α) :
    UnionClosed (projected F J) := by
  intro A hA B hB
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hB
  refine mem_image.mpr ⟨X∪Y,hF X hX Y hY,?_⟩
  ext i
  simp only [mem_inter,mem_union]
  tauto

private theorem good_project_le {F : Family α} {l : List α} {J A B : Finset α}
    (hb : upperMissing F l B ⊆ J) (he : A∩J = B∩J) : A ⊆ tracked F l B := by
  intro i hi
  by_cases hJ : i∈J
  · have hh : i∈B∩J := he ▸ mem_inter.mpr ⟨hi,hJ⟩
    exact tracked_extends F l B (mem_inter.mp hh).1
  · by_contra hn
    exact hJ (hb (mem_sdiff.mpr ⟨mem_univ _,hn⟩))

theorem good_projection_injective {F : Family α} (hF : UnionClosed F)
    (l : List α) (J : Finset α) :
    Set.InjOn (fun A : Finset α => A∩J) (↑(goodRows F l J) : Set (Finset α)) := by
  intro A hA B hB h
  obtain ⟨ha,ga⟩ := mem_filter.mp hA
  obtain ⟨hb,gb⟩ := mem_filter.mp hB
  exact Subset.antisymm
    (tracked_reflects hF hb ha l (good_project_le gb h))
    (tracked_reflects hF ha hb l (good_project_le ga h.symm))

theorem good_card_le_projected {F : Family α} (hF : UnionClosed F)
    (l : List α) (J : Finset α) : (goodRows F l J).card ≤ (projected F J).card := by
  let H := goodRows F l J
  have hin : H.image (fun A=>A∩J) ⊆ projected F J := by
    intro X hX
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
    exact mem_image.mpr ⟨A,(mem_filter.mp hA).1,rfl⟩
  calc H.card = (H.image (fun A=>A∩J)).card :=
          (card_image_of_injOn (good_projection_injective hF l J)).symm
       _ ≤ _ := card_le_card hin

omit [Fintype α] in
/-- A tracked original row can acquire only coordinates processed so far. -/
theorem tracked_new_mem (F : Family α) (l : List α) (A : Finset α) {i : α}
    (hi : i∈tracked F l A) : i∈A ∨ i∈l := by
  induction l with
  | nil => exact Or.inl hi
  | cons j l ih =>
    have hh : i∈tracked F l A ∨ i=j := by
      change i∈rise _ j (tracked F l A) at hi
      unfold rise at hi
      split at hi
      · exact Or.inl hi
      · exact (mem_insert.mp hi).elim Or.inr Or.inl
    rcases hh with old | rfl
    · rcases ih old with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact Or.inr (List.mem_cons_self)

omit [Fintype α] in
/-- The list in FRRising is processed tail first. -/
theorem tracked_suffix_le (F : Family α) (l r : List α) (A : Finset α) :
    tracked F r A ⊆ tracked F (l++r) A := by
  induction l with
  | nil => exact Subset.rfl
  | cons i l ih => exact ih.trans (rise_contains _ _ _)

private theorem unchanged_inside (F : Family α) (J A : Finset α) :
    tracked F (univ\J).toList A ∩ J = A∩J := by
  ext i
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := mem_inter.mp h
    rcases tracked_new_mem F _ A hi with old | ext
    · exact mem_inter.mpr ⟨old,hj⟩
    · have hm : i∈(univ\J) := by simpa only [mem_toList] using ext
      exact ((mem_sdiff.mp hm).2 hj).elim
  · intro h
    exact mem_inter.mpr ⟨tracked_extends F _ A (mem_inter.mp h).1,(mem_inter.mp h).2⟩

private theorem insert_outside_all (F : Family α) (J X S : Finset α)
    (hX : X∈imageAt F (univ\J).toList) (hS : S⊆univ\J) :
    X∪S∈imageAt F (univ\J).toList := by
  induction S using Finset.induction_on with
  | empty => simpa using hX
  | @insert i S _ ih =>
    have hi : i∈(univ\J).toList := by simpa only [mem_toList] using hS (mem_insert_self _ _)
    have hp : S⊆univ\J := fun _ j=>hS (mem_insert_of_mem j)
    rw [union_insert]
    exact final_up_at F _ hi _ (ih hp)

def exteriorFirstOrder (J : Finset α) := J.toList ++ (univ\J).toList

/-- Top-exterior original representatives project bijectively onto the actual
projected family even though the first EKL localization used another rise. -/
theorem exterior_good_images {F : Family α} (J : Finset α) :
    (goodRows F (exteriorFirstOrder J) J).image (fun A=>A∩J) = projected F J := by
  ext X
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨A,(mem_filter.mp hA).1,rfl⟩
  · intro h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    let V := tracked F (univ\J).toList A
    have hV : V∈imageAt F (univ\J).toList := original_into _ hA
    have hT := insert_outside_all F J V (univ\J) hV Subset.rfl
    obtain ⟨R,hR,he⟩ := mem_image.mp hT
    have hin : upperMissing F (exteriorFirstOrder J) R ⊆ J := by
      intro i hi
      by_contra hJ
      have hx : i∈tracked F (univ\J).toList R := by
        rw [he]
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hJ⟩)
      exact (mem_sdiff.mp hi).2 (tracked_suffix_le F J.toList _ R hx)
    refine mem_image.mpr ⟨R,mem_filter.mpr ⟨hR,hin⟩,?_⟩
    calc R∩J = tracked F (univ\J).toList R∩J := (unchanged_inside F J R).symm
         _ = V∩J := by rw [he]; ext i; simp [V]; tauto
         _ = A∩J := unchanged_inside F J A

theorem exterior_good_card {F : Family α} (hF : UnionClosed F) (J : Finset α) :
    (goodRows F (exteriorFirstOrder J) J).card=(projected F J).card := by
  rw [←exterior_good_images (F:=F) J]
  exact (card_image_of_injOn (good_projection_injective hF _ _)).symm

#print axioms exterior_good_card
end
end UCSizeStability
