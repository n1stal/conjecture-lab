import EcclesCompressionCore

/-! SOURCE-ONLY: complete lower closure, and compatibility of the
one-element deletion for the good original rows across subfamilies. -/
set_option linter.unusedSectionVars false

namespace EcclesDimensionFree
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def MapClosed (B : Family α) (v : Finset α → Finset α) : Prop :=
  ∀ X∈B, v X∈B

theorem press_down_closed (B : Family α) (i : α) :
    MapClosed (pressDown B i) (fun X=>X.erase i) := by
  intro X hX
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
  by_cases h : A.erase i∈B
  · simpa [drop,h] using lower_in_press B i hA
  · have h0 : (A.erase i).erase i=A.erase i := by
      ext j
      simp [Finset.mem_erase]
    simpa [drop,h,h0] using lower_in_press B i hA

theorem press_preserves_map {B : Family α} (i : α) (v : Finset α → Finset α)
    (hc : ∀ X, v (X.erase i)=(v X).erase i) (hB : MapClosed B v) :
    MapClosed (pressDown B i) v := by
  intro X hX
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hX
  by_cases h : A.erase i∈B
  · simp only [drop,ite_eq_left h]
    exact retained_down B i (hB _ hA) ((hc A) ▸ hB _ h)
  · simp only [drop,ite_eq_right h,hc]
    exact lower_in_press B i (hB _ hA)

theorem down_closed_at (B : Family α) (l : List α) {i : α} (hi : i∈l) :
    MapClosed (downImage B l) (fun X=>X.erase i) := by
  induction l with
  | nil=>simp at hi
  | cons j l ih =>
    rw [downImage_cons]
    rcases List.mem_cons.mp hi with hh|hh
    · subst j
      exact press_down_closed _ _
    · exact press_preserves_map j _ (fun X=>by ext z; simp [Finset.mem_erase,and_left_comm]) (ih hh)

theorem final_downset (B : Family α) (l : List α) (hl : ∀ i : α, i∈l) :
    IsLower (downImage B l) := by
  intro X hX Y hY
  have hErase : ∀ S : Finset α, X\S∈downImage B l := by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using hX
    | @insert i S hi ih =>
      have he : X\(insert i S)=(X\S).erase i := by
        ext j
        simp [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,and_left_comm]
      rw [he]
      exact down_closed_at B l (hl i) _ ih
  have he : X\(X\Y)=Y := by
    ext j
    simp only [Finset.mem_sdiff,not_and_or,not_not]
    constructor
    · rintro ⟨h,hh|hh⟩
      · exact (hh h).elim
      · exact hh
    · intro h
      exact ⟨hY h,Or.inr h⟩
  rw [←he]
  exact hErase (X\Y)

private theorem missing_root {B : Family α} (hB : SimplyRooted B)
    {A : Finset α} (hA : A∈B) (i : α) (hm : A.erase i∉B) :
    RootAt B A i := by
  have hi : i∈A := by
    by_contra h
    have he : A.erase i=A := by ext j; simp [h]
    exact hm (he.symm ▸ hA)
  obtain ⟨r,hr⟩ := hB A hA ⟨i,hi⟩
  have he : r=i := by
    by_contra h
    exact hm (hr.2 _ (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨h,hr.1⟩))
  subst r
  exact hr

/-- When the original row lacks any immediate lower neighbour, its
compression either stays fixed or removes that unique missing direction.
This is the precise content used from Eccles Lemma 4.6. -/
theorem unique_missing_direction {B : Family α} (hB : SimplyRooted B)
    (l : List α) {A : Finset α} (hA : A∈B) {r : α} (hm : A.erase r∉B) :
    (downTracked B l A=A ∧ RootAt (downImage B l) A r) ∨
      downTracked B l A=A.erase r := by
  have hr := missing_root hB hA r hm
  induction l with
  | nil => exact Or.inl ⟨rfl,by simpa using hr⟩
  | cons i l ih =>
    rcases ih with ⟨hfix,hroot⟩|hshift
    · by_cases hir : i=r
      · subst i
        by_cases hlow : A.erase r∈downImage B l
        · have hcone := new_row_cone hB l hlow hm
          have hkeep : downTracked B (r::l) A=A := by
            change drop (downImage B l) r (downTracked B l A)=A
            rw [hfix]
            simp [drop,hlow]
          refine Or.inl ⟨hkeep,?_⟩
          rw [downImage_cons]
          refine ⟨hr.1,?_⟩
          intro Y hY hri
          have hy := hroot.2 Y hY hri
          have hel : Y.erase r⊆A.erase r := by
            intro j hj
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hj).1,hY (Finset.mem_erase.mp hj).2⟩
          exact retained_down _ _ hy (hcone _ hel)
        · apply Or.inr
          change drop (downImage B l) r (downTracked B l A)=A.erase r
          rw [hfix]
          simp [drop,hlow]
      · have hkeep : downTracked B (i::l) A=A := by
          change drop (downImage B l) i (downTracked B l A)=A
          rw [hfix]
          exact drop_of_root_other hroot (Ne.symm hir)
        refine Or.inl ⟨hkeep,?_⟩
        rw [downImage_cons]
        exact root_preserved_other hroot (Ne.symm hir)
    · have hne : downTracked B l A≠A := by
        rw [hshift]
        intro he
        exact hm (he.symm ▸ hA)
      have hcone := (changed_one_cone hB l hA hne).2
      have hlow : (downTracked B l A).erase i∈downImage B l :=
        hcone _ (Finset.erase_subset _ _)
      apply Or.inr
      change drop (downImage B l) i (downTracked B l A)=A.erase r
      rw [show drop (downImage B l) i (downTracked B l A)=downTracked B l A by simp [drop,hlow]]
      exact hshift

theorem fixed_monotone {B C : Family α} (hsub : B⊆C) (l : List α)
    {A : Finset α} (hA : A∈B) (hfix : downTracked B l A=A) :
    downTracked C l A=A := by
  induction l with
  | nil =>rfl
  | cons i l ih =>
    have hOld : downTracked B l A=A := by
      apply Finset.Subset.antisymm (downTracked_sub B l A)
      have hsubOld : downTracked B (i::l) A⊆downTracked B l A :=
        drop_sub (downImage B l) i (downTracked B l A)
      simpa only [hfix] using hsubOld
    have hOldC := ih hOld
    have hA' : A∈downImage B l := hOld ▸ down_original_mem l hA
    have hD : drop (downImage B l) i A=A := by
      change drop (downImage B l) i (downTracked B l A)=A at hfix
      simpa [hOld] using hfix
    have hlow := (drop_fixed_iff (downImage B l) i hA').mp hD
    have hlowC := downImage_monotone hsub l hlow
    change drop (downImage C l) i (downTracked C l A)=A
    rw [hOldC]
    simp [drop,hlowC]

def GoodRow (B : Family α) (l : List α) (A : Finset α) : Prop :=
  ¬FullShadow B A ∧ downTracked B l A≠A

/-- Good rows (neither full shadow nor fixed) have the same tracked
compression in every simply rooted subfamily containing the row. -/
theorem good_compatibility {B C : Family α} (hB : SimplyRooted B)
    (hC : SimplyRooted C) (hsub : C⊆B) (l : List α)
    {A : Finset α} (hA : A∈C) (hg : GoodRow B l A) :
    downTracked C l A=downTracked B l A := by
  classical
  have hm : ∃ i∈A, A.erase i∉B := by
    by_contra! h
    apply hg.1
    exact h
  obtain ⟨i,hi,hm⟩ := hm
  have hmC : A.erase i∉C := fun h=>hm (hsub h)
  have hneC : downTracked C l A≠A := by
    intro he
    exact hg.2 (fixed_monotone hsub l hA he)
  rcases unique_missing_direction hB l (hsub hA) hm with hh|hh
  · exact (hg.2 hh.1).elim
  rcases unique_missing_direction hC l hA hmC with hc|hc
  · exact (hneC hc.1).elim
  exact hc.trans hh.symm

#print axioms final_downset
#print axioms unique_missing_direction
#print axioms good_compatibility
end EcclesDimensionFree
