import EcclesCombinatorialDefinitions
import Mathlib.Combinatorics.SetFamily.Compression.Down

/-! SOURCE-ONLY reconstruction of ordinary downward compression of simply
rooted families, including the pointwise one-deletion theorem. Not compiled. -/

set_option linter.unusedSectionVars false

namespace EcclesDimensionFree
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def drop (B : Family α) (i : α) (A : Finset α) : Finset α :=
  if A.erase i ∈ B then A else A.erase i

def pressDown (B : Family α) (i : α) : Family α := B.image (drop B i)

private theorem erase_of_absent {A : Finset α} {i : α} (h : i∉A) :
    A.erase i=A := by
  ext j
  constructor
  · exact fun hj=>(Finset.mem_erase.mp hj).2
  · intro hj
    exact Finset.mem_erase.mpr ⟨fun e=>h (e ▸ hj),hj⟩

private theorem erase_insert_of_absent {A : Finset α} {i : α} (h : i∉A) :
    (insert i A).erase i=A := by
  ext j
  simp [h]

theorem drop_sub (B : Family α) (i : α) (A : Finset α) : drop B i A⊆A := by
  unfold drop
  split
  · exact fun _ h=>h
  · exact Finset.erase_subset _ _

theorem drop_fixed_iff (B : Family α) (i : α) {A : Finset α} (hA : A∈B) :
    drop B i A=A ↔ A.erase i∈B := by
  by_cases h : A.erase i∈B
  · simp [drop,h]
  · constructor
    · intro he
      have he' : A.erase i=A := by simpa [drop,h] using he
      exact (h (he'.symm ▸ hA)).elim
    · exact fun hh=>(h hh).elim

theorem drop_injOn (B : Family α) (i : α) :
    Set.InjOn (drop B i) (↑B : Set (Finset α)) := by
  intro A hA C hC he
  by_cases ha : A.erase i∈B <;> by_cases hc : C.erase i∈B
  · simpa [drop,ha,hc] using he
  · simp only [drop,ite_eq_left ha,ite_eq_right hc] at he
    exact (hc (he ▸ hA)).elim
  · simp only [drop,ite_eq_right ha,ite_eq_left hc] at he
    exact (ha (he.symm ▸ hC)).elim
  · have hiA : i∈A := by
      by_contra h
      exact ha ((erase_of_absent h).symm ▸ hA)
    have hiC : i∈C := by
      by_contra h
      exact hc ((erase_of_absent h).symm ▸ hC)
    simp only [drop,ite_eq_right ha,ite_eq_right hc] at he
    simpa [Finset.insert_erase hiA,Finset.insert_erase hiC] using congrArg (insert i) he

theorem lower_in_press (B : Family α) (i : α) {A : Finset α} (hA : A∈B) :
    A.erase i∈pressDown B i := by
  by_cases h : A.erase i∈B
  · refine Finset.mem_image.mpr ⟨A.erase i,h,?_⟩
    simp [drop,h]
  · exact Finset.mem_image.mpr ⟨A,hA,by simp [drop,h]⟩

theorem retained_down (B : Family α) (i : α) {A : Finset α}
    (hA : A∈B) (h : A.erase i∈B) : A∈pressDown B i :=
  Finset.mem_image.mpr ⟨A,hA,by simp [drop,h]⟩

theorem press_absent_iff (B : Family α) (i : α) {X : Finset α} (hi : i∉X) :
    X∈pressDown B i ↔ X∈B ∨ insert i X∈B := by
  constructor
  · intro hX
    obtain ⟨A,hA,he⟩ := Finset.mem_image.mp hX
    by_cases h : A.erase i∈B
    · exact Or.inl ((by simpa [drop,h] using he : A=X) ▸ hA)
    · have hax : A.erase i=X := by simpa [drop,h] using he
      have hiA : i∈A := by
        by_contra nh
        exact h ((erase_of_absent nh).symm ▸ hA)
      exact Or.inr (by rw [←hax,Finset.insert_erase hiA];exact hA)
  · rintro (hX|hX)
    · exact retained_down B i hX ((erase_of_absent hi).symm ▸ hX)
    · simpa [erase_insert_of_absent hi] using lower_in_press B i hX

theorem press_present_iff (B : Family α) (i : α) {X : Finset α} (hi : i∈X) :
    X∈pressDown B i ↔ X∈B ∧ X.erase i∈B := by
  constructor
  · intro hX
    obtain ⟨A,hA,he⟩ := Finset.mem_image.mp hX
    by_cases h : A.erase i∈B
    · have hax : A=X := by simpa [drop,h] using he
      rw [←hax]
      exact ⟨hA,h⟩
    · have hax : A.erase i=X := by simpa [drop,h] using he
      exfalso
      rw [←hax] at hi
      simp at hi
  · rintro ⟨hX,h⟩
    exact retained_down B i hX h

theorem press_monotone {B C : Family α} (h : B⊆C) (i : α) :
    pressDown B i⊆pressDown C i := by
  intro X hX
  by_cases hi : i∈X
  · obtain ⟨hx,he⟩ := (press_present_iff B i hi).mp hX
    exact (press_present_iff C i hi).mpr ⟨h hx,h he⟩
  · rcases (press_absent_iff B i hi).mp hX with hh|hh
    · exact (press_absent_iff C i hi).mpr (Or.inl (h hh))
    · exact (press_absent_iff C i hi).mpr (Or.inr (h hh))

/-- A row's rooted interval survives compression in any direction other
than its root, because every erased row still contains that root. -/
theorem root_preserved_other {B : Family α} {A : Finset α} {r i : α}
    (hr : RootAt B A r) (hri : r≠i) : RootAt (pressDown B i) A r := by
  refine ⟨hr.1,?_⟩
  intro Y hY hrY
  have hy : Y∈B := hr.2 Y hY hrY
  have he : Y.erase i∈B := hr.2 _ ((Finset.erase_subset i Y).trans hY)
    (Finset.mem_erase.mpr ⟨hri,hrY⟩)
  exact retained_down B i hy he

theorem drop_of_root_other {B : Family α} {A : Finset α} {r i : α}
    (hr : RootAt B A r) (hri : r≠i) : drop B i A=A := by
  have he : A.erase i∈B := hr.2 _ (Finset.erase_subset _ _)
    (Finset.mem_erase.mpr ⟨hri,hr.1⟩)
  simp [drop,he]

/-- Shifting a rooted row certifies the entire lower cone of its new row. -/
theorem shifted_cone {B : Family α} (hB : SimplyRooted B) (i : α)
    {A : Finset α} (hA : A∈B) (hmiss : A.erase i∉B) :
    ∀ Y⊆A.erase i, Y∈pressDown B i := by
  have hiA : i∈A := by
    by_contra h
    exact hmiss ((erase_of_absent h).symm ▸ hA)
  obtain ⟨r,hr⟩ := hB A hA ⟨i,hiA⟩
  have hre : r=i := by
    by_contra h
    exact hmiss (hr.2 _ (Finset.erase_subset _ _)
      (Finset.mem_erase.mpr ⟨h,hr.1⟩))
  subst r
  intro Y hY
  have hyi : i∉Y := fun h=>(Finset.mem_erase.mp (hY h)).1 rfl
  have hs : insert i Y⊆A := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hh
    · exact hiA
    · exact (Finset.mem_erase.mp (hY hh)).2
  exact (press_absent_iff B i hyi).mpr
    (Or.inr (hr.2 _ hs (by simp)))

theorem full_cone_persists {B : Family α} {A : Finset α}
    (h : ∀ Y⊆A, Y∈B) (i : α) : ∀Y⊆A, Y∈pressDown B i := by
  intro Y hY
  exact retained_down B i (h Y hY) (h _ ((Finset.erase_subset _ _).trans hY))

theorem press_rooted {B : Family α} (hB : SimplyRooted B) (i : α) :
    SimplyRooted (pressDown B i) := by
  intro X hX hne
  by_cases hi : i∈X
  · obtain ⟨hx,hlo⟩ := (press_present_iff B i hi).mp hX
    obtain ⟨r,hr⟩ := hB X hx hne
    by_cases hri : r=i
    · subst r
      by_cases hlne : (X.erase i).Nonempty
      · obtain ⟨s,hs⟩ := hB (X.erase i) hlo hlne
        have hsi : s≠i := (Finset.mem_erase.mp hs.1).1
        refine ⟨s,⟨(Finset.mem_erase.mp hs.1).2,?_⟩⟩
        intro Y hY hsY
        by_cases hyi : i∈Y
        · have hy : Y∈B := hr.2 Y hY hyi
          have hel : Y.erase i⊆X.erase i := by
            intro j hj
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hY (Finset.mem_erase.mp hj).2⟩
          exact (press_present_iff B i hyi).mpr
            ⟨hy,hs.2 _ hel (Finset.mem_erase.mpr ⟨hsi,hsY⟩)⟩
        · have hel : Y⊆X.erase i := by
            intro j hj
            exact Finset.mem_erase.mpr ⟨fun e=>hyi (e ▸ hj),hY hj⟩
          exact (press_absent_iff B i hyi).mpr (Or.inl (hs.2 Y hel hsY))
      · have hl : X.erase i=∅ := Finset.not_nonempty_iff_eq_empty.mp hlne
        have hxone : X={i} := by
          rw [←Finset.insert_erase hi,hl]
          simp
        refine ⟨i,⟨hi,?_⟩⟩
        intro Y hY hy
        have he : Y=X := by
          rw [hxone] at hY ⊢
          exact Finset.Subset.antisymm hY (Finset.singleton_subset_iff.mpr hy)
        exact he.symm ▸ hX
    · exact ⟨r,root_preserved_other hr hri⟩
  · rcases (press_absent_iff B i hi).mp hX with hx|hu
    · obtain ⟨r,hr⟩ := hB X hx hne
      have hri : r≠i := fun e=>hi (e ▸ hr.1)
      exact ⟨r,root_preserved_other hr hri⟩
    · by_cases hx : X∈B
      · obtain ⟨r,hr⟩ := hB X hx hne
        exact ⟨r,root_preserved_other hr (fun e=>hi (e ▸ hr.1))⟩
      · obtain ⟨r,hr⟩ := hne
        refine ⟨r,⟨hr,?_⟩⟩
        intro Y hY _
        have hh : (insert i X).erase i∉B := by
          simpa [erase_insert_of_absent hi] using hx
        have hcone := shifted_cone hB i hu hh
        exact hcone Y (by simpa [erase_insert_of_absent hi] using hY)

-- Track the tail of a coordinate list first, as in FRRising.
def downTracked (B : Family α) : List α→Finset α→Finset α
  | [], A=>A
  | i::l,A=>drop (B.image (downTracked B l)) i (downTracked B l A)

def downImage (B : Family α) (l : List α) : Family α := B.image (downTracked B l)

@[simp] theorem downImage_nil (B : Family α) : downImage B []=B := by
  ext X
  simp [downImage,downTracked]

theorem downImage_cons (B : Family α) (i : α) (l : List α) :
    downImage B (i::l)=pressDown (downImage B l) i := by
  simp only [downImage,pressDown,Finset.image_image]
  rfl

theorem down_original_mem {B : Family α} (l : List α) {A : Finset α} (hA : A∈B) :
    downTracked B l A∈downImage B l := Finset.mem_image.mpr ⟨A,hA,rfl⟩

theorem downTracked_sub (B : Family α) (l : List α) (A : Finset α) :
    downTracked B l A⊆A := by
  induction l with
  | nil => exact fun _ h=>h
  | cons i l ih => exact (drop_sub _ _ _).trans ih

theorem downImage_rooted {B : Family α} (hB : SimplyRooted B) (l : List α) :
    SimplyRooted (downImage B l) := by
  induction l with
  | nil =>simpa using hB
  | cons i l ih=>rw [downImage_cons];exact press_rooted ih i

theorem downImage_monotone {B C : Family α} (h : B⊆C) (l : List α) :
    downImage B l⊆downImage C l := by
  induction l with
  | nil =>simpa using h
  | cons i l ih=>rw [downImage_cons,downImage_cons];exact press_monotone ih i

theorem downTracked_injOn (B : Family α) (l : List α) :
    Set.InjOn (downTracked B l) (↑B : Set (Finset α)) := by
  induction l with
  | nil => intro A _ C _ h; exact h
  | cons i l ih =>
    intro A hA C hC h
    apply ih hA hC
    exact drop_injOn (downImage B l) i (down_original_mem l hA) (down_original_mem l hC) h

theorem downImage_card (B : Family α) (l : List α) : (downImage B l).card=B.card :=
  Finset.card_image_of_injOn (downTracked_injOn B l)

/-- A changed row has lost exactly one original coordinate and its
entire new lower cone lies in the current compressed family. -/
theorem changed_one_cone {B : Family α} (hB : SimplyRooted B)
    (l : List α) {A : Finset α} (hA : A∈B)
    (hneq : downTracked B l A≠A) :
    (∃ i∈A, downTracked B l A=A.erase i) ∧
      ∀Y⊆downTracked B l A, Y∈downImage B l := by
  induction l with
  | nil => exact (hneq rfl).elim
  | cons i l ih =>
    rw [downImage_cons]
    by_cases hOld : downTracked B l A=A
    · have hmiss : A.erase i∉downImage B l := by
        intro h
        apply hneq
        change drop (downImage B l) i (downTracked B l A)=A
        rw [hOld]
        simp [drop,h]
      have hiA : i∈A := by
        by_contra h
        exact hmiss ((erase_of_absent h).symm ▸ (hOld ▸ down_original_mem l hA))
      have he : downTracked B (i::l) A=A.erase i := by
        change drop (downImage B l) i (downTracked B l A)=A.erase i
        rw [hOld]
        simp [drop,hmiss]
      refine ⟨⟨i,hiA,he⟩,?_⟩
      rw [he]
      exact shifted_cone (downImage_rooted hB l) i (hOld ▸ down_original_mem l hA) hmiss
    · obtain ⟨hh,hcone⟩ := ih hOld
      have hret : (downTracked B l A).erase i∈downImage B l :=
        hcone _ (Finset.erase_subset _ _)
      have he : downTracked B (i::l) A=downTracked B l A := by
        change drop (downImage B l) i (downTracked B l A)=downTracked B l A
        simp [drop,hret]
      rw [he]
      exact ⟨hh,full_cone_persists hcone i⟩

theorem new_row_cone {B : Family α} (hB : SimplyRooted B) (l : List α)
    {X : Finset α} (hx : X∈downImage B l) (hn : X∉B) :
    ∀Y⊆X, Y∈downImage B l := by
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
  exact (changed_one_cone hB l hA (fun e=>hn (e.symm ▸ hA))).2

#print axioms downTracked_injOn
#print axioms changed_one_cone
end EcclesDimensionFree
