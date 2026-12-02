module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Push
@[expose] public section

namespace ForkFamily

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
def comp {n : ℕ} (A B : Finset (Fin n)) : Prop := A ⊆ B ∨ B ⊆ A

def forkFree {n : ℕ} (F : Fam n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, comp A B → comp B C → comp A C

def saturated {n : ℕ} (F : Fam n) : Prop :=
  forkFree F ∧ ∀ X, X ∉ F → ¬ forkFree (insert X F)

/-- Exclusion of the two three-point dual forks, with strict containments implicit. -/
def hasFork {n : ℕ} (F : Fam n) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F,
    ¬ comp A C ∧ ((A ⊆ B ∧ C ⊆ B) ∨ (B ⊆ A ∧ B ⊆ C))

theorem forkFree_iff {n : ℕ} (F : Fam n) : forkFree F ↔ ¬ hasFork F := by
  constructor
  · intro h ⟨A,hA,B,hB,C,hC,hAC,hh⟩
    apply hAC
    rcases hh with ⟨hAB,hCB⟩ | ⟨hBA,hBC⟩
    · exact h A hA B hB C hC (Or.inl hAB) (Or.inr hCB)
    · exact h A hA B hB C hC (Or.inr hBA) (Or.inl hBC)
  · intro h A hA B hB C hC hAB hBC
    by_contra hAC
    apply h
    refine ⟨A,hA,B,hB,C,hC,hAC,?_⟩
    rcases hAB with hAB|hBA <;> rcases hBC with hBC|hCB
    · exact False.elim (hAC (Or.inl (hAB.trans hBC)))
    · exact Or.inl ⟨hAB,hCB⟩
    · exact Or.inr ⟨hBA,hBC⟩
    · exact False.elim (hAC (Or.inr (hCB.trans hBA)))

theorem comp_symm {n : ℕ} {A B : Finset (Fin n)} : comp A B → comp B A :=
  Or.symm

theorem twin_insert {n : ℕ} {F : Fam n} {A X : Finset (Fin n)}
    (hF : forkFree F) (hA : A ∈ F) (hAX : comp A X)
    (h : ∀ B ∈ F, comp X B ↔ comp A B) : forkFree (insert X F) := by
  intro U hU V hV W hW hUV hVW
  simp only [Finset.mem_insert] at hU hV hW
  rcases hU with rfl|hU <;> rcases hV with rfl|hV <;> rcases hW with rfl|hW
  · exact Or.inl (Finset.Subset.refl _)
  · exact hVW
  · exact Or.inl (Finset.Subset.refl _)
  · exact (h W hW).2 (hF A hA V hV W hW ((h V hV).1 hUV) hVW)
  · exact hUV
  · exact hF U hU A hA W hW (comp_symm ((h U hU).1 (comp_symm hUV))) ((h W hW).1 hVW)
  · exact comp_symm ((h U hU).2 (comp_symm (hF U hU V hV A hA hUV (comp_symm ((h V hV).1 (comp_symm hVW))))))
  · exact hF U hU V hV W hW hUV hVW

theorem separated {n : ℕ} {F : Fam n} (hF : saturated F)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A) := by
  classical
  by_contra no
  push Not at no
  have hne : F.Nonempty := by
    by_contra hempty
    have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hnot := hF.2 ∅ (by simp [he])
    apply hnot
    intro X hX Y hY Z hZ
    simp [he] at hX hY hZ
    subst X; subst Y; subst Z
    exact fun _ _ => Or.inl (Finset.Subset.refl _)
  by_cases hex : ∃ A ∈ F, i ∈ A
  · let H := F.filter (fun A => i ∈ A)
    have hH : H.Nonempty := by
      rcases hex with ⟨A,hA,hi⟩
      exact ⟨A, Finset.mem_filter.mpr ⟨hA,hi⟩⟩
    obtain ⟨A,hAH,hmin⟩ := Finset.exists_min_image H Finset.card hH
    have hm := Finset.mem_filter.mp hAH
    have hA : A ∈ F := hm.1
    have hi : i ∈ A := hm.2
    have hj : j ∈ A := (no A hA).mp hi
    let X := A.erase i
    have hxj : j ∈ X := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hxi : i ∉ X := by simp [X]
    have hx : X ∉ F := fun h => hxi ((no X h).mpr hxj)
    apply hF.2 X hx
    apply twin_insert hF.1 hA (Or.inr (Finset.erase_subset _ _))
    intro B hB
    constructor
    · intro h
      rcases h with h|h
      · apply Or.inl
        have hjB := h hxj
        have hiB := (no B hB).mpr hjB
        intro z hz
        by_cases e : z = i
        · simpa [e] using hiB
        · exact h (Finset.mem_erase.mpr ⟨e,hz⟩)
      · exact Or.inr (h.trans (Finset.erase_subset _ _))
    · intro h
      rcases h with h|h
      · exact Or.inl ((Finset.erase_subset _ _).trans h)
      · by_cases hiB : i ∈ B
        · have hBH : B ∈ H := Finset.mem_filter.mpr ⟨hB,hiB⟩
          have eq : B = A := Finset.eq_of_subset_of_card_le h (hmin B hBH)
          subst B
          exact Or.inl (Finset.erase_subset _ _)
        · apply Or.inr
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun e => hiB (e ▸ hz),h hz⟩
  · push Not at hex
    obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image F Finset.card hne
    let X := insert i A
    have hxi : i ∈ X := Finset.mem_insert_self _ _
    have hxj : j ∉ X := by
      simp only [X, Finset.mem_insert]
      exact fun h => h.elim (Ne.symm hij) (fun h => hex A hA ((no A hA).mpr h))
    have hx : X ∉ F := fun h => hex X h hxi
    apply hF.2 X hx
    apply twin_insert hF.1 hA (Or.inl (Finset.subset_insert _ _))
    intro B hB
    constructor
    · intro h
      rcases h with h|h
      · exact Or.inl ((Finset.subset_insert _ _).trans h)
      · apply Or.inr
        intro z hz
        rcases Finset.mem_insert.mp (h hz) with e|e
        · exact False.elim (hex B hB (e ▸ hz))
        · exact e
    · intro h
      rcases h with h|h
      · have eq : A = B := Finset.eq_of_subset_of_card_le h (hmax B hB)
        subst B
        exact Or.inr (Finset.subset_insert _ _)
      · exact Or.inr (h.trans (Finset.subset_insert _ _))

def profile {n : ℕ} (F : Fam n) (i : Fin n) (A : ↥F) : Bool :=
  decide (i ∈ (A : Finset (Fin n)))

theorem lower {n : ℕ} (F : Fam n) (hF : saturated F) :
    n ≤ 2 ^ F.card := by
  classical
  have hinj : Function.Injective (profile F) := by
    intro i j h
    by_contra hij
    obtain ⟨A,hA,hh⟩ := separated hF hij
    apply hh
    have he := congrFun h (⟨A,hA⟩ : ↥F)
    simpa [profile] using he
  have hc := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fin, Fintype.card_pi] using hc

def singletons (n : ℕ) : Fam n :=
  Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))

theorem singleton_card (n : ℕ) : (singletons n).card = n := by
  rw [singletons, Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

theorem singleton_sat {n : ℕ} (hn : 2 ≤ n) : saturated (singletons n) := by
  classical
  constructor
  · intro A hA B hB C hC hAB hBC
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hC
    have e1 : a=b := by simpa [comp,eq_comm] using hAB
    have e2 : b=c := by simpa [comp,eq_comm] using hBC
    subst b; subst c
    exact Or.inl (Finset.Subset.refl _)
  · intro X hx h
    have hxcard : X.card ≠ 1 := by
      intro he
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
      exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    by_cases he : X = ∅
    · subst X
      let i : Fin n := ⟨0,by omega⟩
      let j : Fin n := ⟨1,by omega⟩
      have hij : i ≠ j := by
        intro hh
        have := congrArg Fin.val hh
        simp [i,j] at this
      have hi : ({i} : Finset (Fin n)) ∈ insert ∅ (singletons n) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      have hj : ({j} : Finset (Fin n)) ∈ insert ∅ (singletons n) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      have hh := h _ hi ∅ (Finset.mem_insert_self _ _) _ hj
        (Or.inr (Finset.empty_subset _)) (Or.inl (Finset.empty_subset _))
      exact hij (by simpa [comp,eq_comm] using hh)
    · have hp : 1 < X.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        omega
      obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hp
      have hfi : ({i} : Finset (Fin n)) ∈ insert X (singletons n) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      have hfj : ({j} : Finset (Fin n)) ∈ insert X (singletons n) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      have hh := h _ hfi X (Finset.mem_insert_self _ _) _ hfj
        (Or.inl (Finset.singleton_subset_iff.mpr hi)) (Or.inr (Finset.singleton_subset_iff.mpr hj))
      exact hij (by simpa [comp,eq_comm] using hh)

theorem no_bounded : ¬ ∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K := by
  rintro ⟨K,h⟩
  obtain ⟨F,hF,hK⟩ := h (2^K+1)
  have hl := lower F hF
  have hp : 2^F.card ≤ 2^K := Nat.pow_le_pow_right (by decide) hK
  omega

theorem counterexample :
    (¬ ∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ F : Fam n, saturated F ∧ F.card = n) :=
  ⟨no_bounded,fun n hn => ⟨singletons n,singleton_sat hn,singleton_card n⟩⟩

/-- The exact bounded-or-at-least-n+1 alternative fails for forbidden families. -/
theorem family_dichotomy_false :
    ¬ ((∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∨
       (∀ n : ℕ, ∀ F : Fam n, saturated F → n+1 ≤ F.card)) := by
  intro h
  rcases h with h|h
  · exact no_bounded h
  · have hn := h 2 (singletons 2) (singleton_sat (by decide))
    rw [singleton_card] at hn
    omega

theorem eventual_dichotomy_false :
    ¬ ((∃ K : ℕ, ∀ n : ℕ, ∃ F : Fam n, saturated F ∧ F.card ≤ K) ∨
       (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Fam n, saturated F → n+1 ≤ F.card)) := by
  intro h
  rcases h with h|⟨N,h⟩
  · exact no_bounded h
  · have hn : 2 ≤ N+2 := by omega
    have hb := h (N+2) (by omega) (singletons (N+2)) (singleton_sat hn)
    rw [singleton_card] at hb
    omega

end ForkFamily

#print axioms ForkFamily.forkFree_iff
#print axioms ForkFamily.counterexample

#print axioms ForkFamily.family_dichotomy_false

#print axioms ForkFamily.eventual_dichotomy_false
