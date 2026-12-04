import EcclesCubeEdges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset

/-!
Source-only exact hereditary-family exchange machinery for the self-contained
downset version of EKL. No new numerical or analytic axioms.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UCSizeStability.Hered
open EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

def support (D : Family α) (J : Finset α) : Prop :=
  ∀ A ∈ D, A ⊆ J

def degree (D : Family α) (i : α) : ℕ :=
  (D.filter (fun A => i ∈ A)).card

def target (i : α) (S A : Finset α) : Finset α := A.erase i ∪ S

def stable (D : Family α) (i : α) (S : Finset α) : Prop :=
  ∀ A ∈ D, i ∈ A → Disjoint A S → target i S A ∈ D

def removed (D : Family α) (i : α) (S : Finset α) : Family α :=
  D.filter (fun A => i ∈ A ∧ Disjoint A S ∧ target i S A ∉ D)

def added (D : Family α) (i : α) (S : Finset α) : Family α :=
  (removed D i S).image (target i S)

def exchange (D : Family α) (i : α) (S : Finset α) : Family α :=
  (D \ removed D i S) ∪ added D i S

theorem mem_removed {D : Family α} {i : α} {S A : Finset α} :
    A ∈ removed D i S ↔ A ∈ D ∧ i ∈ A ∧ Disjoint A S ∧ target i S A ∉ D := by
  simp [removed]

theorem removed_sub (D : Family α) (i : α) (S : Finset α) :
    removed D i S ⊆ D := fun _ h => (mem_removed.mp h).1

theorem target_absent {i : α} {S A : Finset α} (hi : i ∉ S) : i ∉ target i S A := by
  simp [target, hi]

theorem target_inj {i : α} {S A B : Finset α}
    (hiA : i ∈ A) (hiB : i ∈ B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (he : target i S A = target i S B) : A = B := by
  ext x
  by_cases hxi : x = i
  · subst x
    simp [hiA,hiB]
  by_cases hxS : x ∈ S
  · have hxa : x ∉ A := fun h => Finset.disjoint_left.mp hAS h hxS
    have hxb : x ∉ B := fun h => Finset.disjoint_left.mp hBS h hxS
    simp [hxa,hxb]
  have hx : x ∈ target i S A ↔ x ∈ target i S B := by rw [he]
  simpa [target,hxi,hxS] using hx

theorem target_injOn (D : Family α) (i : α) (S : Finset α) :
    Set.InjOn (target i S) (↑(removed D i S) : Set (Finset α)) := by
  intro A hA B hB e
  obtain ⟨_,ha,hd,_⟩ := mem_removed.mp hA
  obtain ⟨_,hb,hd',_⟩ := mem_removed.mp hB
  exact target_inj ha hb hd hd' e

theorem added_card (D : Family α) (i : α) (S : Finset α) :
    (added D i S).card = (removed D i S).card := by
  unfold added
  exact Finset.card_image_of_injOn (target_injOn D i S)

theorem added_not_original {D : Family α} {i : α} {S B : Finset α}
    (h : B ∈ added D i S) : B ∉ D := by
  obtain ⟨A,hA,e⟩ := Finset.mem_image.mp h
  rw [←e]
  exact (mem_removed.mp hA).2.2.2

theorem added_absent {D : Family α} {i : α} {S B : Finset α}
    (hi : i ∉ S) (h : B ∈ added D i S) : i ∉ B := by
  obtain ⟨A,_,e⟩ := Finset.mem_image.mp h
  rw [←e]
  exact target_absent hi

theorem exchange_card (D : Family α) (i : α) (S : Finset α) :
    (exchange D i S).card = D.card := by
  have dis : Disjoint (D \ removed D i S) (added D i S) :=
    Finset.disjoint_left.mpr (fun _ hA hB => added_not_original hB (Finset.mem_sdiff.mp hA).1)
  unfold exchange
  rw [Finset.card_union_of_disjoint dis, added_card, Finset.card_sdiff_of_subset (removed_sub D i S)]
  have hle := Finset.card_le_card (removed_sub D i S)
  omega

theorem old_absent_retained {D : Family α} {i : α} {S A : Finset α}
    (hA : A ∈ D) (hi : i ∉ A) : A ∈ exchange D i S :=
  Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA,fun h => hi (mem_removed.mp h).2.1⟩)

theorem new_present_old {D : Family α} {i : α} {S A : Finset α}
    (hS : i ∉ S) (hA : A ∈ exchange D i S) (hi : i ∈ A) :
    A ∈ D ∧ A ∉ removed D i S := by
  rcases Finset.mem_union.mp hA with h | h
  · exact Finset.mem_sdiff.mp h
  · exact (added_absent hS h hi).elim

theorem shift_target_mem {D : Family α} {i : α} {S A : Finset α}
    (hS : i ∉ S) (hA : A ∈ D) (hi : i ∈ A) (hd : Disjoint A S) :
    target i S A ∈ exchange D i S := by
  by_cases ht : target i S A ∈ D
  · exact old_absent_retained ht (target_absent hS)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨A,mem_removed.mpr ⟨hA,hi,hd,ht⟩,rfl⟩)

theorem stable_empty {D : Family α} (hD : IsLower D) (i : α) : stable D i ∅ := by
  intro A hA _ _
  simpa [target] using hD A hA (A.erase i) (Finset.erase_subset _ _)

theorem stable_preserved {D : Family α} {i : α} {S R : Finset α}
    (hS : i ∉ S) (hR : i ∉ R) (h : stable D i R) :
    stable (exchange D i S) i R := by
  intro A hA hi hd
  exact old_absent_retained (h A (new_present_old hS hA hi).1 hi hd) (target_absent hR)

theorem exchange_stable (D : Family α) (i : α) (S : Finset α) (hS : i ∉ S) :
    stable (exchange D i S) i S := by
  intro A hA hi hd
  exact shift_target_mem hS (new_present_old hS hA hi).1 hi hd

theorem lower_of_immediate {D : Family α}
    (h : ∀ A ∈ D, ∀ i ∈ A, A.erase i ∈ D) : IsLower D := by
  have aux : ∀ n : ℕ, ∀ A ∈ D, A.card = n → ∀ X ⊆ A, X ∈ D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hA hn X hX
      by_cases he : A = X
      · simpa [←he] using hA
      have hex : ∃ j ∈ A, j ∉ X := by
        by_contra hh
        have hsub : A ⊆ X := by
          intro j hj
          by_contra hjX
          exact hh ⟨j,hj,hjX⟩
        exact he (Finset.Subset.antisymm hsub hX)
      obtain ⟨j,hj,hjX⟩ := hex
      have hs : X ⊆ A.erase j := fun x hx =>
        Finset.mem_erase.mpr ⟨fun e => hjX (e ▸ hx),hX hx⟩
      have hcard : (A.erase j).card < n := by
        rw [←hn,Finset.card_erase_of_mem hj]
        have := Finset.card_pos.mpr ⟨j,hj⟩
        omega
      exact ih _ hcard _ (h A hA j hj) rfl X hs
  intro A hA X hX
  exact aux _ A hA rfl X hX

theorem exchange_lower {D : Family α} (hD : IsLower D) (i : α) (S : Finset α)
    (hiS : i ∉ S) (hsmall : ∀ R : Finset α, R ⊂ S → stable D i R) :
    IsLower (exchange D i S) := by
  apply lower_of_immediate
  intro B hB x hxB
  rcases Finset.mem_union.mp hB with hB | hB
  · -- A retained original row.
    obtain ⟨hBD,hBret⟩ := Finset.mem_sdiff.mp hB
    let A := B.erase x
    have hAD : A ∈ D := hD B hBD A (Finset.erase_subset _ _)
    apply Finset.mem_union_left _
    refine Finset.mem_sdiff.mpr ⟨hAD,?_⟩
    intro hRm
    obtain ⟨_,hiA,hAS,hmiss⟩ := mem_removed.mp hRm
    have hxi : x ≠ i := fun e => (Finset.mem_erase.mp hiA).1 e.symm
    have hiB : i ∈ B := (Finset.mem_erase.mp hiA).2
    by_cases hxS : x ∈ S
    · have hsub : S.erase x ⊂ S := Finset.erase_ssubset hxS
      have hBS : Disjoint B (S.erase x) := Finset.disjoint_left.mpr (by
        intro y hy hyS
        have hyx : y ≠ x := (Finset.mem_erase.mp hyS).1
        exact Finset.disjoint_left.mp hAS (Finset.mem_erase.mpr ⟨hyx,hy⟩)
          (Finset.mem_erase.mp hyS).2)
      have ht := hsmall _ hsub B hBD hiB hBS
      have he : target i (S.erase x) B = target i S A := by
        ext y
        by_cases hyx : y = x
        · subst y
          simp [target,hxi,hxS,hxB,A]
        · simp [target,A,hyx]
      exact hmiss (he ▸ ht)
    · have hBS : Disjoint B S := Finset.disjoint_left.mpr (by
        intro y hy hyS
        have hyx : y ≠ x := fun e => hxS (e ▸ hyS)
        exact Finset.disjoint_left.mp hAS (Finset.mem_erase.mpr ⟨hyx,hy⟩) hyS)
      have ht : target i S B ∈ D := by
        by_contra hn
        exact hBret (mem_removed.mpr ⟨hBD,hiB,hBS,hn⟩)
      have hsub : target i S A ⊆ target i S B := by
        intro y hy
        rcases Finset.mem_union.mp hy with h | h
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp h).1,(Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2⟩)
        · exact Finset.mem_union_right _ h
      exact hmiss (hD _ ht _ hsub)
  · -- An added target.
    obtain ⟨A,hA,e⟩ := Finset.mem_image.mp hB
    obtain ⟨hAD,hiA,hAS,_⟩ := mem_removed.mp hA
    subst B
    by_cases hxS : x ∈ S
    · have hxA : x ∉ A := fun h => Finset.disjoint_left.mp hAS h hxS
      have hs : Disjoint A (S.erase x) :=
        Finset.disjoint_left.mpr (fun _ h hy => Finset.disjoint_left.mp hAS h (Finset.mem_erase.mp hy).2)
      have ht := hsmall _ (Finset.erase_ssubset hxS) A hAD hiA hs
      have he : (target i S A).erase x = target i (S.erase x) A := by
        ext y
        by_cases hyx : y = x
        · subst y
          simp [target,hxA]
        · simp [target,hyx]
      rw [he]
      exact old_absent_retained ht (target_absent (fun h => hiS (Finset.mem_erase.mp h).2))
    · have hxA' : x ∈ A.erase i := by
        rcases Finset.mem_union.mp hxB with h | h
        · exact h
        · exact (hxS h).elim
      have hxi : x ≠ i := (Finset.mem_erase.mp hxA').1
      have hiA' : i ∈ A.erase x := Finset.mem_erase.mpr ⟨hxi.symm,hiA⟩
      have hd : Disjoint (A.erase x) S := Finset.disjoint_left.mpr
        (fun _ h hs => Finset.disjoint_left.mp hAS (Finset.mem_erase.mp h).2 hs)
      have he : (target i S A).erase x = target i S (A.erase x) := by
        ext y
        by_cases hyx : y = x
        · subst y
          simp [target,hxS]
        · simp [target,hyx]
      rw [he]
      exact shift_target_mem hiS (hD A hAD _ (Finset.erase_subset _ _)) hiA' hd

theorem exchange_support {D : Family α} {J S : Finset α} (hD : support D J)
    (i : α) (hS : S ⊆ J) : support (exchange D i S) J := by
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · exact hD A (Finset.mem_sdiff.mp h).1
  · obtain ⟨B,hB,e⟩ := Finset.mem_image.mp h
    rw [←e]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hD B (mem_removed.mp hB).1 (Finset.mem_erase.mp h).2
    · exact hS h

theorem exchange_weight_ge (D : Family α) (i : α) (S : Finset α) (hS : S.Nonempty) :
    weight D ≤ weight (exchange D i S) := by
  have hdis : Disjoint (D \ removed D i S) (added D i S) :=
    Finset.disjoint_left.mpr (fun _ hA hB => added_not_original hB (Finset.mem_sdiff.mp hA).1)
  have hsum : weight (D \ removed D i S) + weight (removed D i S) = weight D := by
    unfold weight
    exact Finset.sum_sdiff (removed_sub D i S)
  have hsum' : weight (exchange D i S) =
      weight (D \ removed D i S) + weight (added D i S) := by
    unfold exchange weight
    exact Finset.sum_union hdis
  have hm : weight (removed D i S) ≤ weight (added D i S) := by
    unfold weight added
    rw [Finset.sum_image (fun _ ha _ hb hh => target_injOn D i S ha hb hh)]
    apply Finset.sum_le_sum
    intro A hA
    obtain ⟨_,ha,hd,_⟩ := mem_removed.mp hA
    have hd' : Disjoint (A.erase i) S := Finset.disjoint_left.mpr
      (fun _ h hs => Finset.disjoint_left.mp hd (Finset.mem_erase.mp h).2 hs)
    rw [target,Finset.card_union_of_disjoint hd',Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr hS
    omega
  omega

theorem removed_nonempty_of_not_stable {D : Family α} {i : α} {S : Finset α}
    (h : ¬stable D i S) : (removed D i S).Nonempty := by
  by_contra hn
  apply h
  intro A hA hi hdis
  by_contra hm
  exact hn ⟨A,mem_removed.mpr ⟨hA,hi,hdis,hm⟩⟩

theorem exchange_missing_count (D : Family α) (i : α) (S : Finset α) :
    D \ exchange D i S = removed D i S := by
  ext A
  constructor
  · intro h
    have hD := (Finset.mem_sdiff.mp h).1
    by_contra hn
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hD,hn⟩))
  · intro h
    refine Finset.mem_sdiff.mpr ⟨(mem_removed.mp h).1,?_⟩
    intro hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact (Finset.mem_sdiff.mp hn).2 h
    · exact added_not_original hn (mem_removed.mp h).1

theorem exchange_degree_removed (D : Family α) (i : α) (S : Finset α) (hi : i ∉ S) :
    degree (exchange D i S) i + (removed D i S).card = degree D i := by
  have he : (exchange D i S).filter (fun A => i ∈ A) =
      D.filter (fun A => i ∈ A) \ removed D i S := by
    ext A
    constructor
    · intro h
      obtain ⟨hA,hiA⟩ := Finset.mem_filter.mp h
      obtain ⟨ho,hn⟩ := new_present_old hi hA hiA
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ho,hiA⟩,hn⟩
    · intro h
      obtain ⟨hA,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hA).1,hn⟩),(Finset.mem_filter.mp hA).2⟩
  have hs : removed D i S ⊆ D.filter (fun A => i ∈ A) := fun _ h =>
    Finset.mem_filter.mpr ⟨(mem_removed.mp h).1,(mem_removed.mp h).2.1⟩
  unfold degree
  rw [he,Finset.card_sdiff_of_subset hs]
  have hle := Finset.card_le_card hs
  omega

theorem exchange_degree_other (D : Family α) (i j : α) (S : Finset α)
    (hij : j ≠ i) : degree D j ≤ degree (exchange D i S) j := by
  classical
  let R := removed D i S
  let A := added D i S
  have hdis : Disjoint (D \ R) A := Finset.disjoint_left.mpr
    (fun _ h1 h2 => added_not_original h2 (Finset.mem_sdiff.mp h1).1)
  have hleft : D.filter (fun T => j ∈ T) =
      (D \ R).filter (fun T => j ∈ T) ∪ R.filter (fun T => j ∈ T) := by
    ext T
    by_cases hT : T ∈ R
    · have hDT := removed_sub D i S hT
      simp [hT,hDT]
    · simp [hT]
  have hright : (exchange D i S).filter (fun T => j ∈ T) =
      (D \ R).filter (fun T => j ∈ T) ∪ A.filter (fun T => j ∈ T) := by
    ext T
    constructor
    · intro ht
      obtain ⟨hm,hj⟩ := Finset.mem_filter.mp ht
      rcases Finset.mem_union.mp hm with hm | hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hj⟩)
    · intro ht
      rcases Finset.mem_union.mp ht with hm | hm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2⟩
  have hdleft : Disjoint ((D \ R).filter (fun T => j ∈ T)) (R.filter (fun T => j ∈ T)) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_filter.mp h2).1)
  have hdright : Disjoint ((D \ R).filter (fun T => j ∈ T)) (A.filter (fun T => j ∈ T)) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => Finset.disjoint_left.mp hdis
      (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
  have himage : ((R.filter (fun T => j ∈ T)).image (target i S)) ⊆ A.filter (fun T => j ∈ T) := by
    intro T hT
    obtain ⟨B,hB,e⟩ := Finset.mem_image.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B,(Finset.mem_filter.mp hB).1,e⟩,?_⟩
    rw [←e]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hij,(Finset.mem_filter.mp hB).2⟩)
  have hcard := Finset.card_le_card himage
  rw [Finset.card_image_of_injOn (fun _ ha _ hb hh =>
    target_injOn D i S (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hh)] at hcard
  change (R.filter (fun T => j ∈ T)).card ≤ (A.filter (fun T => j ∈ T)).card at hcard
  unfold degree
  rw [hleft,hright,Finset.card_union_of_disjoint hdleft,Finset.card_union_of_disjoint hdright]
  omega

#print axioms exchange_lower
end
end UCSizeStability.Hered

