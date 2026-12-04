import HereditaryShift
import Mathlib.Data.Nat.Find

/-! Source-only finite termination for the hereditary exchanges. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.Hered
open EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

theorem missing_triangle (A B C : Family α) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have hs : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro T hT
    obtain ⟨ha,hc⟩ := Finset.mem_sdiff.mp hT
    by_cases hb : T ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,hc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem degree_le_add_missing (A B : Family α) (i : α) :
    degree A i ≤ degree B i + (A \ B).card := by
  have hs : A.filter (fun T => i ∈ T) ⊆
      B.filter (fun T => i ∈ T) ∪ (A \ B) := by
    intro T hT
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp hT
    by_cases hb : T ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem degree_le_card (D : Family α) (i : α) : degree D i ≤ D.card :=
  Finset.card_filter_le _ _

theorem exchange_single_target_degree (D : Family α) (i j : α) :
    degree (exchange D i {j}) j = degree D j + (removed D i {j}).card := by
  have he : (exchange D i {j}).filter (fun A => j ∈ A) =
      D.filter (fun A => j ∈ A) ∪ added D i {j} := by
    ext A
    constructor
    · intro hA
      obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hA
      rcases Finset.mem_union.mp hm with ho | hn
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ho).1,hj⟩)
      · exact Finset.mem_union_right _ hn
    · intro hA
      rcases Finset.mem_union.mp hA with ho | hn
      · obtain ⟨hm,hj⟩ := Finset.mem_filter.mp ho
        have hnot : A ∉ removed D i {j} := by
          intro h
          exact Finset.disjoint_left.mp (mem_removed.mp h).2.2.1 hj (by simp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hm,hnot⟩),hj⟩
      · have hj : j ∈ A := by
          obtain ⟨B,_,e⟩ := Finset.mem_image.mp hn
          rw [←e]
          simp [target]
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hn,hj⟩
  have hd : Disjoint (D.filter (fun A => j ∈ A)) (added D i {j}) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => added_not_original h2 (Finset.mem_filter.mp h1).1)
  unfold degree
  rw [he,Finset.card_union_of_disjoint hd,added_card]

theorem exchange_single_lower {D : Family α} (hD : IsLower D) {i j : α}
    (hij : i ≠ j) : IsLower (exchange D i {j}) := by
  apply exchange_lower hD i {j} (by simpa using hij)
  intro R hR
  have hcard := Finset.card_lt_card hR
  have hz : R = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  rw [hz]
  exact stable_empty hD i

/-- One terminal balancing coordinate, obtained by repeated actual singleton
exchanges. Each changed original row is paid for by an increase of its degree. -/
theorem stabilize_towards (J : Finset α) (j : α) (hj : j ∈ J)
    (D : Family α) (hD : IsLower D) (hJ : support D J) :
    ∃ G : Family α, IsLower G ∧ support G J ∧ G.card = D.card ∧
      weight D ≤ weight G ∧
      (D \ G).card + degree D j ≤ degree G j ∧
      ∀ i ∈ J, i ≠ j → stable G i {j} := by
  classical
  have aux : ∀ q : ℕ, ∀ F : Family α, IsLower F → support F J →
      F.card - degree F j = q →
      ∃ G : Family α, IsLower G ∧ support G J ∧ G.card = F.card ∧
        weight F ≤ weight G ∧
        (F \ G).card + degree F j ≤ degree G j ∧
        ∀ i ∈ J, i ≠ j → stable G i {j} := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro F hF hFJ hq
      by_cases hall : ∀ i ∈ J, i ≠ j → stable F i {j}
      · exact ⟨F,hF,hFJ,rfl,le_rfl,by simp,hall⟩
      have hex : ∃ i ∈ J, i ≠ j ∧ ¬stable F i {j} := by
        by_contra hh
        apply hall
        intro i hi hne
        by_contra hn
        exact hh ⟨i,hi,hne,hn⟩
      obtain ⟨i,hi,hij,hbad⟩ := hex
      let F' := exchange F i {j}
      have hcard : F'.card = F.card := exchange_card _ _ _
      have hlow : IsLower F' := exchange_single_lower hF hij
      have hsup : support F' J := exchange_support hFJ i (by simpa using hj)
      have hwt : weight F ≤ weight F' := exchange_weight_ge _ _ _ (by simp)
      have hdeg : degree F' j = degree F j + (removed F i {j}).card :=
        exchange_single_target_degree _ _ _
      have hpos := Finset.card_pos.mpr (removed_nonempty_of_not_stable hbad)
      have hlt : F'.card - degree F' j < q := by
        have hd := degree_le_card F' j
        omega
      obtain ⟨G,hGl,hGJ,hGc,hGw,hGd,hGs⟩ :=
        ih _ hlt F' hlow hsup rfl
      have hdist := missing_triangle F F' G
      have hm : (F \ F').card = (removed F i {j}).card :=
        congrArg Finset.card (exchange_missing_count _ _ _)
      exact ⟨G,hGl,hGJ,hGc.trans hcard,hwt.trans hGw,by omega,hGs⟩
  exact aux _ D hD hJ rfl

/-- Eliminate an arbitrary coordinate by genuine generalized exchanges.
A minimal unstable nonempty target S guarantees every strict-subset shift
has already been stabilized, so no sorting or exponential certificates
appear in the proof. -/
theorem eliminate_coord (J : Finset α) (i : α) (hi : i ∈ J)
    (D : Family α) (hD : IsLower D) (hJ : support D J)
    (hm : D.card ≤ 2^(J.card-1)) :
    ∃ G : Family α, IsLower G ∧ support G (J.erase i) ∧ G.card = D.card ∧
      weight D ≤ weight G ∧ ∀ j : α, j ≠ i → degree D j ≤ degree G j := by
  classical
  have aux : ∀ q : ℕ, ∀ F : Family α, IsLower F → support F J →
      F.card ≤ 2^(J.card-1) → degree F i = q →
      ∃ G : Family α, IsLower G ∧ support G (J.erase i) ∧ G.card = F.card ∧
        weight F ≤ weight G ∧ ∀ j : α, j ≠ i → degree F j ≤ degree G j := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro F hF hFJ hFm hq
      by_cases hall : ∀ S : Finset α, S ⊆ J.erase i → stable F i S
      · have hn : ∀ A ∈ F, i ∉ A := by
          intro A hA hiA
          have hsingle : ({i} : Finset α) ∈ F :=
            hF A hA _ (Finset.singleton_subset_iff.mpr hiA)
          have hps : (J.erase i).powerset ⊆ F := by
            intro S hS
            have hs := Finset.mem_powerset.mp hS
            have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
            have hd : Disjoint ({i} : Finset α) S := Finset.disjoint_left.mpr
              (fun x hx hy =>hiS ((Finset.mem_singleton.mp hx) ▸ hy))
            have ht := hall S hs {i} hsingle (by simp) hd
            simpa [target] using ht
          have hnot : ({i} : Finset α) ∉ (J.erase i).powerset := by
            intro h
            exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp h) (by simp))).1 rfl
          have hle := Finset.card_le_card (show insert ({i} : Finset α)
              (J.erase i).powerset ⊆ F from by
            intro S hS
            rcases Finset.mem_insert.mp hS with e | h
            · simpa [e] using hsingle
            · exact hps h)
          rw [Finset.card_insert_of_notMem hnot,Finset.card_powerset,Finset.card_erase_of_mem hi] at hle
          omega
        have hs : support F (J.erase i) := by
          intro A hA x hx
          exact Finset.mem_erase.mpr ⟨fun e => hn A hA (e ▸ hx),hFJ A hA hx⟩
        exact ⟨F,hF,hs,rfl,le_rfl,fun _ _ => le_rfl⟩
      have hex : ∃ k : ℕ, ∃ S : Finset α, S ⊆ J.erase i ∧
          S.card = k ∧ ¬stable F i S := by
        by_contra hh
        apply hall
        intro S hs
        by_contra hn
        exact hh ⟨S.card,S,hs,rfl,hn⟩
      obtain ⟨S,hSJ,hSc,hbad⟩ := Nat.find_spec hex
      have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hSJ h)).1 rfl
      have hSnon : S.Nonempty := by
        by_contra hn
        have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        exact hbad (hzero.symm ▸ stable_empty hF i)
      have hsmall : ∀ R : Finset α, R ⊂ S → stable F i R := by
        intro R hR
        by_contra hn
        have hm := Nat.find_min' hex ⟨R,(Finset.ssubset_iff_subset_ne.mp hR).1.trans hSJ,rfl,hn⟩
        have hlt := Finset.card_lt_card hR
        omega
      let F' := exchange F i S
      have hc : F'.card = F.card := exchange_card _ _ _
      have hl : IsLower F' := exchange_lower hF i S hiS hsmall
      have hs : support F' J := exchange_support hFJ i (hSJ.trans (Finset.erase_subset _ _))
      have hw : weight F ≤ weight F' := exchange_weight_ge _ _ _ hSnon
      have hdeg : degree F' i + (removed F i S).card = degree F i :=
        exchange_degree_removed _ _ _ hiS
      have hpos := Finset.card_pos.mpr (removed_nonempty_of_not_stable hbad)
      obtain ⟨G,hGl,hGs,hGc,hGw,hGdeg⟩ :=
        ih (degree F' i) (by omega) F' hl hs (by omega) rfl
      exact ⟨G,hGl,hGs,hGc.trans hc,hw.trans hGw,
        fun j hj => (exchange_degree_other _ _ _ _ hj).trans (hGdeg j hj)⟩
  exact aux _ D hD hJ hm rfl

#print axioms eliminate_coord
end
end UCSizeStability.Hered

