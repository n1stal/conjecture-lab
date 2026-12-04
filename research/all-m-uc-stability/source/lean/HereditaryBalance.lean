import HereditaryShiftComplete

/-! Source-only downset-specific balancing trades toward a fixed coordinate. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.Hered
open EcclesDimensionFree
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

def pivots (D : Family α) (j : α) : Family α :=
  D.filter fun T => j ∉ T ∧ insert j T ∉ D

def towards (D : Family α) (J : Finset α) (j : α) : Prop :=
  ∀ i ∈ J, i ≠ j → stable D i {j}

theorem mem_pivots {D : Family α} {j : α} {T : Finset α} :
    T ∈ pivots D j ↔ T ∈ D ∧ j ∉ T ∧ insert j T ∉ D := by
  simp [pivots]

theorem degree_eq_member (D : Family α) (j : α) :
    degree D j = (D.memberSubfamily j).card := by
  unfold degree Finset.memberSubfamily
  symm
  apply Finset.card_image_of_injOn
  intro A ha B hb he
  have hA := (Finset.mem_filter.mp ha).2
  have hB := (Finset.mem_filter.mp hb).2
  simpa [Finset.insert_erase hA,Finset.insert_erase hB] using congrArg (insert j) he

theorem member_subset_nonMember {D : Family α} (hD : IsLower D) (j : α) :
    D.memberSubfamily j ⊆ D.nonMemberSubfamily j := by
  intro T hT
  obtain ⟨hi,hn⟩ := Finset.mem_memberSubfamily.mp hT
  exact Finset.mem_nonMemberSubfamily.mpr
    ⟨hD _ hi _ (Finset.subset_insert _ _),hn⟩

theorem pivots_eq (D : Family α) (j : α) :
    pivots D j = D.nonMemberSubfamily j \ D.memberSubfamily j := by
  ext T
  constructor
  · intro hT
    obtain ⟨hm,hj,hmiss⟩ := mem_pivots.mp hT
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_nonMemberSubfamily.mpr ⟨hm,hj⟩,
      fun h => hmiss (Finset.mem_memberSubfamily.mp h).1⟩
  · intro hT
    obtain ⟨hm,hj⟩ := Finset.mem_nonMemberSubfamily.mp (Finset.mem_sdiff.mp hT).1
    exact mem_pivots.mpr ⟨hm,hj,fun h =>
      (Finset.mem_sdiff.mp hT).2 (Finset.mem_memberSubfamily.mpr ⟨h,hj⟩)⟩

theorem pivots_card {D : Family α} (hD : IsLower D) (j : α) :
    (pivots D j).card + 2 * degree D j = D.card := by
  have hsub := member_subset_nonMember hD j
  have hle := Finset.card_le_card hsub
  have hc := EcclesDimensionFree.Elem.slices_card D j
  rw [pivots_eq,Finset.card_sdiff_of_subset hsub,degree_eq_member]
  omega

theorem degree_half {D : Family α} (hD : IsLower D) (j : α) :
    2 * degree D j ≤ D.card := by
  have h := pivots_card hD j
  omega

theorem pivot_maximal {D : Family α} {J : Finset α} {j : α}
    (hD : IsLower D) (hJ : support D J) (hstable : towards D J j)
    {T A : Finset α} (hT : T ∈ pivots D j) (hA : A ∈ D) (hTA : T ⊆ A) :
    A = T := by
  obtain ⟨hTD,hjT,hmiss⟩ := mem_pivots.mp hT
  by_contra hne
  have hp : T ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hTA,Ne.symm hne⟩
  obtain ⟨i,hiA,hiT⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hp)
  have hiRow : insert i T ∈ D := hD A hA _ (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hiA
    · exact hTA h)
  by_cases hij : i = j
  · subst i
    exact hmiss hiRow
  have hdis : Disjoint (insert i T) ({j} : Finset α) :=
    Finset.disjoint_left.mpr (by
      intro x hx hy
      have e := Finset.mem_singleton.mp hy
      subst x
      rcases Finset.mem_insert.mp hx with h | h
      · exact hij h.symm
      · exact hjT h)
  have ht := hstable i (hJ A hA hiA) hij (insert i T) hiRow (by simp) hdis
  have he : target i {j} (insert i T) = insert j T := by
    rw [target,Finset.erase_insert hiT]
    ext x
    simp [or_comm]
  exact hmiss (he ▸ ht)

theorem pivot_proper_fill {D : Family α} {J : Finset α} {j : α}
    (hD : IsLower D) (hJ : support D J) (hstable : towards D J j)
    {T X : Finset α} (hT : T ∈ pivots D j) (hXT : X ⊂ T) :
    insert j X ∈ D := by
  obtain ⟨hTD,hjT,_⟩ := mem_pivots.mp hT
  obtain ⟨i,hiT,hiX⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hXT)
  have hij : i ≠ j := fun e => hjT (e ▸ hiT)
  have hd : Disjoint T ({j} : Finset α) :=
    Finset.disjoint_left.mpr (fun x hx hy => hjT ((Finset.mem_singleton.mp hy) ▸ hx))
  have ht := hstable i (hJ T hTD hiT) hij T hTD hiT hd
  have hsub : insert j X ⊆ target i {j} T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun e => hiX (e ▸ h),(Finset.ssubset_iff_subset_ne.mp hXT).1 h⟩)
  exact hD _ ht _ hsub

/-- Remove a lower pivot and fill the upper copy of a different pivot. -/
def pivotTrade (D : Family α) (j : α) (T U : Finset α) : Family α :=
  insert (insert j U) (D.erase T)

theorem trade_props {D : Family α} {J : Finset α} {j : α}
    (hD : IsLower D) (hJ : support D J) (hj : j ∈ J) (hs : towards D J j)
    {T U : Finset α} (hT : T ∈ pivots D j) (hU : U ∈ pivots D j)
    (hne : T ≠ U) (hc : T.card ≤ U.card) :
    let G := pivotTrade D j T U
    IsLower G ∧ support G J ∧ G.card = D.card ∧
      weight D + 1 ≤ weight G ∧ degree G j = degree D j + 1 ∧
      (D \ G).card ≤ 1 ∧ towards G J j := by
  classical
  obtain ⟨hTD,hjT,hTm⟩ := mem_pivots.mp hT
  obtain ⟨hUD,hjU,hUm⟩ := mem_pivots.mp hU
  let G := pivotTrade D j T U
  have hnew : insert j U ∉ D.erase T := fun h => hUm (Finset.mem_erase.mp h).2
  have hcard : G.card = D.card := by
    change (insert (insert j U) (D.erase T)).card = D.card
    rw [Finset.card_insert_of_notMem hnew,Finset.card_erase_of_mem hTD]
    have := Finset.card_pos.mpr ⟨T,hTD⟩
    omega
  have hret : ∀ A ∈ D, A ≠ T → A ∈ G := fun A hA hneA =>
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneA,hA⟩)
  have hnoTU : ¬T ⊆ U := fun h => hne (pivot_maximal hD hJ hs hT hUD h).symm
  have hlow : IsLower G := by
    intro A hA X hXA
    rcases Finset.mem_insert.mp hA with e | hAold
    · subst A
      by_cases hjX : j ∈ X
      · by_cases he : X = insert j U
        · exact Finset.mem_insert.mpr (Or.inl he)
        have hsub : X.erase j ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp (hXA (Finset.mem_erase.mp hx).2) with e | h
          · exact ((Finset.mem_erase.mp hx).1 e).elim
          · exact h
        have hneX : X.erase j ≠ U := by
          intro hh
          apply he
          rw [←hh,Finset.insert_erase hjX]
        have hx := pivot_proper_fill hD hJ hs hU
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneX⟩)
        rw [Finset.insert_erase hjX] at hx
        exact hret X hx (fun e => hjT (e ▸ hjX))
      · have hsub : X ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp (hXA hx) with e | h
          · exact (hjX (e ▸ hx)).elim
          · exact h
        exact hret X (hD U hUD X hsub) (fun e => hnoTU (e ▸ hsub))
    · obtain ⟨hneA,hAD⟩ := Finset.mem_erase.mp hAold
      exact hret X (hD A hAD X hXA) (fun e =>
        hneA (pivot_maximal hD hJ hs hT hAD (e ▸ hXA)))
  have hsup : support G J := by
    intro A hA x hx
    rcases Finset.mem_insert.mp hA with e | h
    · rw [e] at hx
      rcases Finset.mem_insert.mp hx with rfl | hu
      · exact hj
      · exact hJ U hUD hu
    · exact hJ A (Finset.mem_erase.mp h).2 hx
  have hwold : weight (D.erase T) + T.card = weight D := by
    unfold weight
    exact Finset.sum_erase_add _ _ hTD
  have hwnew : weight G = (insert j U).card + weight (D.erase T) := by
    unfold G pivotTrade weight
    exact Finset.sum_insert hnew
  have hUcard := Finset.card_insert_of_notMem hjU
  have hweight : weight D + 1 ≤ weight G := by omega
  have hdegset : G.filter (fun A => j ∈ A) =
      insert (insert j U) (D.filter (fun A => j ∈ A)) := by
    ext A
    constructor
    · intro h
      obtain ⟨hG,hjA⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_insert.mp hG with e | ho
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ho).2,hjA⟩))
    · intro h
      rcases Finset.mem_insert.mp h with e | ho
      · subst A
        exact Finset.mem_filter.mpr ⟨by simp [G,pivotTrade],by simp⟩
      · obtain ⟨hAD,hjA⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_filter.mpr ⟨hret A hAD (fun e => hjT (e ▸ hjA)),hjA⟩
  have hdeg : degree G j = degree D j + 1 := by
    unfold degree
    rw [hdegset,Finset.card_insert_of_notMem
      (fun h => hUm (Finset.mem_filter.mp h).1)]
  have hdist : (D \ G).card ≤ 1 := by
    have hsub : D \ G ⊆ ({T} : Family α) := by
      intro A hA
      have e : A = T := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hA).2 (hret A (Finset.mem_sdiff.mp hA).1 hn)
      simp [e]
    simpa using Finset.card_le_card hsub
  have hstable : towards G J j := by
    intro i hi hij A hAG hiA hdis
    have hjA : j ∉ A := fun h =>
      Finset.disjoint_left.mp hdis h (by simp)
    have hAD : A ∈ D := by
      rcases Finset.mem_insert.mp hAG with e | ho
      · exact (hjA (e.symm ▸ Finset.mem_insert_self _ _)).elim
      · exact (Finset.mem_erase.mp ho).2
    have ht := hs i hi hij A hAD hiA hdis
    exact hret _ ht (fun e => hjT (e ▸ (show j ∈ target i {j} A by simp [target])))
  exact ⟨hlow,hsup,hcard,hweight,hdeg,hdist,hstable⟩

/-- Drive the pivot difference down to zero or one, and pay for every
changed original row by genuine weight increase. -/
theorem balance_pivots (J : Finset α) (j : α) (hj : j ∈ J)
    (D : Family α) (hD : IsLower D) (hJ : support D J) (hs : towards D J j) :
    ∃ G : Family α, IsLower G ∧ support G J ∧ G.card = D.card ∧
      weight D + (D \ G).card ≤ weight G ∧ (pivots G j).card ≤ 1 := by
  classical
  have aux : ∀ q : ℕ, ∀ F : Family α, IsLower F → support F J →
      towards F J j → (pivots F j).card = q →
      ∃ G : Family α, IsLower G ∧ support G J ∧ G.card = F.card ∧
        weight F + (F \ G).card ≤ weight G ∧ (pivots G j).card ≤ 1 := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro F hF hFJ hFs hq
      by_cases hp : (pivots F j).card ≤ 1
      · exact ⟨F,hF,hFJ,rfl,by simp,hp⟩
      have hp2 : 1 < (pivots F j).card := by omega
      obtain ⟨T,hT⟩ := Finset.card_pos.mp (by omega : 0 < (pivots F j).card)
      have he : ((pivots F j).erase T).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hT]
        omega
      obtain ⟨U,hU'⟩ := he
      obtain ⟨hne,hU⟩ := Finset.mem_erase.mp hU'
      have hpair : ∃ A B : Finset α, A ∈ pivots F j ∧ B ∈ pivots F j ∧
          A ≠ B ∧ A.card ≤ B.card := by
        rcases le_total T.card U.card with h | h
        · exact ⟨T,U,hT,hU,hne.symm,h⟩
        · exact ⟨U,T,hU,hT,hne,h⟩
      obtain ⟨A,B,hA,hB,hab,hc⟩ := hpair
      let F' := pivotTrade F j A B
      obtain ⟨hl,hsup,hcard,hw,hdeg,hdist,hst⟩ := trade_props hF hFJ hj hFs hA hB hab hc
      change F'.card = F.card at hcard
      change weight F + 1 ≤ weight F' at hw
      change degree F' j = degree F j + 1 at hdeg
      change (F \ F').card ≤ 1 at hdist
      have hpc := pivots_card hF j
      have hpc' := pivots_card hl j
      have hlt : (pivots F' j).card < q := by
        change (pivots F' j).card + 2 * degree F' j = F'.card at hpc'
        omega
      obtain ⟨G,hGl,hGJ,hGc,hGw,hGp⟩ := ih _ hlt F' hl hsup hst rfl
      have ht := missing_triangle F F' G
      exact ⟨G,hGl,hGJ,hGc.trans hcard,by omega,hGp⟩
  exact aux _ D hD hJ hs rfl

#print axioms balance_pivots
end
end UCSizeStability.Hered

