module
public import QCLabels
@[expose] public section

namespace QC
open Finset
variable {S E : Type*} [DecidableEq E]

def accepted (ok : S → E → Bool) (step : S → E → S) :
    S → List E → Finset E → Finset E
  | _, [], _ => ∅
  | s, e::es, A => if e ∈ A ∧ ok s e = true then
      insert e (accepted ok step (step s e) es A)
    else accepted ok step s es A

def rejected (ok : S → E → Bool) (step : S → E → S) :
    S → List E → Finset E → Finset E
  | _, [], _ => ∅
  | s, e::es, B => if e ∈ B then rejected ok step (step s e) es B
    else if ok s e = false then insert e (rejected ok step s es B)
    else rejected ok step s es B

theorem accepted_subset_list (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A : Finset E) :
    accepted ok step s es A ⊆ es.toFinset := by
  induction es generalizing s with
  | nil => simp [accepted]
  | cons e es ih =>
    rw [accepted, List.toFinset_cons]
    split
    · exact insert_subset_insert e (ih (step s e))
    · exact (ih s).trans (subset_insert _ _)

theorem accepted_subset_input (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A : Finset E) :
    accepted ok step s es A ⊆ A := by
  induction es generalizing s with
  | nil => simp [accepted]
  | cons e es ih =>
    rw [accepted]
    split
    · exact insert_subset_iff.mpr ⟨by aesop, ih _⟩
    · exact ih _

theorem rejected_subset_list (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (B : Finset E) :
    rejected ok step s es B ⊆ es.toFinset := by
  induction es generalizing s with
  | nil => simp [rejected]
  | cons e es ih =>
    rw [rejected, List.toFinset_cons]
    split
    · exact (ih _).trans (subset_insert _ _)
    · split
      · exact insert_subset_insert e (ih _)
      · exact (ih _).trans (subset_insert _ _)

theorem accepted_congr (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A B : Finset E)
    (h : ∀ e ∈ es, e ∈ A ↔ e ∈ B) :
    accepted ok step s es A = accepted ok step s es B := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [accepted]
    have he := h e (by simp)
    have h' : ∀ e' ∈ es, e' ∈ A ↔ e' ∈ B := fun e' he' => h e' (by simp [he'])
    by_cases hA : e ∈ A <;> by_cases hok : ok s e = true <;>
      simp [hA, ← he, hok, ih _ h']

theorem rejected_congr (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A B : Finset E)
    (h : ∀ e ∈ es, e ∈ A ↔ e ∈ B) :
    rejected ok step s es A = rejected ok step s es B := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [rejected]
    have he := h e (by simp)
    have h' : ∀ e' ∈ es, e' ∈ A ↔ e' ∈ B := fun e' he' => h e' (by simp [he'])
    by_cases hA : e ∈ A <;> by_cases hok : ok s e = false <;>
      simp [hA, ← he, hok, ih _ h']

theorem rejected_disjoint (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (B : Finset E) :
    Disjoint (rejected ok step s es B) B := by
  induction es generalizing s with
  | nil => simp [rejected]
  | cons e es ih =>
    rw [rejected]
    split
    · exact ih _
    · split
      · exact disjoint_insert_left.mpr ⟨by assumption,ih _⟩
      · exact ih _

theorem accepted_erase_head (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A : Finset E) {e : E} (he : e ∉ es) :
    accepted ok step s es (A.erase e) = accepted ok step s es A := by
  apply accepted_congr
  intro a ha
  have hne : a ≠ e := fun h => he (h ▸ ha)
  simp [hne]

theorem rejected_erase_head (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A : Finset E) {e : E} (he : e ∉ es) :
    rejected ok step s es (A.erase e) = rejected ok step s es A := by
  apply rejected_congr
  intro a ha
  have hne : a ≠ e := fun h => he (h ▸ ha)
  simp [hne]

theorem accepted_idem (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A : Finset E) (hn : es.Nodup) :
    accepted ok step s es (accepted ok step s es A) = accepted ok step s es A := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hne,hn'⟩ := List.nodup_cons.mp hn
    by_cases h : e ∈ A ∧ ok s e = true
    · have ha : accepted ok step s (e::es) A = insert e (accepted ok step (step s e) es A) := by
        simp [accepted,h]
      rw [ha, accepted, ite_eq_left ⟨mem_insert_self _ _,h.2⟩]
      congr 1
      rw [accepted_congr ok step (step s e) es (insert e (accepted ok step (step s e) es A))
        (accepted ok step (step s e) es A) (by
          intro a ha
          have hne' : a ≠ e := fun h => hne (h ▸ ha)
          simp [hne'])]
      exact ih _ hn'
    · have hnot : e ∉ accepted ok step s es A := fun he =>
        hne (List.mem_toFinset.mp (accepted_subset_list ok step s es A he))
      have ha : accepted ok step s (e::es) A = accepted ok step s es A := by
        simp [accepted,h]
      rw [ha, accepted, ite_eq_right (fun H => hnot H.1)]
      exact ih _ hn'

-- Pointwise fibre criterion: selected edges agree with the accepted set,
-- and every extra selected edge lies in the rejected options.
theorem fibre_iff (ok : S → E → Bool) (step : S → E → S)
    (s : S) (es : List E) (A B : Finset E) (hn : es.Nodup)
    (hA : A ⊆ es.toFinset) (hB : accepted ok step s es B = B) :
    accepted ok step s es A = B ↔ B ⊆ A ∧ A \ B ⊆ rejected ok step s es B := by
  induction es generalizing s A B with
  | nil =>
    have hAe : A = ∅ := by simpa using hA
    have hBe : B = ∅ := hB.symm
    simp [hAe,hBe,accepted,rejected]
  | cons e es ih =>
    obtain ⟨hne,hn'⟩ := List.nodup_cons.mp hn
    let A' := A.erase e
    let B' := B.erase e
    have hA' : A' ⊆ es.toFinset := by
      intro a ha
      have hh := Finset.mem_erase.mp ha
      have hm := List.mem_toFinset.mp (hA hh.2)
      exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hh.1)
    have heA : ∀ t : S, accepted ok step t es A = accepted ok step t es A' :=
      fun t => (accepted_erase_head ok step t es A hne).symm
    have heB : ∀ t : S, accepted ok step t es B = accepted ok step t es B' :=
      fun t => (accepted_erase_head ok step t es B hne).symm
    have hrB : ∀ t : S, rejected ok step t es B = rejected ok step t es B' :=
      fun t => (rejected_erase_head ok step t es B hne).symm
    have hnot : ∀ t : S, ∀ C : Finset E, e ∉ accepted ok step t es C := by
      intro t C he
      exact hne (List.mem_toFinset.mp (accepted_subset_list ok step t es C he))
    have hnotr : ∀ t : S, ∀ C : Finset E, e ∉ rejected ok step t es C := by
      intro t C he
      exact hne (List.mem_toFinset.mp (rejected_subset_list ok step t es C he))
    by_cases he : e ∈ B
    · have hok : ok s e = true := by
        by_contra hh
        rw [accepted, ite_eq_right (fun h => hh h.2)] at hB
        exact hnot s B (hB.symm ▸ he)
      have hb' : accepted ok step (step s e) es B' = B' := by
        rw [accepted, ite_eq_left ⟨he,hok⟩, heB] at hB
        have h := congrArg (fun C : Finset E => C.erase e) hB
        simpa [B',erase_insert,hnot] using h
      rw [rejected, ite_eq_left he, hrB]
      by_cases ha : e ∈ A
      · rw [accepted, ite_eq_left ⟨ha,hok⟩, heA]
        have hside : insert e (accepted ok step (step s e) es A') = B ↔
            accepted ok step (step s e) es A' = B' := by
          constructor
          · intro h
            have hh := congrArg (fun C : Finset E => C.erase e) h
            simpa [B',erase_insert,hnot] using hh
          · intro h
            rw [h]
            exact insert_erase he
        rw [hside, ih (step s e) A' B' hn' hA' hb']
        have hsub : B' ⊆ A' ↔ B ⊆ A := by
          constructor
          · intro h a hb
            by_cases hax : a=e
            · simpa [hax] using ha
            · exact (mem_erase.mp (h (mem_erase.mpr ⟨hax,hb⟩))).2
          · intro h a hb
            exact mem_erase.mpr ⟨(mem_erase.mp hb).1,h (mem_erase.mp hb).2⟩
        have hs : A' \ B' = A \ B := by
          ext a
          by_cases h : a=e <;> simp [A',B',h,ha,he]
        rw [hsub,hs]
      · rw [accepted, ite_eq_right (fun h => ha h.1), heA]
        constructor
        · intro h
          exact (hnot s A' (h.symm ▸ he)).elim
        · intro h
          exact (ha (h.1 he)).elim
    · have hb' : B' = B := erase_eq_of_notMem he
      have hb0 : accepted ok step s es B = B := by
        rw [accepted, ite_eq_right (fun h => he h.1)] at hB
        exact hB
      have hb'0 : accepted ok step s es B' = B' := by simpa [hb'] using hb0
      rw [rejected, ite_eq_right he, hrB]
      by_cases hok : ok s e = true
      · have hfalse : ¬ ok s e = false := by simp [hok]
        rw [ite_eq_right hfalse]
        by_cases ha : e ∈ A
        · rw [accepted, ite_eq_left ⟨ha,hok⟩]
          constructor
          · intro h
            exact (he (h ▸ mem_insert_self _ _)).elim
          · intro h
            exact (hnotr s B' (h.2 (mem_sdiff.mpr ⟨ha,he⟩))).elim
        · rw [accepted, ite_eq_right (fun h => ha h.1), heA, ← hb', ih s A' B' hn' hA' hb'0]
          have ha' : A'=A := erase_eq_of_notMem ha
          rw [ha',hb']
      · have hof : ok s e = false := Bool.eq_false_of_not_eq_true hok
        rw [ite_eq_left hof, accepted, ite_eq_right (fun h => hok h.2), heA, ← hb',
          ih s A' B' hn' hA' hb'0]
        have hsub : B' ⊆ A' ↔ B' ⊆ A := by
          constructor
          · intro h a ha
            exact (mem_erase.mp (h ha)).2
          · intro h a ha
            exact mem_erase.mpr ⟨(mem_erase.mp ha).1,h ha⟩
        have hs : A' \ B' ⊆ rejected ok step s es B' ↔
            A \ B' ⊆ insert e (rejected ok step s es B') := by
          constructor
          · intro h a ha
            by_cases hax : a=e
            · simp [hax]
            · exact mem_insert_of_mem (h (mem_sdiff.mpr
                ⟨mem_erase.mpr ⟨hax,(mem_sdiff.mp ha).1⟩,(mem_sdiff.mp ha).2⟩))
          · intro h a ha
            have hax := (mem_erase.mp (mem_sdiff.mp ha).1).1
            exact (mem_insert.mp (h (mem_sdiff.mpr
              ⟨(mem_erase.mp (mem_sdiff.mp ha).1).2,(mem_sdiff.mp ha).2⟩))).resolve_left hax
        rw [hsub,hs]
end QC
