module

public import FRCritical.FRRising
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! A proof of Falgas-Ravry's staircase for the specified ground type, including
a possible unused element. The inductive strong conclusion keeps a missing
coordinate on every selected row; this is what guarantees no double-count. -/
namespace FalgasRavry

open Finset
variable {α : Type*} [DecidableEq α]

def Separating (F : Family α) : Prop :=
  ∀ i j : α, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)

def occurrence (F : Family α) (i : α) : Family α := F.filter (fun A => i ∈ A)

def weight (l : ℕ) (F : Family α) : ℕ := ∑ A ∈ F, A.card.choose l

theorem witness_of_degrees {F : Family α} (hSep : Separating F)
    {i j : α} (hne : i ≠ j) (hdeg : (occurrence F i).card ≤ (occurrence F j).card) :
    ∃ A ∈ F, i ∉ A ∧ j ∈ A := by
  by_contra! hx
  have hsub : occurrence F j ⊆ occurrence F i := by
    intro A hA
    obtain ⟨hAF, hAj⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hAF, by by_contra h; exact hx A hAF h hAj⟩
  have eq := Finset.eq_of_subset_of_card_le hsub hdeg
  obtain ⟨A, hAF, hA⟩ := hSep i j hne
  rcases hA with h | h
  · have ha : A ∈ occurrence F i := Finset.mem_filter.mpr ⟨hAF,h.1⟩
    rw [← eq] at ha
    exact h.2 (Finset.mem_filter.mp ha).2
  · exact hx A hAF h.2 h.1

theorem union_of_nonempty {F : Family α} (hF : UnionClosed F)
    (G : Family α) (hsub : G ⊆ F) (hn : G.Nonempty) :
    (G.biUnion id) ∈ F := by
  classical
  induction G using Finset.induction_on with
  | empty => simp at hn
  | @insert A G _ ih =>
    have hA : A ∈ F := hsub (Finset.mem_insert_self _ _)
    by_cases he : G.Nonempty
    · have hz := ih (fun _ h => hsub (Finset.mem_insert_of_mem h)) he
      simpa [Finset.biUnion_insert] using hF A hA _ hz
    · have h0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simpa [h0] using hA

/-- An explicit block of |S|−1 rows from the original family, carrying the
entire staircase weight and admitting a named absent coordinate in S. -/
theorem staircase_on {F : Family α} (hF : UnionClosed F) (hSep : Separating F)
    (l : ℕ) (hl : 1 ≤ l) (S : Finset α) :
    ∃ T : Family α, T ⊆ F ∧ T.card = S.card - 1 ∧
      (∀ A ∈ T, ∃ j ∈ S, j ∉ A) ∧ S.card.choose (l+1) ≤ weight l T := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ 1
    · refine ⟨∅, by simp, by simp; omega, by simp, ?_⟩
      simp [weight, Nat.choose_eq_zero_of_lt (show S.card < l+1 by omega)]
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => (occurrence F j).card) hS
    let V := S.erase i
    have hcard : V.card + 1 = S.card := Finset.card_erase_add_one hi
    have hv : V.Nonempty := Finset.card_pos.mp (by omega)
    let G : Family α := F.filter (fun A => i ∉ A)
    have reach (j : α) (hj : j ∈ V) : ∃ A ∈ G, j ∈ A := by
      obtain ⟨hne,hjS⟩ := Finset.mem_erase.mp hj
      obtain ⟨A,hAF,hnA,hjA⟩ := witness_of_degrees hSep (Ne.symm hne) (hmin j hjS)
      exact ⟨A, Finset.mem_filter.mpr ⟨hAF, hnA⟩, hjA⟩
    have hG : G.Nonempty := by
      obtain ⟨j,hj⟩ := hv
      obtain ⟨A,hA,_⟩ := reach j hj
      exact ⟨A,hA⟩
    let X := G.biUnion id
    have hX : X ∈ F := union_of_nonempty hF G (Finset.filter_subset _ _) hG
    have hXi : i ∉ X := by
      intro hh
      obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hh
      exact (Finset.mem_filter.mp hA).2 hiA
    have hVX : V ⊆ X := by
      intro j hj
      obtain ⟨A,hA,hjA⟩ := reach j hj
      exact Finset.mem_biUnion.mpr ⟨A,hA,hjA⟩
    have hproper : V ⊂ S := Finset.erase_ssubset hi
    obtain ⟨T,hTF,hTN,hmiss,hW⟩ := ih V hproper
    have hnXT : X ∉ T := by
      intro h
      obtain ⟨j,hj,hnj⟩ := hmiss X h
      exact hnj (hVX hj)
    refine ⟨insert X T, Finset.insert_subset hX hTF, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnXT, hTN]
      omega
    · intro A h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨i,hi,hXi⟩
      · obtain ⟨j,hj,v⟩ := hmiss A h
        exact ⟨j,(Finset.mem_erase.mp hj).2,v⟩
    · rw [← hcard, Nat.choose_succ_succ', weight, Finset.sum_insert hnXT]
      exact Nat.add_le_add (Nat.choose_le_choose l (Finset.card_le_card hVX)) hW

theorem staircase [Fintype α] {F : Family α} (hF : UnionClosed F) (hSep : Separating F)
    {l : ℕ} (hl : 1 ≤ l) :
    ∃ T : Family α, T ⊆ F ∧ T.card = Fintype.card α - 1 ∧
      (Fintype.card α).choose (l+1) ≤ weight l T := by
  obtain ⟨T,hT,hN,_,hW⟩ := staircase_on hF hSep l hl (Finset.univ : Finset α)
  exact ⟨T,hT,by simpa using hN,by simpa using hW⟩

end FalgasRavry
