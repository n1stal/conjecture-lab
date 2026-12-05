module
public import DEF1978Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.ByContra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace DezaErdosFrankl1978

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- A pair of rows with the required intersection. -/
def fourGood (A B : Finset α) : Prop := (A ∩ B).card = 2

/-- A system all of whose distinct pairs are good. -/
def fourPairwise (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → fourGood A B

/-- Full star on a two-set. -/
def fourStar (F : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  F.filter (fun A => D ⊆ A)

/-- A large sunflower with prescribed two-element core. -/
def fourLarge (F : Finset (Finset α)) (D : Finset α) : Prop :=
  D.card = 2 ∧ ∃ S : Finset (Finset α), S ⊆ fourStar F D ∧
    9 ≤ S.card ∧ fourPairwise S

theorem mem_fourStar {F : Finset (Finset α)} {D A : Finset α} :
    A ∈ fourStar F D ↔ A ∈ F ∧ D ⊆ A := by
  simp [fourStar]

theorem fourGood_symm {A B : Finset α} (h : fourGood A B) : fourGood B A := by
  simpa [fourGood, Finset.inter_comm] using h

theorem fourPairwise_mono {F S : Finset (Finset α)}
    (h : fourPairwise F) (hS : S ⊆ F) : fourPairwise S :=
  fun A hA B hB hne => h A (hS hA) B (hS hB) hne

omit [DecidableEq α] in
theorem fourUniform_mono {F S : Finset (Finset α)}
    (h : Uniform 4 F) (hS : S ⊆ F) : Uniform 4 S :=
  fun A hA => h A (hS hA)

theorem fourTriple (F : Finset (Finset α)) (hg : TripleGood ({2} : Finset ℕ) F)
    {A B C : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    fourGood A B ∨ fourGood A C ∨ fourGood B C := by
  simpa only [fourGood, Finset.mem_singleton] using hg A hA B hB C hC hab hac hbc

/-- Equal cardinality and the core condition identify the full intersection. -/
theorem fourGood_inter_eq {D A B : Finset α} (hD : D.card = 2)
    (hA : D ⊆ A) (hB : D ⊆ B) (hg : fourGood A B) : A ∩ B = D := by
  apply (Finset.eq_of_subset_of_card_le (Finset.subset_inter hA hB) ?_).symm
  unfold fourGood at hg
  omega

theorem fourGood_of_petals_disjoint {D A B : Finset α} (hD : D.card = 2)
    (hA : D ⊆ A) (hB : D ⊆ B) (hdis : Disjoint (A \ D) (B \ D)) :
    fourGood A B := by
  have heq : A ∩ B = D := by
    ext x
    constructor
    · intro hx
      by_contra hnx
      exact (Finset.disjoint_left.mp hdis
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1, hnx⟩)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hnx⟩))
    · intro hx
      exact Finset.mem_inter.mpr ⟨hA hx,hB hx⟩
  simp [fourGood, heq, hD]

theorem fourPetals_disjoint {D A B : Finset α} (hD : D.card = 2)
    (hA : D ⊆ A) (hB : D ⊆ B) (hg : fourGood A B) :
    Disjoint (A \ D) (B \ D) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hin : x ∈ A ∩ B :=
    Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩
  rw [fourGood_inter_eq hD hA hB hg] at hin
  exact (Finset.mem_sdiff.mp hx).2 hin

theorem fourBad_of_avoid {D B A : Finset α} (hD : D.card = 2)
    (_hBD : D ⊆ B) (hAD : ¬ D ⊆ A) (hav : Disjoint (B \ D) A) :
    ¬ fourGood A B := by
  intro hgood
  have hsub : A ∩ B ⊆ D := by
    intro x hx
    by_contra hnx
    exact Finset.disjoint_left.mp hav
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,hnx⟩)
      (Finset.mem_inter.mp hx).1
  have hEq : A ∩ B = D :=
    Finset.eq_of_subset_of_card_le hsub (by unfold fourGood at hgood; omega)
  apply hAD
  rw [← hEq]
  exact Finset.inter_subset_left

theorem fourCard_cover {β γ : Type*} [DecidableEq γ] (S : Finset γ)
    (I : Finset β) (G : β → Finset γ) (b : ℕ)
    (hcover : S ⊆ I.biUnion G) (hG : ∀ i ∈ I, (G i).card ≤ b) :
    S.card ≤ I.card * b := by
  calc
    S.card ≤ (I.biUnion G).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ I, (G i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, b := Finset.sum_le_sum hG
    _ = I.card * b := by simp

theorem fourStar_mono {F G : Finset (Finset α)} (hFG : F ⊆ G) (D : Finset α) :
    fourStar F D ⊆ fourStar G D := by
  intro A hA
  obtain ⟨hAF,hAD⟩ := mem_fourStar.mp hA
  exact mem_fourStar.mpr ⟨hFG hAF,hAD⟩

theorem fourStar_sub {F : Finset (Finset α)} {D : Finset α} : fourStar F D ⊆ F :=
  fun _ hA => (mem_fourStar.mp hA).1

theorem fourLarge_mono {F G : Finset (Finset α)} {D : Finset α}
    (hFG : F ⊆ G) (h : fourLarge F D) : fourLarge G D := by
  obtain ⟨hD,S,hS,hs,hp⟩ := h
  exact ⟨hD,S,hS.trans (fourStar_mono hFG D),hs,hp⟩

/-- A row with four points is covered, together with every good neighbor,
    by its six two-subset stars. -/
theorem fourCover_good {F : Finset (Finset α)} {A B : Finset α}
    (hA : A.card = 4) (hB : B ∈ F) (h : B = A ∨ fourGood A B) :
    B ∈ (A.powersetCard 2).biUnion (fourStar F) := by
  obtain ⟨D,hDA,hDc,hDB⟩ : ∃ D : Finset α, D ⊆ A ∧ D.card = 2 ∧ D ⊆ B := by
    rcases h with hBA | hb
    · obtain ⟨D,hDA,hDc⟩ := Finset.exists_subset_card_eq
        (s := A) (n := 2) (by omega)
      exact ⟨D,hDA,hDc,by simpa [hBA] using hDA⟩
    · exact ⟨A ∩ B,Finset.inter_subset_left,hb,Finset.inter_subset_right⟩
  exact Finset.mem_biUnion.mpr
    ⟨D,Finset.mem_powersetCard.mpr ⟨hDA,hDc⟩,mem_fourStar.mpr ⟨hB,hDB⟩⟩

end DezaErdosFrankl1978
