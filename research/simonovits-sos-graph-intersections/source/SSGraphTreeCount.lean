module
public import SSGraphTreeLower
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- When distinct rows have fewer than r common elements, one can retain
at most r elements from each row, injectively (keep small rows verbatim). -/
theorem tree_private_subsets {β : Type} [Fintype β] [DecidableEq β] (F:Finset (Finset β))
    (r : ℕ) (h:∀ G∈F,∀ H∈F,G≠H → (G∩H).card<r) :
    F.card ≤ ∑ j∈range (r+1), (Fintype.card β).choose j := by
  classical
  have hx (G : Finset β) : ∃ S⊆G,S.card=min r G.card :=
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose w hw hcard using hx
  let A:=(range (r+1)).biUnion (fun j=>(univ : Finset β).powersetCard j)
  have hFA:F.card≤A.card := by
    apply card_le_card_of_injOn w
    · intro G hG
      apply mem_biUnion.mpr
      refine ⟨(w G).card,mem_range.mpr (by rw [hcard];omega),?_⟩
      exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    · intro G hG H hH hwEq
      by_contra hne
      have hGH:=h G hG H hH hne
      have hsub:w G⊆G∩H:=subset_inter (hw G) (by rw [hwEq];exact hw H)
      have hsmall : (w G).card<r := lt_of_le_of_lt (card_le_card hsub) hGH
      have hc':(w G).card=(w H).card:=congrArg card hwEq
      have hGC:G.card=(w G).card := by have:=hcard G;omega
      have hHC:H.card=(w H).card := by have:=hcard H;omega
      exact hne ((eq_of_subset_of_card_le (hw G) hGC.le).symm.trans
        (hwEq.trans (eq_of_subset_of_card_le (hw H) hHC.le)))
  have hA:A.card≤∑ j∈range (r+1), ((univ : Finset β).powersetCard j).card :=
    card_biUnion_le
  simpa [Finset.card_powersetCard] using hFA.trans hA

/-- Maximum over distinct families of literal graphs satisfying the exact
whole-pair-intersection tree predicate. -/
noncomputable def treeMax (n:ℕ) : ℕ :=
  ((univ : Finset (Finset (Graph n))).filter (FamilyOK TreeTarget)).sup Finset.card

lemma tree_le_max {n:ℕ} {F:Finset (Graph n)} (hF:FamilyOK TreeTarget F) :
    F.card≤treeMax n := Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,hF⟩)

theorem tree_count_upper (n:ℕ) : treeMax n ≤ ∑ j∈range (n+1),(n*n).choose j := by
  classical
  apply Finset.sup_le
  intro F hF
  have hh:FamilyOK TreeTarget F:=(mem_filter.mp hF).2
  have h:=tree_private_subsets F n
    (fun G hG H hH hne=>treeTarget_card_lt (hh.2 G hG H hH hne))
  simpa only [Edge,Vtx,Fintype.card_prod,Fintype.card_fin] using h

theorem tree_count_exp_upper {n:ℕ} (hn:0<n) :
    (treeMax n : ℝ) ≤ (Real.exp 1*(n:ℝ))^n := by
  have he : n≤n*n := by nlinarith
  have h:=Real.sum_choose_le_exp_pow he
  have heq : (Real.exp 1/(n:ℝ)*(n*n:ℕ):ℝ)=Real.exp 1*(n:ℝ) := by
    push_cast; field_simp
  rw [heq] at h
  have h1 : ((treeMax n:ℕ):ℝ) ≤ ∑ j∈range (n+1), ((n*n).choose j:ℝ) := by
    exact_mod_cast tree_count_upper n
  exact h1.trans h

/-- The explicit backbone construction, written at arbitrary total size. -/
theorem tree_count_lower {n b:ℕ} (hb:2≤b) (hbn:b≤n) : b^(n-b) ≤ treeMax n := by
  have he:b-2+2=b:=by omega
  have he' : b-2+2+(n-b)=n:=by omega
  obtain ⟨F,hF,hc⟩:=tree_backbone_lower (b-2) (n-b)
  have ht:=tree_le_max hF
  rw [hc,he',he] at ht
  exact ht

end SSGraphIntersections
