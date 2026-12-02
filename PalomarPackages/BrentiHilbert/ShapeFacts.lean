module
public import Branching
public import InitialResidual
public import NearRow
public import NegativeCriterion
public import Macaulay

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

def outsideRow (μ:YoungDiagram) : Finset (ℕ×ℕ) := μ.cells.filter (fun c=>c.1≠0)
def outsideCol (μ:YoungDiagram) : Finset (ℕ×ℕ) := μ.cells.filter (fun c=>c.2≠0)
def Drow (μ:YoungDiagram):ℕ := (outsideRow μ).card
def Dcol (μ:YoungDiagram):ℕ := (outsideCol μ).card

theorem Drow_eq (μ:YoungDiagram) : Drow μ=μ.card-μ.rowLen 0 := by
  have he:=Finset.card_filter_add_card_filter_not
    (s:=μ.cells) (fun c:ℕ×ℕ=>c.1=0)
  change (μ.row 0).card+(outsideRow μ).card=μ.card at he
  rw [←YoungDiagram.rowLen_eq_card] at he
  unfold Drow
  omega

theorem Dcol_eq (μ:YoungDiagram) : Dcol μ=μ.card-μ.colLen 0 := by
  have he:=Finset.card_filter_add_card_filter_not
    (s:=μ.cells) (fun c:ℕ×ℕ=>c.2=0)
  change (μ.col 0).card+(outsideCol μ).card=μ.card at he
  rw [←YoungDiagram.colLen_eq_card] at he
  unfold Dcol
  omega

theorem desc_le_Drow (μ:YoungDiagram) (T:Standard μ) : desc μ T≤Drow μ := by
  let g : ↥(descentSet μ T)→↥(outsideRow μ) := fun i=>⟨(T.val.symm (nextIdx μ i.val)).val,by
    have hd : Descends μ T i.val := (mem_filter.mp i.property).2
    exact mem_filter.mpr ⟨(T.val.symm (nextIdx μ i.val)).property,by
      change rowAt μ T (prevIdx μ i.val)<(T.val.symm (nextIdx μ i.val)).val.1 at hd
      omega⟩⟩
  have hg : Function.Injective g := by
    intro i j hh
    have hh' : T.val.symm (nextIdx μ i.val)=T.val.symm (nextIdx μ j.val) :=
      Subtype.ext (congrArg (fun z : ↥(outsideRow μ)=>z.val) hh)
    have hnext:=T.val.symm.injective hh'
    apply Subtype.ext
    apply Fin.ext
    have hval:=congrArg Fin.val hnext
    change i.val.val+1=j.val.val+1 at hval
    omega
  have hc:=Fintype.card_le_of_injective g hg
  simpa [desc,Drow] using hc

noncomputable def descFun (μ:YoungDiagram) : Fin (fcount μ)→ℕ :=
  fun i=>desc μ ((Fintype.equivFin (Standard μ)).symm i)

theorem specialization_eq_descPoly (μ:YoungDiagram) :
    schurSpecialization μ=descentPoly μ.card (descFun μ) := by
  classical
  unfold schurSpecialization descentPoly descFun
  apply Fintype.sum_equiv (Fintype.equivFin (Standard μ))
  intro T
  simp

theorem hilbert_large_shape (μ:YoungDiagram) (hm:16≤fcount μ)
    (hD:4*Drow μ+2≤fcount μ) : MacaulayAt μ.card (schurSpecialization μ) := by
  rw [←hilbertAt_iff_macaulay,specialization_eq_descPoly]
  exact large_descent_hilbert _ _ hm hD (fun i=>desc_le_Drow μ _)

theorem drop_Drow_bound (μ:YoungDiagram) (c:Corner μ) : Drow μ ≤ Drow (drop μ c)+1 := by
  have he:outsideRow (drop μ c)=(outsideRow μ).erase c.val.val := by
    ext a
    simp [outsideRow,drop,and_assoc]
  unfold Drow
  rw [he]
  by_cases h:c.val.val∈outsideRow μ
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

theorem drop_Dcol_bound (μ:YoungDiagram) (c:Corner μ) : Dcol μ ≤ Dcol (drop μ c)+1 := by
  have he:outsideCol (drop μ c)=(outsideCol μ).erase c.val.val := by
    ext a
    simp [outsideCol,drop,and_assoc]
  unfold Dcol
  rw [he]
  by_cases h:c.val.val∈outsideCol μ
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

theorem fcount_ge_drop (μ:YoungDiagram) (c:Corner μ) : fcount (drop μ c)≤fcount μ := by
  rw [fcount_branch μ (corners_positive μ c)]
  exact single_le_sum (f:=fun k:Corner μ=>fcount (drop μ k)) (fun _ _=>Nat.zero_le _) (mem_univ c)

theorem fcount_ge_two (μ:YoungDiagram) (c e:Corner μ) (h:c≠e) :
    fcount (drop μ c)+fcount (drop μ e)≤fcount μ := by
  classical
  rw [fcount_branch μ (corners_positive μ c)]
  calc
    _ = ∑ k∈({c,e}:Finset (Corner μ)),fcount (drop μ k) := (sum_pair h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)

noncomputable def rowMajor (μ:YoungDiagram):Standard μ := by
  let key : Cell μ→Lex (ℕ×ℕ):=fun c=>toLex c.val
  have hi:Function.Injective key:=fun a b h=>Subtype.ext (congrArg ofLex h)
  let r := (sortedRank key hi).trans (finCongr (by simp : Fintype.card (Cell μ)=μ.card))
  refine ⟨r,?_⟩
  intro a b hab
  by_cases he:a=b
  · simp [he]
  · apply le_of_lt
    change (sortedRank key hi a).val<(sortedRank key hi b).val
    apply (sortedRank_lt_iff key hi a b).mpr
    rw [show key a<key b ↔ a.val.1<b.val.1∨a.val.1=b.val.1∧a.val.2<b.val.2 from Prod.Lex.toLex_lt_toLex]
    rcases eq_or_lt_of_le (show a.val.1≤b.val.1 from hab.1) with h|h
    · exact Or.inr ⟨h,lt_of_le_of_ne hab.2 (fun h2=>he (Subtype.ext (Prod.ext h h2)))⟩
    · exact Or.inl h

theorem fcount_pos (μ:YoungDiagram) : 0<fcount μ :=
  Fintype.card_pos_iff.mpr ⟨rowMajor μ⟩

#print axioms hilbert_large_shape
end BrentiHilbert
