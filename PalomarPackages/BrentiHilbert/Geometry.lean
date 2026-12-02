module
public import ComputableCount

@[expose] public section
open Finset
namespace BrentiHilbert

theorem exists_corner_above (μ:YoungDiagram) (a:Cell μ) : ∃ c:Corner μ,a≤c.val := by
  obtain ⟨b,hab,hb⟩:=Finset.exists_le_maximal μ.cells a.property
  refine ⟨⟨⟨b,hb.1⟩,?_⟩,hab⟩
  intro d hd
  apply Subtype.ext
  exact le_antisymm (hb.2 d.property hd) hd

theorem exists_corner (μ:YoungDiagram) (h:0<μ.card) : Nonempty (Corner μ) := by
  obtain ⟨a,ha⟩:=card_pos.mp h
  obtain ⟨c,_⟩:=exists_corner_above μ ⟨a,ha⟩
  exact ⟨c⟩

theorem rowLen_pos (μ:YoungDiagram) (h:0<μ.card) : 0<μ.rowLen 0 := by
  obtain ⟨a,ha⟩:=card_pos.mp h
  apply YoungDiagram.mem_iff_lt_rowLen.mp
  exact μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha

theorem colLen_pos (μ:YoungDiagram) (h:0<μ.card) : 0<μ.colLen 0 := by
  obtain ⟨a,ha⟩:=card_pos.mp h
  apply YoungDiagram.mem_iff_lt_colLen.mp
  exact μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ha

theorem top_rowLen_sum (μ:YoungDiagram) : μ.rowLen 0+Drow μ=μ.card := by
  have h:=Finset.card_filter_add_card_filter_not (s:=μ.cells) (fun c:ℕ×ℕ=>c.1=0)
  change (μ.row 0).card+Drow μ=μ.card at h
  rwa [←YoungDiagram.rowLen_eq_card] at h

theorem top_colLen_sum (μ:YoungDiagram) : μ.colLen 0+Dcol μ=μ.card := by
  have h:=Finset.card_filter_add_card_filter_not (s:=μ.cells) (fun c:ℕ×ℕ=>c.2=0)
  change (μ.col 0).card+Dcol μ=μ.card at h
  rwa [←YoungDiagram.colLen_eq_card] at h

theorem row1_le_Drow (μ:YoungDiagram) : μ.rowLen 1≤Drow μ := by
  rw [YoungDiagram.rowLen_eq_card]
  apply card_le_card
  intro x hx
  obtain ⟨h1,h2⟩:=YoungDiagram.mem_row_iff.mp hx
  exact mem_filter.mpr ⟨h1,by omega⟩

theorem top_corner (μ:YoungDiagram) (hp:0<μ.rowLen 0) (h: Drow μ<μ.rowLen 0) :
    ∃ c:Corner μ,c.val.val.1=0 := by
  let a:Cell μ:=⟨(0,μ.rowLen 0-1),YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩
  refine ⟨⟨a,?_⟩,rfl⟩
  intro d hd
  have hrow0 : d.val.1=0 := by
    by_contra hh
    have hd1:1≤d.val.1:=by omega
    have hcell:(1,μ.rowLen 0-1)∈μ:=μ.up_left_mem hd1 hd.2 d.property
    have hlen:=YoungDiagram.mem_iff_lt_rowLen.mp hcell
    have h1:=row1_le_Drow μ
    omega
  apply Subtype.ext
  apply Prod.ext
  · exact hrow0
  · have ht: d.val.2<μ.rowLen 0 := by
      apply YoungDiagram.mem_iff_lt_rowLen.mp
      have hmem : (d.val.1,d.val.2)∈μ := d.property
      rwa [hrow0] at hmem
    have hh:μ.rowLen 0-1≤d.val.2:=hd.2
    change d.val.2=μ.rowLen 0-1
    omega

theorem outside_corner (μ:YoungDiagram) (h:0<Drow μ) :
    ∃ c:Corner μ,c.val.val.1≠0 := by
  obtain ⟨a,ha⟩:=card_pos.mp h
  obtain ⟨h1,h2⟩:=mem_filter.mp ha
  obtain ⟨c,hc⟩:=exists_corner_above μ ⟨a,h1⟩
  refine ⟨c,?_⟩
  have hle:a.1≤c.val.val.1:=hc.1
  omega

theorem all_row_corners_eq (μ:YoungDiagram) (c e:Corner μ)
    (hc:c.val.val.1=0) (he:e.val.val.1=0) : c=e := by
  have hrow:c.val.val.1=e.val.val.1:=hc.trans he.symm
  rcases le_total c.val.val.2 e.val.val.2 with h|h
  · apply Subtype.ext
    exact (c.property e.val ⟨hrow.le,h⟩).symm
  · apply Subtype.ext
    exact e.property c.val ⟨hrow.symm.le,h⟩

theorem drop_Drow_exact (μ:YoungDiagram) (c:Corner μ) :
    Drow (drop μ c)=if c.val.val.1=0 then Drow μ else Drow μ-1 := by
  have he:outsideRow (drop μ c)=(outsideRow μ).erase c.val.val:=by
    ext a
    simp [outsideRow,drop,and_assoc]
  unfold Drow
  rw [he]
  by_cases h:c.val.val.1=0
  · rw [ite_eq_left h,erase_eq_of_notMem]
    simp [outsideRow,h]
  · rw [ite_eq_right h,card_erase_of_mem]
    exact mem_filter.mpr ⟨c.val.property,h⟩

theorem drop_Dcol_exact (μ:YoungDiagram) (c:Corner μ) :
    Dcol (drop μ c)=if c.val.val.2=0 then Dcol μ else Dcol μ-1 := by
  have he:outsideCol (drop μ c)=(outsideCol μ).erase c.val.val:=by
    ext a
    simp [outsideCol,drop,and_assoc]
  unfold Dcol
  rw [he]
  by_cases h:c.val.val.2=0
  · rw [ite_eq_left h,erase_eq_of_notMem]
    simp [outsideCol,h]
  · rw [ite_eq_right h,card_erase_of_mem]
    exact mem_filter.mpr ⟨c.val.property,h⟩

def swapCell (μ:YoungDiagram) : Cell μ.transpose≃Cell μ where
  toFun c:=⟨c.val.swap,YoungDiagram.mem_transpose.mp c.property⟩
  invFun c:=⟨c.val.swap,YoungDiagram.mem_transpose.mpr (by simp)⟩
  left_inv c:=Subtype.ext (Prod.swap_swap _)
  right_inv c:=Subtype.ext (Prod.swap_swap _)

theorem transpose_card (μ:YoungDiagram) : μ.transpose.card=μ.card := by
  have h:=Fintype.card_congr (swapCell μ)
  simp

def transposeT (μ:YoungDiagram) (T:Standard μ) : Standard μ.transpose :=
  ⟨(swapCell μ).trans (T.val.trans (finCongr (transpose_card μ).symm)),by
    intro a b hab
    exact T.property ⟨hab.2,hab.1⟩⟩

theorem transposeT_injective (μ:YoungDiagram) : Function.Injective (transposeT μ) := by
  intro T S h
  apply Subtype.ext
  ext c
  have hh:=congrArg (fun V:Standard μ.transpose=>(V.val ((swapCell μ).symm c)).val) h
  simpa [transposeT] using hh

theorem fcount_transpose (μ:YoungDiagram) : fcount μ.transpose=fcount μ := by
  apply le_antisymm
  · have h:=Fintype.card_le_of_injective (transposeT μ.transpose) (transposeT_injective μ.transpose)
    change fcount μ.transpose≤fcount μ.transpose.transpose at h
    simpa using h
  · exact Fintype.card_le_of_injective (transposeT μ) (transposeT_injective μ)

theorem Drow_transpose (μ:YoungDiagram) : Drow μ.transpose=Dcol μ := by
  rw [Drow_eq,Dcol_eq,transpose_card,YoungDiagram.rowLen_transpose]

theorem Dcol_transpose (μ:YoungDiagram) : Dcol μ.transpose=Drow μ := by
  rw [Dcol_eq,Drow_eq,transpose_card,YoungDiagram.colLen_transpose]

#print axioms fcount_transpose
end BrentiHilbert
