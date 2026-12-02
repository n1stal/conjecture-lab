module
public import SmallBounds
public import PositiveExceptions
public import SourceFidelity

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem small_positive_7 (μ:YoungDiagram) (hn:μ.card=7) (hr:2≤Drow μ) (hc:2≤Dcol μ) : MacaulayAt μ.card (schurSpecialization μ) := by
  have hsum:μ.rowLens.sum=7:=μ.sum_rowLens_eq_card.trans hn
  have hm:=possible_7 μ.rowLens hsum μ.pos_of_mem_rowLens μ.rowLens_sorted.pairwise
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hshape : μ.cells=YoungDiagram.cellsOfRowLens μ.rowLens:=(congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ:=μ))).symm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hs : μ.cells=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=0:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=1:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_2_2_1_1_1
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_2_2_2_1
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_3_1_1_1_1
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=35:=by rw [fcount_compute μ 7 (by omega),hs,cnt_3_2_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=21:=by rw [fcount_compute μ 7 (by omega),hs,cnt_3_2_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=21:=by rw [fcount_compute μ 7 (by omega),hs,cnt_3_3_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=20:=by rw [fcount_compute μ 7 (by omega),hs,cnt_4_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=35:=by rw [fcount_compute μ 7 (by omega),hs,cnt_4_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_4_3
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_5_1_1
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_5_2
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=1:=by unfold Drow outsideRow;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=0:=by unfold Drow outsideRow;rw [hs];decide
    omega
theorem small_positive_8 (μ:YoungDiagram) (hn:μ.card=8) (hr:2≤Drow μ) (hc:2≤Dcol μ) : MacaulayAt μ.card (schurSpecialization μ) := by
  have hsum:μ.rowLens.sum=8:=μ.sum_rowLens_eq_card.trans hn
  have hm:=possible_8 μ.rowLens hsum μ.pos_of_mem_rowLens μ.rowLens_sorted.pairwise
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hshape : μ.cells=YoungDiagram.cellsOfRowLens μ.rowLens:=(congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ:=μ))).symm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hs : μ.cells=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=0:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=1:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_2_2_1_1_1_1
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=28:=by rw [fcount_compute μ 8 (by omega),hs,cnt_2_2_2_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_2_2_2_2
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_3_1_1_1_1_1
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=64:=by rw [fcount_compute μ 8 (by omega),hs,cnt_3_2_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=70:=by rw [fcount_compute μ 8 (by omega),hs,cnt_3_2_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=56:=by rw [fcount_compute μ 8 (by omega),hs,cnt_3_3_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=42:=by rw [fcount_compute μ 8 (by omega),hs,cnt_3_3_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=35:=by rw [fcount_compute μ 8 (by omega),hs,cnt_4_1_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=90:=by rw [fcount_compute μ 8 (by omega),hs,cnt_4_2_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=56:=by rw [fcount_compute μ 8 (by omega),hs,cnt_4_2_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=70:=by rw [fcount_compute μ 8 (by omega),hs,cnt_4_3_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_4_4
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=35:=by rw [fcount_compute μ 8 (by omega),hs,cnt_5_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=64:=by rw [fcount_compute μ 8 (by omega),hs,cnt_5_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=28:=by rw [fcount_compute μ 8 (by omega),hs,cnt_5_3]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=2:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=21:=by rw [fcount_compute μ 8 (by omega),hs,cnt_6_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=2:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=20:=by rw [fcount_compute μ 8 (by omega),hs,cnt_6_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=1:=by unfold Drow outsideRow;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=0:=by unfold Drow outsideRow;rw [hs];decide
    omega
theorem small_positive_9 (μ:YoungDiagram) (hn:μ.card=9) (hr:2≤Drow μ) (hc:2≤Dcol μ) : MacaulayAt μ.card (schurSpecialization μ) := by
  have hsum:μ.rowLens.sum=9:=μ.sum_rowLens_eq_card.trans hn
  have hm:=possible_9 μ.rowLens hsum μ.pos_of_mem_rowLens μ.rowLens_sorted.pairwise
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hshape : μ.cells=YoungDiagram.cellsOfRowLens μ.rowLens:=(congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ:=μ))).symm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hs : μ.cells=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=0:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Dcol μ=1:=by unfold Dcol outsideCol;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    rw [schur_via_weight,hn,hs]
    exact hilbert_2_2_1_1_1_1_1
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=7:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=48:=by rw [fcount_compute μ 9 (by omega),hs,cnt_2_2_2_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=7:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=42:=by rw [fcount_compute μ 9 (by omega),hs,cnt_2_2_2_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=28:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_1_1_1_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=105:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_2_1_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=162:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_2_2_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=84:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_2_2_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=120:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_3_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=168:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_3_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=6:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=42:=by rw [fcount_compute μ 9 (by omega),hs,cnt_3_3_3]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=56:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_1_1_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=189:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_2_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=216:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_2_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=216:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_3_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=168:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_3_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=5:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=84:=by rw [fcount_compute μ 9 (by omega),hs,cnt_4_4_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=70:=by rw [fcount_compute μ 9 (by omega),hs,cnt_5_1_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=189:=by rw [fcount_compute μ 9 (by omega),hs,cnt_5_2_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=120:=by rw [fcount_compute μ 9 (by omega),hs,cnt_5_2_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=162:=by rw [fcount_compute μ 9 (by omega),hs,cnt_5_3_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=4:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=42:=by rw [fcount_compute μ 9 (by omega),hs,cnt_5_4]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=56:=by rw [fcount_compute μ 9 (by omega),hs,cnt_6_1_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=105:=by rw [fcount_compute μ 9 (by omega),hs,cnt_6_2_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=3:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=48:=by rw [fcount_compute μ 9 (by omega),hs,cnt_6_3]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(2,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=2:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=28:=by rw [fcount_compute μ 9 (by omega),hs,cnt_7_1_1]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(1,1)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=2:=by unfold Drow outsideRow;rw [hs];decide
    have hm:fcount μ=27:=by rw [fcount_compute μ 9 (by omega),hs,cnt_7_2]
    apply hilbert_large_shape μ <;> omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=1:=by unfold Drow outsideRow;rw [hs];decide
    omega
  · have hs : μ.cells=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8)} : Finset (ℕ×ℕ)) := by
      rw [hshape,h]
      decide
    have h0:Drow μ=0:=by unfold Drow outsideRow;rw [hs];decide
    omega
theorem Dcol_iff_source (μ:YoungDiagram) (hn:7≤μ.card) :
    2≤Dcol μ ↔ 4≤μ.rowLen 0+μ.rowLen 1 := by
  constructor
  · intro hc
    by_contra! h
    have hr:=firstRow_two μ (by omega)
    by_cases h3:μ.rowLen 0=3
    · have h1 : μ.rowLen 1=0:=by omega
      have hDR:Drow μ=0:=by
        apply card_eq_zero.mpr
        ext a
        simp only [outsideRow,mem_filter,notMem_empty,iff_false,not_and]
        intro ha hnon
        have hm:(1,a.2)∈μ:=μ.up_left_mem (by omega) (le_refl _) ha
        have hh:=YoungDiagram.mem_iff_lt_rowLen.mp hm
        omega
      have hs:=top_rowLen_sum μ
      omega
    · have h2:μ.rowLen 0=2:=by omega
      have h1:μ.rowLen 1≤1:=by omega
      have hcsub:outsideCol μ⊆{(0,1)}:=by
        intro a ha
        obtain ⟨hm,hcol⟩:=mem_filter.mp ha
        have htop:(0,a.2)∈μ:=μ.up_left_mem (Nat.zero_le _) (le_refl _) hm
        have hb:=YoungDiagram.mem_iff_lt_rowLen.mp htop
        have hc1:a.2=1:=by omega
        have hr0:a.1=0:=by
          by_contra hne
          have hlow:(1,a.2)∈μ:=μ.up_left_mem (by omega) (le_refl _) hm
          have hh:=YoungDiagram.mem_iff_lt_rowLen.mp hlow
          omega
        exact mem_singleton.mpr (Prod.ext hr0 hc1)
      have hcard:=card_le_card hcsub
      simp only [card_singleton] at hcard
      unfold Dcol at hc
      omega
  · intro h
    by_contra! hc
    have hrow:=rowLen_le_Dcol_succ μ
    have hanti:=μ.rowLen_anti 0 1 (by omega)
    have hr0:μ.rowLen 0=2:=by omega
    have hr1:μ.rowLen 1=2:=by omega
    have ha:(0,1)∈outsideCol μ:=mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),by decide⟩
    have hb:(1,1)∈outsideCol μ:=mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),by decide⟩
    have hs:({(0,1),(1,1)}:Finset (ℕ×ℕ))⊆outsideCol μ:=by exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
    have hh:=card_le_card hs
    have hc2:({(0,1),(1,1)}:Finset (ℕ×ℕ)).card=2:=by decide
    rw [hc2] at hh
    unfold Dcol at hc
    omega

/-- Brenti's Conjecture 5.7, with the exact numerical Hilbert polynomial
criterion of his Theorem 2.5. Principal specialization is the actual
classical SSYT evaluation by schurSpecialization_is_mathlibSSYT. -/
theorem brenti_conjecture_5_7 (μ:YoungDiagram) (hn:7≤μ.card) :
    MacaulayAt μ.card (schurSpecialization μ) ↔ 4≤μ.rowLen 0+μ.rowLen 1 := by
  rw [←Dcol_iff_source μ hn]
  constructor
  · intro H
    by_contra! hc
    by_cases h0:Dcol μ=0
    · exact not_hilbert_col μ hn h0 H
    · have h1:Dcol μ=1:=by omega
      exact not_hilbert_near_col μ hn h1 H
  · intro hc
    by_cases h0:Drow μ=0
    · exact hilbert_row μ h0
    · by_cases h1:Drow μ=1
      · exact hilbert_near_row μ hn h1
      · have hr:2≤Drow μ:=by omega
        by_cases hbig:10≤μ.card
        · exact general_positive μ hbig hr hc
        · by_cases h7:μ.card=7
          · exact small_positive_7 μ h7 hr hc
          · by_cases h8:μ.card=8
            · exact small_positive_8 μ h8 hr hc
            · exact small_positive_9 μ (by omega) hr hc

#print axioms brenti_conjecture_5_7
#print axioms schurSpecialization_is_mathlibSSYT
end BrentiHilbert
