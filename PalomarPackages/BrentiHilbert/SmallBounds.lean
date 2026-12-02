module
public import CountCert
public import UniversalCount

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem partitions_7 : (enumLists 7 7).filter (fun w=>decide (w.Pairwise (·≥·)))=[[1,1,1,1,1,1,1],[2,1,1,1,1,1],[2,2,1,1,1],[2,2,2,1],[3,1,1,1,1],[3,2,1,1],[3,2,2],[3,3,1],[4,1,1,1],[4,2,1],[4,3],[5,1,1],[5,2],[6,1],[7]] := by decide
theorem possible_7 (w:List ℕ) (hs:w.sum=7) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : w∈[[1,1,1,1,1,1,1],[2,1,1,1,1,1],[2,2,1,1,1],[2,2,2,1],[3,1,1,1,1],[3,2,1,1],[3,2,2],[3,3,1],[4,1,1,1],[4,2,1],[4,3],[5,1,1],[5,2],[6,1],[7]] := by
  have hm:=enumLists_complete w 7 7 hp hs (hs ▸ length_le_sum_pos w hp)
  have hf:w∈(enumLists 7 7).filter (fun w=>decide (w.Pairwise (·≥·))):=List.mem_filter.mpr ⟨hm,decide_eq_true h⟩
  rwa [partitions_7] at hf

theorem partitions_8 : (enumLists 8 8).filter (fun w=>decide (w.Pairwise (·≥·)))=[[1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,2,1,1,1,1],[2,2,2,1,1],[2,2,2,2],[3,1,1,1,1,1],[3,2,1,1,1],[3,2,2,1],[3,3,1,1],[3,3,2],[4,1,1,1,1],[4,2,1,1],[4,2,2],[4,3,1],[4,4],[5,1,1,1],[5,2,1],[5,3],[6,1,1],[6,2],[7,1],[8]] := by decide
theorem possible_8 (w:List ℕ) (hs:w.sum=8) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : w∈[[1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,2,1,1,1,1],[2,2,2,1,1],[2,2,2,2],[3,1,1,1,1,1],[3,2,1,1,1],[3,2,2,1],[3,3,1,1],[3,3,2],[4,1,1,1,1],[4,2,1,1],[4,2,2],[4,3,1],[4,4],[5,1,1,1],[5,2,1],[5,3],[6,1,1],[6,2],[7,1],[8]] := by
  have hm:=enumLists_complete w 8 8 hp hs (hs ▸ length_le_sum_pos w hp)
  have hf:w∈(enumLists 8 8).filter (fun w=>decide (w.Pairwise (·≥·))):=List.mem_filter.mpr ⟨hm,decide_eq_true h⟩
  rwa [partitions_8] at hf

theorem partitions_9 : (enumLists 9 9).filter (fun w=>decide (w.Pairwise (·≥·)))=[[1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1],[2,2,1,1,1,1,1],[2,2,2,1,1,1],[2,2,2,2,1],[3,1,1,1,1,1,1],[3,2,1,1,1,1],[3,2,2,1,1],[3,2,2,2],[3,3,1,1,1],[3,3,2,1],[3,3,3],[4,1,1,1,1,1],[4,2,1,1,1],[4,2,2,1],[4,3,1,1],[4,3,2],[4,4,1],[5,1,1,1,1],[5,2,1,1],[5,2,2],[5,3,1],[5,4],[6,1,1,1],[6,2,1],[6,3],[7,1,1],[7,2],[8,1],[9]] := by decide
theorem possible_9 (w:List ℕ) (hs:w.sum=9) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : w∈[[1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1],[2,2,1,1,1,1,1],[2,2,2,1,1,1],[2,2,2,2,1],[3,1,1,1,1,1,1],[3,2,1,1,1,1],[3,2,2,1,1],[3,2,2,2],[3,3,1,1,1],[3,3,2,1],[3,3,3],[4,1,1,1,1,1],[4,2,1,1,1],[4,2,2,1],[4,3,1,1],[4,3,2],[4,4,1],[5,1,1,1,1],[5,2,1,1],[5,2,2],[5,3,1],[5,4],[6,1,1,1],[6,2,1],[6,3],[7,1,1],[7,2],[8,1],[9]] := by
  have hm:=enumLists_complete w 9 9 hp hs (hs ▸ length_le_sum_pos w hp)
  have hf:w∈(enumLists 9 9).filter (fun w=>decide (w.Pairwise (·≥·))):=List.mem_filter.mpr ⟨hm,decide_eq_true h⟩
  rwa [partitions_9] at hf

theorem lower_9_cert (w:List ℕ) (hs:w.sum=9) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : smallLower 9 w := by
  have hm:=possible_9 w hs hp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [1,1,1,1,1,1,1,1,1]=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0)} : Finset (ℕ×ℕ)) by decide,cnt_1_1_1_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,1,1,1,1,1,1,1]=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_1_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,1,1,1,1,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,2,1,1,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_2_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,2,2,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_2_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,1,1,1,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,1,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,2,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,2,2]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,2,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,3]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_3]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,1,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,2,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_2_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,2,2,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_2_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,3,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_3_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,3,2]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,cnt_4_3_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,4,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_4_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,2,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,2,2]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,cnt_5_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,3,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_3_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,4]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) by decide,cnt_5_4]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_6_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,2,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_6_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,3]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) by decide,cnt_6_3]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [7,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_7_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [7,2]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,cnt_7_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [8,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0)} : Finset (ℕ×ℕ)) by decide,cnt_8_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [9]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8)} : Finset (ℕ×ℕ)) by decide,cnt_9]
    decide

theorem partitions_10 : (enumLists 10 10).filter (fun w=>decide (w.Pairwise (·≥·)))=[[1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1],[2,2,2,1,1,1,1],[2,2,2,2,1,1],[2,2,2,2,2],[3,1,1,1,1,1,1,1],[3,2,1,1,1,1,1],[3,2,2,1,1,1],[3,2,2,2,1],[3,3,1,1,1,1],[3,3,2,1,1],[3,3,2,2],[3,3,3,1],[4,1,1,1,1,1,1],[4,2,1,1,1,1],[4,2,2,1,1],[4,2,2,2],[4,3,1,1,1],[4,3,2,1],[4,3,3],[4,4,1,1],[4,4,2],[5,1,1,1,1,1],[5,2,1,1,1],[5,2,2,1],[5,3,1,1],[5,3,2],[5,4,1],[5,5],[6,1,1,1,1],[6,2,1,1],[6,2,2],[6,3,1],[6,4],[7,1,1,1],[7,2,1],[7,3],[8,1,1],[8,2],[9,1],[10]] := by decide
theorem possible_10 (w:List ℕ) (hs:w.sum=10) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : w∈[[1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1],[2,2,2,1,1,1,1],[2,2,2,2,1,1],[2,2,2,2,2],[3,1,1,1,1,1,1,1],[3,2,1,1,1,1,1],[3,2,2,1,1,1],[3,2,2,2,1],[3,3,1,1,1,1],[3,3,2,1,1],[3,3,2,2],[3,3,3,1],[4,1,1,1,1,1,1],[4,2,1,1,1,1],[4,2,2,1,1],[4,2,2,2],[4,3,1,1,1],[4,3,2,1],[4,3,3],[4,4,1,1],[4,4,2],[5,1,1,1,1,1],[5,2,1,1,1],[5,2,2,1],[5,3,1,1],[5,3,2],[5,4,1],[5,5],[6,1,1,1,1],[6,2,1,1],[6,2,2],[6,3,1],[6,4],[7,1,1,1],[7,2,1],[7,3],[8,1,1],[8,2],[9,1],[10]] := by
  have hm:=enumLists_complete w 10 10 hp hs (hs ▸ length_le_sum_pos w hp)
  have hf:w∈(enumLists 10 10).filter (fun w=>decide (w.Pairwise (·≥·))):=List.mem_filter.mpr ⟨hm,decide_eq_true h⟩
  rwa [partitions_10] at hf

theorem lower_10_cert (w:List ℕ) (hs:w.sum=10) (hp:∀a∈w,0<a) (h:w.Pairwise (·≥·)) : smallLower 10 w := by
  have hm:=possible_10 w hs hp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [1,1,1,1,1,1,1,1,1,1]=({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0)} : Finset (ℕ×ℕ)) by decide,cnt_1_1_1_1_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,1,1,1,1,1,1,1,1]=({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_1_1_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,1,1,1,1,1,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,2,1,1,1,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_2_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,2,2,1,1]=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_2_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [2,2,2,2,2]=({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_2_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,1,1,1,1,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_1_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,1,1,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,2,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_2_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,2,2,2,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_2_2_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,1,1,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,2,1,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,2,2]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [3,3,3,1]=({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_3_3_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,1,1,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_1_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,2,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_2_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,2,2,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_2_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,2,2,2]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)} : Finset (ℕ×ℕ)) by decide,cnt_4_2_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,3,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_3_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,3,2,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_3_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,3,3]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)} : Finset (ℕ×ℕ)) by decide,cnt_4_3_3]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,4,1,1]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_4_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [4,4,2]=({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,cnt_4_4_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,1,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_1_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,2,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_2_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,2,2,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(2,0),(2,1),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_2_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,3,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_3_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,3,2]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,cnt_5_3_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,4,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_5_4_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [5,5]=({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4)} : Finset (ℕ×ℕ)) by decide,cnt_5_5]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,1,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_6_1_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,2,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_6_2_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,2,2]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) by decide,cnt_6_2_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,3,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_6_3_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [6,4]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3)} : Finset (ℕ×ℕ)) by decide,cnt_6_4]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [7,1,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_7_1_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [7,2,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_7_2_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [7,3]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) by decide,cnt_7_3]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [8,1,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_8_1_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [8,2]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,cnt_8_2]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [9,1]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,0)} : Finset (ℕ×ℕ)) by decide,cnt_9_1]
    decide
  · unfold smallLower
    dsimp
    rw [show YoungDiagram.cellsOfRowLens [10]=({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9)} : Finset (ℕ×ℕ)) by decide,cnt_10]
    decide

theorem lower_small (μ:YoungDiagram) (hn:μ.card=9∨μ.card=10)
    (hr:2≤Drow μ) (hc:2≤Dcol μ) : LowerClaim μ := by
  let w:=μ.rowLens
  have hs:w.sum=μ.card:=μ.sum_rowLens_eq_card
  have hp:∀ a∈w,0<a:=μ.pos_of_mem_rowLens
  have hlow:smallLower μ.card w:=by
    rcases hn with h|h
    · rw [h] at hs ⊢
      exact lower_9_cert w hs hp μ.rowLens_sorted.pairwise
    · rw [h] at hs ⊢
      exact lower_10_cert w hs hp μ.rowLens_sorted.pairwise
  have hshape : YoungDiagram.cellsOfRowLens w=μ.cells :=
    congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ:=μ))
  unfold smallLower at hlow
  rw [hshape] at hlow
  have he:=hlow μ.rowLens_sorted.pairwise hr hc
  unfold LowerClaim
  rwa [←fcount_compute μ μ.card (le_refl _)] at he

theorem general_lower (μ:YoungDiagram) (hn:9≤μ.card) (hr:2≤Drow μ) (hc:2≤Dcol μ) :
    LowerClaim μ := lower_all_of_bases lower_small μ hn hr hc

theorem general_positive (μ:YoungDiagram) (hn:10≤μ.card) (hr:2≤Drow μ) (hc:2≤Dcol μ) :
    MacaulayAt μ.card (schurSpecialization μ) :=
  hilbert_shape_of_lower μ hn hr hc (general_lower μ (by omega) hr hc)

#print axioms general_positive
end BrentiHilbert
