module
public import CountCert05

@[expose] public section
open Finset
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


theorem cnt_6 : countFuel 6 ({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)} : Finset (ℕ×ℕ))=1 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)} : Finset (ℕ×ℕ))=({(0,5)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)} : Finset (ℕ×ℕ)).erase (0,5)=({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)) by decide,cnt_5] <;> rfl

theorem cnt_5_1 : countFuel 6 ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ))=5 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ))=({(0,4),(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,4) ∉ ({(1,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (0,4)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0),(0,1),(0,2),(0,3),(0,4)} : Finset (ℕ×ℕ)) by decide,cnt_5] <;> rfl

theorem cnt_4_2 : countFuel 6 ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ))=9 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ))=({(0,3),(1,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(1,1)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,cnt_3_2]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_1] <;> rfl

theorem cnt_4_1_1 : countFuel 6 ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ))=10 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ))=({(0,3),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,3) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (0,3)=({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_1_1]
  rw [show ({(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(0,2),(0,3),(1,0)} : Finset (ℕ×ℕ)) by decide,cnt_4_1] <;> rfl

theorem cnt_3_3 : countFuel 6 ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ))=5 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ))=({(1,2)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)} : Finset (ℕ×ℕ)).erase (1,2)=({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,cnt_3_2] <;> rfl

theorem cnt_3_2_1 : countFuel 6 ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ))=16 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ))=({(0,2),(1,1),(2,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)).erase (2,0)=({(0,0),(0,1),(0,2),(1,0),(1,1)} : Finset (ℕ×ℕ)) by decide,cnt_3_2] <;> rfl

theorem cnt_3_1_1_1 : countFuel 6 ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ))=10 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(0,2),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,2) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (0,2)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_1_1_1]
  rw [show ({(0,0),(0,1),(0,2),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(0,2),(1,0),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_3_1_1] <;> rfl

theorem cnt_2_2_2 : countFuel 6 ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ))=5 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ))=({(2,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)} : Finset (ℕ×ℕ)).erase (2,1)=({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_1] <;> rfl

theorem cnt_2_2_1_1 : countFuel 6 ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ))=9 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ))=({(1,1),(3,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (1,1) ∉ ({(3,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (1,1)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(1,1),(2,0),(3,0)} : Finset (ℕ×ℕ)).erase (3,0)=({(0,0),(0,1),(1,0),(1,1),(2,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_2_1] <;> rfl

theorem cnt_2_1_1_1_1 : countFuel 6 ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=5 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ))=({(0,1),(4,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_insert (by decide : (0,1) ∉ ({(4,0)} : Finset (ℕ×ℕ)))]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_1_1_1_1_1]
  rw [show ({(0,0),(0,1),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)).erase (4,0)=({(0,0),(0,1),(1,0),(2,0),(3,0)} : Finset (ℕ×ℕ)) by decide,cnt_2_1_1_1] <;> rfl

theorem cnt_1_1_1_1_1_1 : countFuel 6 ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=1 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ))=({(5,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)} : Finset (ℕ×ℕ)).erase (5,0)=({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (ℕ×ℕ)) by decide,cnt_1_1_1_1_1] <;> rfl

end BrentiHilbert
