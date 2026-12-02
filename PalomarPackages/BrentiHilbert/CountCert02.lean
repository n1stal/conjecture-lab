module
public import CountCert01

@[expose] public section
open Finset
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


theorem cnt_2 : countFuel 2 ({(0,0),(0,1)} : Finset (ℕ×ℕ))=1 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(0,1)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(0,1)} : Finset (ℕ×ℕ))=({(0,1)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(0,1)} : Finset (ℕ×ℕ)).erase (0,1)=({(0,0)} : Finset (ℕ×ℕ)) by decide,cnt_1] <;> rfl

theorem cnt_1_1 : countFuel 2 ({(0,0),(1,0)} : Finset (ℕ×ℕ))=1 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0),(1,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0),(1,0)} : Finset (ℕ×ℕ))=({(1,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0),(1,0)} : Finset (ℕ×ℕ)).erase (1,0)=({(0,0)} : Finset (ℕ×ℕ)) by decide,cnt_1] <;> rfl

end BrentiHilbert
