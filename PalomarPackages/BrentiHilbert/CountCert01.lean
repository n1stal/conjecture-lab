module
public import CountCert00

@[expose] public section
open Finset
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


theorem cnt_1 : countFuel 1 ({(0,0)} : Finset (ℕ×ℕ))=1 := by
  rw [countFuel,ite_eq_right (by decide : ({(0,0)} : Finset (ℕ×ℕ)) ≠ ∅)]
  have hm : maxCells ({(0,0)} : Finset (ℕ×ℕ))=({(0,0)} : Finset (ℕ×ℕ)) := by decide
  rw [hm]
  rw [Finset.sum_singleton]
  rw [show ({(0,0)} : Finset (ℕ×ℕ)).erase (0,0)=(∅ : Finset (ℕ×ℕ)) by decide,cnt_empty] <;> rfl

end BrentiHilbert
