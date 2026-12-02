module
public import ShapeEnum

@[expose] public section
open Finset
namespace BrentiHilbert
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


theorem cnt_empty : countFuel 0 (∅ : Finset (ℕ×ℕ))=1 := by
  rfl

end BrentiHilbert
