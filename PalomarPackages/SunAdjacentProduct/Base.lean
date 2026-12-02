module
public import Bounds
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace SunAdjacent
set_option maxHeartbeats 0
theorem baseC (s:ℤ)(hl:124≤s)(hh:s≤198):Path 9 8 9 s := by
  interval_cases s
  · exact ⟨[8, 2, 6, 4, 5, 3, 7, 1, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 7, 3, 5, 4, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 6, 4, 5, 3, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 6, 3, 5, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 5, 4, 6, 3, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 6, 3, 7, 4, 5, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 5, 3, 6, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 5, 3, 7, 4, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 5, 4, 7, 2, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 5, 6, 3, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 6, 5, 3, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 5, 2, 6, 4, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 5, 6, 2, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 7, 3, 6, 5, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 5, 7, 2, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 6, 5, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 5, 6, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 7, 5, 4, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 7, 4, 6, 5, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 5, 7, 4, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 4, 6, 5, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 4, 2, 6, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 4, 7, 5, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 7, 4, 5, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 6, 5, 4, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 6, 4, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 5, 6, 4, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 6, 4, 7, 5, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 5, 7, 4, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 5, 6, 3, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 5, 4, 6, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 6, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 7, 5, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 7, 4, 3, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 5, 6, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 5, 3, 6, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 5, 7, 6, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 6, 3, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 7, 5, 6, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 6, 5, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 7, 4, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 7, 6, 5, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 6, 4, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 5, 6, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 5, 7, 6, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 6, 7, 4, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 7, 5, 4, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 4, 6, 5, 3, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 5, 7, 4, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 7, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 6, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 7, 5, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 5, 6, 4, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 3, 2, 4, 6, 5, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 2, 1, 3, 4, 7, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 5, 7, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 6, 5, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 2, 1, 3, 5, 6, 4, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 1, 2, 4, 7, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 1, 2, 3, 4, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 2, 1, 3, 4, 5, 7, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 2, 1, 3, 4, 6, 5, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 2, 1, 5, 4, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 2, 1, 4, 5, 7, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 2, 1, 3, 4, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 1, 2, 4, 6, 5, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 4, 1, 2, 3, 5, 7, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 2, 1, 4, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 3, 1, 2, 4, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 6, 4, 1, 3, 2, 5, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 4, 1, 2, 3, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 4, 2, 1, 3, 5, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 5, 2, 1, 3, 4, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 5, 3, 1, 2, 4, 6, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[8, 6, 4, 2, 1, 3, 5, 7, 9],by decide,by decide,by decide,by decide⟩
theorem baseA (s:ℤ)(hl:160≤s)(hh:s≤230):Path 9 1 9 s := by
  interval_cases s
  · exact ⟨[1, 8, 3, 6, 5, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 7, 4, 5, 6, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 7, 3, 6, 5, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 6, 5, 4, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 6, 4, 5, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 6, 5, 4, 7, 2, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 5, 6, 4, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 6, 3, 7, 4, 5, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 5, 6, 3, 7, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 5, 6, 3, 8, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 5, 4, 6, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 5, 4, 7, 6, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 6, 5, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 7, 5, 6, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 6, 5, 7, 2, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 7, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 6, 3, 7, 5, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 7, 2, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 4, 6, 7, 5, 3, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 7, 5, 6, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 6, 5, 7, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 8, 5, 6, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 6, 4, 7, 5, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 6, 5, 8, 4, 7, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 5, 6, 7, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 5, 7, 6, 4, 8, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 3, 8, 4, 5, 7, 6, 2, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 8, 4, 6, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 7, 5, 6, 4, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 7, 4, 6, 5, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 6, 5, 7, 4, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 7, 3, 8, 5, 6, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 7, 5, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 8, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 6, 7, 5, 4, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 7, 4, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 7, 6, 4, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 7, 3, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 8, 4, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 8, 3, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 5, 7, 3, 8, 6, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 7, 6, 5, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 7, 5, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 8, 6, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 8, 3, 7, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 8, 5, 7, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 7, 6, 8, 3, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 8, 3, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 8, 5, 6, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 6, 5, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 5, 6, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 7, 5, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 4, 8, 6, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 7, 4, 8, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 8, 4, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 5, 7, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 6, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 8, 6, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 4, 8, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 7, 8, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 4, 8, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 8, 7, 4, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 6, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 6, 8, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 8, 4, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 5, 8, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 8, 6, 4, 7, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 7, 8, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 8, 7, 5, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 4, 7, 8, 6, 9],by decide,by decide,by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 8, 5, 7, 9],by decide,by decide,by decide,by decide⟩
theorem small (n:ℕ)(hn:1<n)(hN:n<9):∃ l:List ℕ,l.Perm (List.range' 1 n) ∧ ∃ m:ℕ,score l=(2:ℤ)^m+1 := by
  interval_cases n
  · exact ⟨[1, 2],by decide,0,by decide⟩
  · exact ⟨[1, 3, 2],by decide,3,by decide⟩
  · exact ⟨[1, 3, 2, 4],by decide,4,by decide⟩
  · exact ⟨[1, 3, 4, 2, 5],by decide,5,by decide⟩
  · exact ⟨[1, 2, 6, 4, 3, 5],by decide,6,by decide⟩
  · exact ⟨[4, 2, 6, 3, 5, 1, 7],by decide,6,by decide⟩
  · exact ⟨[1, 3, 6, 5, 4, 7, 2, 8],by decide,7,by decide⟩
#print axioms baseC
#print axioms baseA
#print axioms small
end SunAdjacent
