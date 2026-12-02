module
public import Explicit
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace SunAdjacent
set_option maxHeartbeats 0
theorem interval6 (s:ℤ)(hlo:38≤s)(hhi:s≤80):∃ l:List ℕ,l.Perm (List.range' 1 6) ∧ score l=s := by
  interval_cases s
  · exact ⟨[5, 2, 3, 4, 1, 6],by decide,by decide⟩
  · exact ⟨[4, 3, 2, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[4, 2, 3, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[3, 4, 2, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[4, 1, 5, 3, 2, 6],by decide,by decide⟩
  · exact ⟨[3, 4, 1, 5, 2, 6],by decide,by decide⟩
  · exact ⟨[3, 4, 1, 6, 2, 5],by decide,by decide⟩
  · exact ⟨[3, 2, 4, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[2, 4, 3, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[2, 5, 3, 4, 1, 6],by decide,by decide⟩
  · exact ⟨[3, 1, 5, 4, 2, 6],by decide,by decide⟩
  · exact ⟨[2, 3, 4, 5, 1, 6],by decide,by decide⟩
  · exact ⟨[2, 4, 1, 5, 3, 6],by decide,by decide⟩
  · exact ⟨[2, 3, 5, 4, 1, 6],by decide,by decide⟩
  · exact ⟨[1, 5, 3, 4, 2, 6],by decide,by decide⟩
  · exact ⟨[1, 4, 3, 5, 2, 6],by decide,by decide⟩
  · exact ⟨[1, 6, 3, 4, 2, 5],by decide,by decide⟩
  · exact ⟨[1, 4, 2, 5, 3, 6],by decide,by decide⟩
  · exact ⟨[1, 4, 3, 6, 2, 5],by decide,by decide⟩
  · exact ⟨[1, 3, 4, 5, 2, 6],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 4, 2, 6],by decide,by decide⟩
  · exact ⟨[1, 6, 2, 3, 5, 4],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 2, 4, 6],by decide,by decide⟩
  · exact ⟨[1, 3, 4, 6, 2, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 4, 3, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 3, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 3, 4, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 3, 5],by decide,by decide⟩
  · exact ⟨[1, 4, 2, 3, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 4, 6],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 6, 2, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 3, 6, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 5, 3, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 3, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 5, 3],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 3, 6, 4, 5, 2],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 5, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 6, 3],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 5, 3],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 6, 4, 2],by decide,by decide⟩
theorem interval7 (s:ℤ)(hlo:59≤s)(hhi:s≤127):∃ l:List ℕ,l.Perm (List.range' 1 7) ∧ score l=s := by
  interval_cases s
  · exact ⟨[6, 2, 4, 3, 5, 1, 7],by decide,by decide⟩
  · exact ⟨[5, 3, 4, 2, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[5, 2, 4, 3, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[4, 3, 5, 2, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[5, 1, 6, 3, 4, 2, 7],by decide,by decide⟩
  · exact ⟨[4, 2, 5, 3, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[4, 2, 6, 3, 5, 1, 7],by decide,by decide⟩
  · exact ⟨[4, 5, 3, 2, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 2, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[3, 5, 4, 2, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 1, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 1, 7, 2, 6],by decide,by decide⟩
  · exact ⟨[3, 4, 6, 1, 5, 2, 7],by decide,by decide⟩
  · exact ⟨[3, 5, 1, 6, 4, 2, 7],by decide,by decide⟩
  · exact ⟨[2, 5, 4, 3, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[2, 4, 5, 3, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[2, 6, 4, 3, 5, 1, 7],by decide,by decide⟩
  · exact ⟨[2, 5, 4, 3, 7, 1, 6],by decide,by decide⟩
  · exact ⟨[2, 4, 5, 3, 7, 1, 6],by decide,by decide⟩
  · exact ⟨[2, 3, 5, 4, 6, 1, 7],by decide,by decide⟩
  · exact ⟨[2, 4, 5, 1, 7, 3, 6],by decide,by decide⟩
  · exact ⟨[1, 6, 3, 4, 5, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 5, 4, 3, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 5, 3, 4, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 3, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 5, 2, 6, 4, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 2, 6, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 3, 7, 2, 6],by decide,by decide⟩
  · exact ⟨[1, 4, 3, 5, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 4, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 6, 4, 5, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 2, 6, 5, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 4, 5, 6, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 2, 6, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 4, 6, 5, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 5, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 4, 6, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 7, 3, 5, 4, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 3, 6, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 3, 6, 4, 2, 5, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 6, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 5, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 3, 7, 4, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 3, 5, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 7, 3, 4, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 5, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 7, 5, 3, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 4, 5, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 5, 4, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 5, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 4, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 4, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 5, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 3, 5, 7, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 6, 4, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 7, 4, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 7, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 5, 6, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 5, 7, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 7, 5],by decide,by decide⟩
  · exact ⟨[1, 3, 6, 5, 7, 4, 2],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 7, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 6, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 7, 6, 3],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 7, 5, 3],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 7, 6, 4, 2],by decide,by decide⟩
theorem interval8 (s:ℤ)(hlo:88≤s)(hhi:s≤189):∃ l:List ℕ,l.Perm (List.range' 1 8) ∧ score l=s := by
  interval_cases s
  · exact ⟨[7, 2, 5, 4, 3, 6, 1, 8],by decide,by decide⟩
  · exact ⟨[6, 3, 4, 5, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[6, 2, 5, 4, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[5, 4, 3, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[5, 3, 4, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[5, 4, 3, 6, 1, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[4, 5, 3, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[5, 2, 6, 3, 4, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[4, 5, 2, 6, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[4, 5, 2, 7, 3, 6, 1, 8],by decide,by decide⟩
  · exact ⟨[4, 3, 5, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[4, 3, 6, 5, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[3, 5, 4, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[3, 6, 4, 5, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[3, 5, 4, 6, 1, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 6, 2, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[3, 5, 2, 6, 4, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 6, 1, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[3, 4, 5, 6, 1, 8, 2, 7],by decide,by decide⟩
  · exact ⟨[2, 6, 4, 5, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 5, 4, 6, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 7, 4, 5, 3, 6, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 5, 3, 6, 4, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 5, 4, 6, 3, 8, 1, 7],by decide,by decide⟩
  · exact ⟨[2, 4, 5, 6, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 4, 6, 5, 3, 7, 1, 8],by decide,by decide⟩
  · exact ⟨[2, 5, 3, 6, 4, 8, 1, 7],by decide,by decide⟩
  · exact ⟨[1, 7, 3, 5, 4, 6, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 6, 4, 5, 3, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 6, 3, 5, 4, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 5, 4, 6, 3, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 6, 2, 7, 4, 5, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 5, 3, 6, 4, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 5, 3, 7, 4, 6, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 5, 4, 6, 2, 8, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 3, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 4, 6, 5, 3, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 2, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 3, 8, 2, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 5, 6, 2, 8, 3, 7],by decide,by decide⟩
  · exact ⟨[1, 4, 6, 2, 7, 5, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 6, 5, 4, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 6, 4, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 7, 5, 4, 6, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 7, 2, 6, 5, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 7, 4, 6, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 4, 6, 5, 7, 2, 8],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 7, 2, 6, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 7, 4, 5, 6, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 5, 4, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 4, 5, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 4, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 6, 3, 7, 5, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 6, 3, 7, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 7, 3, 6, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 4, 6, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 5, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 7, 5, 6, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 5, 3, 7, 6, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 6, 7, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 3, 7, 5, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 7, 6, 3, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 5, 6, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 5, 7, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 7, 3, 6, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 4, 7, 5, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 8, 5, 6, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 7, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 6, 4, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 4, 8, 5, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 4, 6, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 7, 4, 8, 5, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 6, 5, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 7, 5, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 8, 5, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 8, 6, 4, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 5, 6, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 7, 6, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 4, 8, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 8, 5, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6, 7, 8],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 5, 7, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 8, 6, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 7, 5, 8, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 8, 5, 6, 7, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 7, 5, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6, 8, 7],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 4, 7, 8, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 7, 8, 4, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 6, 7, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 8, 7, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 7, 8, 6],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 8, 7, 6, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 8, 6, 7, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 7, 8, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 4, 6, 8, 7, 5],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 6, 7, 8, 5, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 6, 8, 7, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 3, 5, 7, 8, 6, 4],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 5, 7, 8, 6, 3],by decide,by decide⟩
  · exact ⟨[1, 2, 4, 6, 8, 7, 5, 3],by decide,by decide⟩
  · exact ⟨[1, 3, 5, 7, 8, 6, 4, 2],by decide,by decide⟩
theorem explicit_interval (n:ℕ)(hn:6≤n)(s:ℤ)(hlo:minimumScore n≤s)(hhi:s≤maximumScore n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n)∧score l=s := by
  by_cases h:9≤n
  · exact explicit_interval_large n h s hlo hhi
  · interval_cases n
    · exact interval6 s (by norm_num [minimumScore] at hlo; exact hlo) (by norm_num [maximumScore] at hhi; exact hhi)
    · exact interval7 s (by norm_num [minimumScore] at hlo; exact hlo) (by norm_num [maximumScore] at hhi; exact hhi)
    · exact interval8 s (by norm_num [minimumScore] at hlo; exact hlo) (by norm_num [maximumScore] at hhi; exact hhi)
#print axioms explicit_interval
end SunAdjacent
