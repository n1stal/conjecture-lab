module
public import BraunAlignment
@[expose] public section
open Filter Topology
namespace BraunQuestion
theorem braun_question_5_3 (d:ℕ)(_hd:2≤d):
    (∀p:Fin (d+1)→ℝ, AccPt p (𝓟 (laws d)) ↔ ∃m:Model d,p=m.vector) ∧
    ∀m:Model d,m.realizes := by
  exact solved d
#print axioms braun_question_5_3
end BraunQuestion
