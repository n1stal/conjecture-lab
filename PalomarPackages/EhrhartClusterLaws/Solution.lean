module
public import IntervalAlignment
@[expose] public section
open Set Filter Topology
namespace BraunQuestion
theorem braun_question_5_3 (d:ℕ)(_hd:2≤d):
    (∀p:Fin (d+1)→ℝ, AccPt p (𝓟 (laws d)) ↔ ∃m:Model d,p=m.vector) ∧
    ∀m:Model d,m.realizes := by
  exact solved d

/-- Finite-data closure characterization: all cluster laws are precisely
the closure of the single-continuous-coordinate integer vertex laws. -/
theorem braun_question_5_3_interval_closure (d:ℕ)(_hd:2≤d):
    {p:Fin (d+1)→ℝ | AccPt p (𝓟 (laws d))} = closure (finiteIntervalLaws d) := by
  exact finite_interval_closure d
#print axioms braun_question_5_3
#print axioms braun_question_5_3_interval_closure
end BraunQuestion
