module
public import MonotoneComplete
@[expose] public section
namespace DouaiProblem
theorem douai_conjecture_3_12_1 :
    Antitone leastExcess ∧ ∀m:ℕ, leastExcess m ∈ inDimension m ∧ ∃ q:ℚ, 0<q ∧ (q:ℝ)=leastExcess m :=
  complete_monotone_statement
#print axioms douai_conjecture_3_12_1
end DouaiProblem
