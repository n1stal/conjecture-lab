module

public import DouaiSubmittedProof

@[expose] public section

namespace DouaiProblem
theorem sharp_douai_variance : (∀r∈values,c<r) ∧ (sInf values=c) ∧
    ∀ε:ℝ,0<ε→∃r∈values,r<c+ε := resolved
#print axioms sharp_douai_variance
end DouaiProblem
