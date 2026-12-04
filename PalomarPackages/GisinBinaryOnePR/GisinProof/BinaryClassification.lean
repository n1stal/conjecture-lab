module
public import GisinProof.BinaryLiftedFrames
public import GisinProof.BinaryUnequalPhysical
@[expose] public section

namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open AllPartialPR

/-- Complete negative classification in Schmidt coordinates: unequal
positive Schmidt amplitudes and uniform amplitudes of rank at least
three are both ruled out for binary projective measurements. The known
rank-one and rank-two-maximally-entangled simulability results are
credited and proved/explained in the mathematical paper. -/
theorem pure_binary_one_PR_negative :
    (∀ d:ℕ,3≤d→¬OnePR (maxTarget d)) ∧
    (∀ (n:ℕ)(q:ℝ)(r:Fin n→ℝ),0<q→q<1→
      ∃ N m:ℕ,0<N∧0<m∧¬OnePR (unequalTarget q r N m)) := by
  exact ⟨max_entangled_no_one_PR,fun _ q r hq h1=>unequal_schmidt_no_one_PR q r hq h1⟩

#print axioms pure_binary_one_PR_negative
end BinaryOnePR
