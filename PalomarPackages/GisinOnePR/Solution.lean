module
public import PRSolution
@[expose] public section
noncomputable section
open scoped BigOperators Matrix
namespace AllPartialPR
theorem palomar_main_result (q:ℝ)(hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬OnePR (target q N m) :=
  all_partial_no_one_PR q hq h1
#print axioms palomar_main_result
end AllPartialPR
