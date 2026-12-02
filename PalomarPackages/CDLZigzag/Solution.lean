module

public import ZigzagProof

@[expose] public section

namespace CDLZigzag
open Finset
noncomputable section

theorem source_problem_5_2_false:
    ¬∃ N:ℕ,∀ n≥N,∀ X:Fin n→Point,Function.Injective X →
      (configDistances X).card=n-1 →
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) →
      EquispacedLine X ∨ EquispacedCircle X ∨ EquispacedArcCenter X := source_problem_5_2_false_proof

theorem all_n_counterexample (n:ℕ)(hn:6≤n):
    ∃ X:Fin n→Point,Function.Injective X ∧
      (configDistances X).card=n-1 ∧
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) ∧
      ¬ConfigLine X ∧ ¬ConfigCirclePlusPoint X := all_n_counterexample_proof n hn

#print axioms source_problem_5_2_false
#print axioms all_n_counterexample
end
end CDLZigzag
