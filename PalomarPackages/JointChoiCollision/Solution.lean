module
public import Proven

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
set_option maxHeartbeats 600000

theorem palomar_main_result (h:ℕ) (hh:2 ≤ h) :
  ∃ p p' : Fin h→PIdx→ℝ,
    (∀ i,FullProb4 (p i) ∧ FullProb4 (p' i)) ∧
    (∀ i,IsCPTP (pauliChannel (p i)) ∧ IsCPTP (pauliChannel (p' i))) ∧
    (∀ i,ActualCP (pauliChannel (p i)) ∧ ActualCP (pauliChannel (p' i))) ∧
    (∀ i,(normalizedChoi (pauliChannel (p i))).PosDef ∧
      (normalizedChoi (pauliChannel (p' i))).PosDef) ∧
    (∀ i, i.val≠0→p i=p' i) ∧
    (jointChoi p).PosDef ∧ (jointChoi p').PosDef ∧
    (jointChoi p).trace=1 ∧ (jointChoi p').trace=1 ∧
    bornLaw (jointChoi p) Set.univ=1 ∧ bornLaw (jointChoi p') Set.univ=1 ∧
    (jointChoi p*jointChoi p).trace.re < (jointChoi p'*jointChoi p').trace.re ∧
    bornLaw (jointChoi p)=bornLaw (jointChoi p') := by
  exact joint_physical_collision_all_h h hh

#print axioms palomar_main_result
end
end C19
