module
public import PancakeClassification
public import FiveFinal

@[expose] public section
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex

/-- Blanco, arXiv:2608.15398v2, Conjecture 5.1, in the actual unnormalized generator convention. -/
theorem blanco_conjecture_5_1 (m n:ℕ) [modelNZ : NeZero m] (hm:2≤m) (hn:2≤n) :
    sInf (sourceFullRayleigh m n)=sInf (sourceSchRayleigh m n) ↔
      (m≤5∨(m=6∧7≤n)) := by
  apply source_classification_of_five _ m n hm hn
  intro k hk
  obtain ⟨hF,hS⟩ := five_gap_equality k hk
  exact hF.trans hS.symm

#print axioms blanco_conjecture_5_1
end Pancake
