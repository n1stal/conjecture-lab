module
public import StateWeights
@[expose] public section
namespace LWWAlgebra
open Finset Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def gradeWeight {m:ℕ}(d:Grade m)(p q:Fin m→ℤ)(t:ℤ):ℤ :=
  t^d.2 * ∏ i:Fin m,p i^(d.1 i).1*q i^(d.1 i).2

def degreeSupport (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):Finset (Grade m) :=
  (univ:Finset (State M U m odd)).image (fun a=>degree M a.val)

def hilbertEval (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
    (p q:Fin m→ℤ)(t:ℤ):ℤ :=
  ∑ d∈degreeSupport M U m odd,(finrank ℚ (gradeSubspace M U m odd hG hU d):ℤ)*gradeWeight d p q t

theorem hilbert_eq_weightSum (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
    (p q:Fin m→ℤ)(t:ℤ):
    hilbertEval M U m odd hG hU p q t=weightSum M U m odd p q t := by
  unfold hilbertEval weightSum
  let f : State M U m odd→Grade m:=fun a=>degree M a.val
  calc
    _ = ∑ d∈degreeSupport M U m odd,
        ∑ a∈(univ:Finset (State M U m odd)).filter (fun a=>f a=d),rawWeight M a.val p q t := by
      apply sum_congr rfl
      intro d _
      rw [grade_dim M U m odd hG hU d,Fintype.card_subtype]
      rw [show (↑(#({a : State M U m odd | degree M a.val = d})):ℤ)*gradeWeight d p q t =
        ∑ a∈(univ:Finset (State M U m odd)).filter (fun a=>f a=d),gradeWeight d p q t by simp [f]]
      apply sum_congr rfl
      intro a ha
      have hd:f a=d:=(mem_filter.mp ha).2
      rw [←hd]
      rfl
    _ = _ := by
      exact sum_fiberwise_of_maps_to (fun a ha=>mem_image_of_mem f ha) (fun a=>rawWeight M a.val p q t)

theorem hilbert_eq_normalized (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(hG:M.E=Set.univ)(hU:flat M U)
    (p q:Fin m→ℤ)(t:ℤ):
    hilbertEval M U m odd hG hU p q t=normEval M U (varList m p q odd t) :=
  (hilbert_eq_weightSum M U m odd hG hU p q t).trans (weightSum_eq_norm M hG U hU m odd p q t).symm

#print axioms hilbert_eq_normalized
end
end LWWAlgebra
