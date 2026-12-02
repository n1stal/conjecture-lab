module
public import MonotoneBridge
public import ReflexiveVolumeBound
@[expose] public section
open Finset Set MeasureTheory DouaiStellar DouaiStar DouaiSharp DouaiBarycentric
namespace DouaiProblem
theorem uniform_massZ (k:ℕ):∃B:ℕ,∀P:ReflexiveHV (Dim k),massZ (ehrhartStar P)≤(B:ℤ):=by
  obtain ⟨V,bdd⟩:=reflexive_normalized_volume_uniform (k+2)
  obtain ⟨B,hB⟩:=exists_nat_ge V
  refine ⟨B,?_⟩
  intro P
  let H:=ehrhartStar P
  obtain ⟨Q,_,_,body,strict⟩:=exists_irredundant P
  have hh:=sameBody_ehrhart P Q body.symm (ehrhartStar_spec P)
  obtain ⟨mass,_⟩:=ehrhart_weighted_variance_identity Q hh strict
  have hbound:=bdd (reindexed Q)
  rw [reindexed_body] at hbound
  have mz:(massZ H:ℝ)=(hMass H:ℝ):=by rw [←massZ_eq];norm_cast
  change (hMass H:ℝ)=_ at mass
  have le:(massZ H:ℝ)≤(B:ℝ):=by rw [mz,mass];exact hbound.trans hB
  exact_mod_cast le
theorem complete_monotone_statement :
    Antitone leastExcess ∧ ∀m:ℕ, leastExcess m ∈ inDimension m ∧ ∃ q:ℚ, 0<q ∧ (q:ℝ)=leastExcess m :=
  ⟨least_excess_antitone,least_excess_if_bounded uniform_massZ⟩
end DouaiProblem
#print axioms DouaiProblem.complete_monotone_statement
