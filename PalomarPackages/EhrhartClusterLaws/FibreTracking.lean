module
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Basic
@[expose] public section
open Finset Set Metric
namespace EhrhartCluster
variable {I E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A fibre of a finite convex hull with a fixed set of coefficient constraints.
For a dilation n one uses nonnegative w summing to n and Σ w b = y. -/
def weightedSection (W:Set (I→ℝ))(C:I→Set E):Set E:=
 {x|∃w∈W,∃p:I→E,(∀i,p i∈C i) ∧ x=∑i,w i • p i}
theorem fixed_weights_tracking (W:Set (I→ℝ))(C D:I→Set E)(m ε:ℝ)
    (weights:∀w∈W,(∀i,0≤w i) ∧ ∑i,w i=m)
    (near:∀i,∀x∈C i,∃y∈D i,dist x y≤ε):
    ∀x∈weightedSection W C,∃y∈weightedSection W D,dist x y≤m*ε:=by
  rintro x ⟨w,hw,p,hp,rfl⟩
  choose q hq hdist using fun i=>near i (p i) (hp i)
  refine ⟨∑i,w i • q i,⟨w,hw,q,hq,rfl⟩,?_⟩
  rw [dist_eq_norm,←sum_sub_distrib]
  calc
    _≤∑i,‖w i • p i-w i • q i‖:=norm_sum_le _ _
    _≤∑i,w i*ε:=by
      apply sum_le_sum;intro i _
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ((weights w hw).1 i)]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdist i) ((weights w hw).1 i)
    _=m*ε:=by rw [←sum_mul,(weights w hw).2]
theorem weightedSection_hausdorff (W:Set (I→ℝ))(C D:I→Set E)(m ε:ℝ)
    (hm:0≤m)(hε:0≤ε)(weights:∀w∈W,(∀i,0≤w i) ∧ ∑i,w i=m)
    (cd:∀i,∀x∈C i,∃y∈D i,dist x y≤ε)(dc:∀i,∀y∈D i,∃x∈C i,dist y x≤ε):
    hausdorffDist (weightedSection W C) (weightedSection W D)≤m*ε:=
  hausdorffDist_le_of_mem_dist (mul_nonneg hm hε)
    (fixed_weights_tracking W C D m ε weights cd) (fixed_weights_tracking W D C m ε weights dc)
#print axioms weightedSection_hausdorff
end EhrhartCluster
