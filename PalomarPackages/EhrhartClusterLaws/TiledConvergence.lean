module
public import SliceMass
@[expose] public section
set_option linter.unusedTactic false
open Set Filter MeasureTheory Topology UnitAddTorus Module Finset
namespace EhrhartCluster
variable {B J:Type*} [Fintype B] [MetricSpace B] [DiscreteTopology B] [DecidableEq B]
  [MeasurableSpace B] [BorelSpace B] [Fintype J] [DecidableEq J]
variable (β:ProbabilityMeasure B)
omit [Fintype B] [DecidableEq J] in
theorem slice_mass_tile (b:B)(a z:J→ℝ)(C:Set (J→ℝ))(hm:MeasurableSet C)(hz:z∉C):
    (((β:Measure B).prod (standardHaar J)).map (sliceMap b a z)) C=(β:Measure B) {b} * volume (C∩boxIoc a):=by
  rw [Measure.map_apply (slice_measurable b a z) hm,slice_preimage b a z C hz,Measure.prod_prod]
  rw [←Measure.map_apply (cubeLift_measurable a) hm,cubeLift_measure,Measure.restrict_apply hm]
omit [Fintype B] [DecidableEq J] in
theorem slice_convergence_tile
    (ν:ℕ→ProbabilityMeasure (B×UnitAddTorus J))
    (hw:Tendsto ν atTop (𝓝 (⟨(β:Measure B).prod (standardHaar J),inferInstance⟩:
      ProbabilityMeasure (B×UnitAddTorus J))))
    (b:B)(a z:J→ℝ)(C:Set (J→ℝ))(S:ℕ→Set (J→ℝ))
    (hc:Convex ℝ C)(cl:IsClosed C)(hz:z∉C)
    (cn:∀n,Convex ℝ (S n))(cls:∀n,IsClosed (S n))(ev:∀ᶠ n in atTop,z∉S n)
    (track:∀t:ℝ,0<t→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤t)∧
      (∀y∈C,∃x∈S n,dist y x≤t)):
    Tendsto (fun n=>(ν n:Measure (B×UnitAddTorus J)) ({b} ×ˢ (cubeLift a ⁻¹' S n)))
      atTop (𝓝 ((β:Measure B) {b} * volume (C∩boxIoc a))):=by
  let μ:ProbabilityMeasure (B×UnitAddTorus J):=⟨(β:Measure B).prod (standardHaar J),inferInstance⟩
  let F:=sliceMap b a z
  have hm:Measurable F:=slice_measurable b a z
  have ha:∀ᵐx ∂(μ:Measure (B×UnitAddTorus J)),ContinuousAt F x:=slice_ae_continuous (β:Measure B) b a z
  have W:=weak_map_ae_continuous μ ν hw F hm ha
  have close:frontier C⊆C:=frontier_subset_closure.trans cl.closure_subset
  have zero:((ProbabilityMeasure.map μ F):Measure (J→ℝ)) (frontier C)=0:=by
    change ((β:Measure B).prod (standardHaar J)).map F (frontier C)=0
    rw [slice_mass_tile β b a z (frontier C) isClosed_frontier.measurableSet (fun h=>hz (close h))]
    rw [measure_mono_null inter_subset_left (hc.addHaar_frontier volume),mul_zero]
  have H:=moving_convex_mass _ _ W C S cn cls zero track
  have lim:((ProbabilityMeasure.map μ F):Measure (J→ℝ)) C=(β:Measure B) {b}*volume (C∩boxIoc a):=
    slice_mass_tile β b a z C cl.measurableSet hz
  rw [lim] at H
  apply H.congr'
  filter_upwards [ev] with n hn
  change (ProbabilityMeasure.map (ν n) F:Measure (J→ℝ)) (S n)=_
  rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable (cls n).measurableSet,
    show F ⁻¹' S n={b} ×ˢ (cubeLift a ⁻¹' S n) from slice_preimage b a z (S n) hn]
#print axioms slice_convergence_tile
end EhrhartCluster
