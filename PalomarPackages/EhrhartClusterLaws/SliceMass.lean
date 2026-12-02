module
public import EuclideanLift
public import Mathlib.Analysis.Convex.Measure
@[expose] public section
open Set Filter MeasureTheory Topology UnitAddTorus Module
namespace EhrhartCluster
variable {B J:Type*} [TopologicalSpace B] [DiscreteTopology B] [DecidableEq B] [MeasurableSpace B] [BorelSpace B] [Fintype J]
noncomputable def sliceMap (b:B)(a z:J→ℝ)(p:B × UnitAddTorus J):J→ℝ:=
  if p.1=b then cubeLift a p.2 else z
omit [MeasurableSpace B] [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B] [Fintype J] in
theorem slice_preimage (b:B)(a z:J→ℝ)(C:Set (J→ℝ))(hz:z∉C):
    sliceMap b a z ⁻¹' C={b} ×ˢ (cubeLift a ⁻¹' C):=by
  ext ⟨b',x⟩
  by_cases e:b'=b <;> simp [sliceMap,e,hz]
omit [Fintype J] in
theorem slice_measurable (b:B)(a z:J→ℝ):Measurable (sliceMap b a z):=by
  unfold sliceMap
  exact Measurable.ite (measurable_fst (measurableSet_singleton b)) ((cubeLift_measurable a).comp measurable_snd) measurable_const
variable (β:Measure B) [IsProbabilityMeasure β]
instance standardHaarProb:IsProbabilityMeasure (standardHaar J):=by unfold standardHaar;infer_instance
omit [BorelSpace B] [IsProbabilityMeasure β] in
theorem slice_ae_continuous (b:B)(a z:J→ℝ):
    ∀ᵐp ∂(β.prod (standardHaar J)),ContinuousAt (sliceMap b a z) p:=by
  have H:=Measure.quasiMeasurePreserving_snd (μ:=β) (ν:=standardHaar J)
  filter_upwards [H.ae (cubeLift_ae_continuous a)] with p hp
  have ev:∀ᶠq in 𝓝 p,(q:B × UnitAddTorus J).1=p.1:=continuous_fst.continuousAt.eventually (isOpen_discrete {p.1} |>.mem_nhds (Set.mem_singleton _))
  by_cases h:p.1=b
  · have eq:sliceMap b a z =ᶠ[𝓝 p] fun q=>cubeLift a q.2:=by
      filter_upwards [ev] with q hq;simp [sliceMap,hq,h]
    exact (continuousAt_congr eq).mpr (hp.comp (f:=Prod.snd) continuous_snd.continuousAt)
  · apply Filter.EventuallyEq.continuousAt (y:=z)
    filter_upwards [ev] with q hq;simp [sliceMap,hq,h]
omit [IsProbabilityMeasure β] in
theorem slice_mass (b:B)(a z:J→ℝ)(C:Set (J→ℝ))(hm:MeasurableSet C)(hz:z∉C)(box:C⊆boxIoc a):
    ((β.prod (standardHaar J)).map (sliceMap b a z)) C=β {b} * volume C:=by
  rw [Measure.map_apply (slice_measurable b a z) hm,slice_preimage b a z C hz,Measure.prod_prod]
  rw [←Measure.map_apply (cubeLift_measurable a) hm,cubeLift_measure,Measure.restrict_apply hm,inter_eq_left.mpr box]
#print axioms slice_mass
end EhrhartCluster
