module
public import MovingConvexMass
public import WeakRelocate
@[expose] public section
open Set Filter MeasureTheory Topology
namespace EhrhartCluster
variable {X Y:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- Continuous mapping theorem in the form needed for cutting the torus at
a Haar-null seam: global continuity of the choice of lift is not required. -/
theorem weak_map_ae_continuous (μ:ProbabilityMeasure X)(ν:ℕ→ProbabilityMeasure X)
    (hw:Tendsto ν atTop (𝓝 μ))(f:X→Y)(hm:Measurable f)
    (hc:∀ᵐ x ∂(μ:Measure X),ContinuousAt f x):
    Tendsto (fun n=>ProbabilityMeasure.map (ν n) f) atTop (𝓝 (ProbabilityMeasure.map μ f)):=by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro U ho
  have E:interior (f ⁻¹' U)=ᵐ[(μ:Measure X)] f ⁻¹' U:=by
    filter_upwards [hc] with x hx
    exact ⟨fun h=>interior_subset h,fun h=>mem_interior_iff_mem_nhds.mpr (hx (ho.mem_nhds h))⟩
  rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable ho.measurableSet,←measure_congr E]
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_interior).trans
  exact liminf_le_liminf (Eventually.of_forall fun n=>by
    rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable ho.measurableSet]
    exact measure_mono interior_subset)
#print axioms weak_map_ae_continuous
end EhrhartCluster
