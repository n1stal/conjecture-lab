module
public import WeakChartCut
public import ExactTorusCount
@[expose] public section
open Set Filter MeasureTheory Topology UnitAddTorus Module
namespace EhrhartCluster
variable {J:Type*} [Fintype J]
def boxIoc (a:J→ℝ):Set (J→ℝ):={x|∀j,x j∈Ioc (a j) (a j+1)}
noncomputable def cubeLift (a:J→ℝ)(x:UnitAddTorus J):J→ℝ:=(measurableEquivPiIoc a x).val
noncomputable def standardHaar (J:Type*)[Fintype J]:Measure (UnitAddTorus J):=Measure.pi fun _=>AddCircle.haarAddCircle
omit [Fintype J] in
theorem cubeLift_measurable (a:J→ℝ):Measurable (cubeLift a):=
  measurable_subtype_coe.comp (measurableEquivPiIoc a).measurable
theorem cubeLift_measure (a:J→ℝ):Measure.map (cubeLift a) (standardHaar J)=volume.restrict (boxIoc a):=by
  nontriviality ℝ
  have E:MeasurePreserving (measurableEquivPiIoc a) (standardHaar J) (Measure.comap Subtype.val volume):=measurePreserving_equivPiIoc a
  have B:MeasurableSet (boxIoc a):=MeasurableSet.univ_pi' fun _=>measurableSet_Ioc
  change Measure.map (Subtype.val ∘ (measurableEquivPiIoc a)) _=_
  rw [←Measure.map_map measurable_subtype_coe (measurableEquivPiIoc a).measurable,E.map_eq]
  exact map_comap_subtype_coe B volume
theorem cubeLift_ae_continuous (a:J→ℝ):∀ᵐx ∂standardHaar J,ContinuousAt (cubeLift a) x:=by
  have h(j:J):∀ᵐx ∂standardHaar J,x j≠(a j:UnitAddCircle):=by
    have h0:∀ᵐx:UnitAddCircle ∂AddCircle.haarAddCircle,x≠(a j:UnitAddCircle):=Measure.ae_ne _ _
    exact (Measure.quasiMeasurePreserving_eval (fun _:J=>(AddCircle.haarAddCircle:Measure UnitAddCircle)) j).ae h0
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun y:UnitAddTorus J=>(AddCircle.equivIoc 1 (a j) (y j)).val) x
  have ev:ContinuousAt (fun y:UnitAddTorus J=>y j) x:=(continuous_apply j).continuousAt
  exact continuous_subtype_val.continuousAt.comp ((AddCircle.continuousAt_equivIoc 1 (a j) (hx j)).comp (f:=fun y:UnitAddTorus J=>y j) ev)
omit [Fintype J] in
theorem cubeLift_reduce (a:J→ℝ)(y:J→ℝ)(hy:y∈boxIoc a):cubeLift a (reduceTor y)=y:=by
  ext j
  exact AddCircle.equivIoc_coe_of_mem (hy j)
#print axioms cubeLift_measure
#print axioms cubeLift_ae_continuous
end EhrhartCluster
