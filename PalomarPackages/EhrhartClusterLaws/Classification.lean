module
public import Accumulation
@[expose] public section
open Set Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
variable {d:ℕ}
noncomputable def MixedModel.distVec (m:MixedModel d):DistVec d:=fun j=>m.law j.val
/-- Each mixed model has an explicit integer rounding/stretch construction
in the fixed target dimension. The finite prefix before positive volume is dropped. -/
theorem MixedModel.realization (m:MixedModel d):
  ∃S:ℕ→Finset (ZVec d),(∀n,0<volume.real (vertexHull (S n))) ∧
   Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop ∧
   Tendsto (fun n=>distribution (S n)) atTop (𝓝 m.distVec):=by
  classical
  let _:=m.cardJ
  let _:Nonempty m.J:=m.posJ
  let b:=fun i:↥m.Y=>i.val
  let e:(Fin m.r ⊕ m.J)≃Fin d:=Fintype.equivOfCardEq (by simpa using m.dim.symm)
  obtain ⟨intg,grow,lim⟩:=constructive_cluster_laws b m.C m.compact m.convex m.nonempty m.pos Fintype.card_pos
  choose S hs using fun n=>pack_poly e _ (intg n)
  have V(n:ℕ):volume.real (vertexHull (S n))=volume.real (roundedPoly b m.C (n+1)):=by rw [hs,pack_volume]
  have v:Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop:=by simpa only [V] using grow
  obtain ⟨N,hn⟩:=eventually_atTop.mp (v.eventually_gt_atTop 0)
  let t:=fun n:ℕ=>n+N
  have st:StrictMono t:=fun _ _ h=>Nat.add_lt_add_right h _
  refine ⟨S ∘ t,fun n=>hn _ (by dsimp [t];omega),v.comp st.tendsto_atTop,tendsto_pi_nhds.mpr ?_⟩
  intro j
  have H:=((lim j.val).comp st.tendsto_atTop)
  apply H.congr'
  filter_upwards with n
  change _=standardHStar (vertexHull (S (t n))) j.val
  rw [hs,pack_hstar]
  rfl
/-- Exact Euclidean accumulation set of fixed-dimensional h*-distributions.
The description is non-asymptotic and both directions concern actual
lattice polytopes. -/
theorem ehrhart_cluster_classification (d:ℕ)(p:DistVec d):
    AccPt p (𝓟 (actualLaws d)) ↔ ∃m:MixedModel d,p=m.distVec:=by
  constructor
  · intro hp
    obtain ⟨S,hs,grow,lim⟩:=cluster_growing_sequence p hp
    obtain ⟨σ,hm,m,h⟩:=lattice_polytope_subsequence_law S hs grow
    exact ⟨m,funext (fun j=>tendsto_nhds_unique (((tendsto_pi_nhds.mp lim) j).comp hm.tendsto_atTop) (h j.val))⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨S,hs,v,t⟩:=m.realization
    exact growing_sequence_cluster S hs v m.distVec t
#print axioms ehrhart_cluster_classification
#print axioms MixedModel.realization
end EhrhartCluster
