module
public import MovingGridCount
public import MixedFibreBasic
public import PhysicalVolume
@[expose] public section
set_option linter.unusedVariables false
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Measure
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]
theorem moving_body_volume (C:Set E)(S:ℕ→Set E)(cp:IsCompact C)(cv:Convex ℝ C)
    (cn:∀n,Convex ℝ (S n))(cs:∀n,IsCompact (S n))
    (tr:∀t:ℝ,0<t→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤t)∧
      (∀y∈C,∃x∈S n,dist y x≤t)):
    Tendsto (fun n=>volume.real (S n)) atTop (𝓝 (volume.real C)):=by
  obtain ⟨R,hR⟩:=cp.isBounded.exists_norm_le
  have B:∀ᶠn in atTop,S n⊆closedBall (0:E) (R+1):=by
    filter_upwards [tr 1 one_pos] with n hn
    intro x hx
    obtain ⟨y,hy,hd⟩:=hn.1 x hx
    change dist x 0≤_
    linarith [dist_triangle x y 0,hR y hy,dist_zero_right y]
  have front:∀ᵐx:E ∂volume,x∉frontier C:=compl_mem_ae_iff.mpr (cv.addHaar_frontier volume)
  have ae:∀ᵐx:E ∂volume,∀ᶠ n in atTop,x∈S n ↔ x∈C:=front.mono fun x hx=>
    tracked_indicator C S (fun _ x=>x) cp.isClosed cn (fun n=>(cs n).isClosed) (fun _=>tendsto_const_nhds) tr x hx
  have H:=tendsto_measure_of_ae_tendsto_indicator atTop cp.measurableSet
    (fun n=>(cs n).measurableSet) isClosed_closedBall.measurableSet (isCompact_closedBall (0:E) (R+1)).measure_ne_top B ae
  exact (ENNReal.tendsto_toReal cp.measure_ne_top).comp H
end Measure
variable {I F J:Type*} [Fintype I] [Fintype J] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem mixed_compact (b:I→F)(C:I→Set E)(cp:∀i,IsCompact (C i))(cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty):
    IsCompact (mixedHull b C):=by
  unfold mixedHull
  rw [layered_hull _ (fun i=>(convex_singleton (b i)).prod (cv i)) (fun i=>(Set.singleton_nonempty (b i)).prod (non i))]
  have cw:IsCompact (simplexWeights I):=by
    apply isCompact_Icc.of_isClosed_subset (s:=Set.Icc (0:I→ℝ) 1)
    · have aa:IsClosed {w:I→ℝ|∀i,0≤w i}:=by
        rw [show {w:I→ℝ|∀i,0≤w i}=⋂i:I,{w:I→ℝ|0≤w i} by ext;simp]
        exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
      have bb:IsClosed {w:I→ℝ|∑i,w i=1}:=isClosed_eq (by fun_prop) continuous_const
      exact aa.inter bb
    · intro w hw
      exact ⟨hw.1,fun i=>(Finset.single_le_sum (f:=w) (fun j _=>hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
  exact weightedSection_compact _ _ cw (fun i=>isCompact_singleton.prod (cp i))
theorem mixed_track_full (b:I→F)(C D:I→Set E)(cv:∀i,Convex ℝ (C i))(dv:∀i,Convex ℝ (D i))
    (nc:∀i,(C i).Nonempty)(nd:∀i,(D i).Nonempty)(t:ℝ)(ht:0≤t)
    (near:∀i,∀x∈C i,∃y∈D i,dist x y≤t):
    ∀x∈mixedHull b C,∃y∈mixedHull b D,dist x y≤t:=by
  unfold mixedHull
  rw [layered_hull _ (fun i=>(convex_singleton (b i)).prod (cv i)) (fun i=>(Set.singleton_nonempty (b i)).prod (nc i))]
  rw [layered_hull _ (fun i=>(convex_singleton (b i)).prod (dv i)) (fun i=>(Set.singleton_nonempty (b i)).prod (nd i))]
  intro x hx
  obtain ⟨v,hv,hd⟩:=fixed_weights_tracking (simplexWeights I) (fun i=>({b i}:Set F)×ˢ(C i)) (fun i=>({b i}:Set F)×ˢ(D i)) 1 t (fun w h=>h)
    (by
      rintro i ⟨a,z⟩ ⟨ha,hz⟩
      obtain ⟨y,hy,hd⟩:=near i z hz
      exact ⟨(a,y),⟨ha,hy⟩,by simpa using hd⟩) x hx
  exact ⟨v,hv,by simpa using hd⟩
end EhrhartCluster
