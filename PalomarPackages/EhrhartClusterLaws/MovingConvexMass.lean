module
public import InteriorTracking
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
@[expose] public section
open Set Metric MeasureTheory Filter Topology
namespace EhrhartCluster
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
/-- Portmanteau upper bound for sequence-dependent sets tracked from outside. -/
theorem moving_limsup (μ:ProbabilityMeasure E) (ν:ℕ→ProbabilityMeasure E)
    (hw:Tendsto ν atTop (𝓝 μ)) (C:Set E) (S:ℕ→Set E)
    (h:∀r:ℝ,0<r→∀ᶠ n in atTop,S n⊆cthickening r C):
    (atTop.limsup fun n=>(ν n:Measure E) (S n))≤(μ:Measure E) (closure C):=by
  have t:=tendsto_measure_cthickening (μ:=(μ:Measure E)) (s:=C)
    ⟨1,by norm_num,measure_ne_top _ _⟩
  apply ge_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin (α:=ℝ) (s:=Ioi (0:ℝ))] with r hr
  exact (limsup_le_limsup ((h r hr).mono fun n hn=>measure_mono (μ:=(ν n:Measure E)) hn)).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_cthickening)

variable [NormedSpace ℝ E]
/-- Weak convergence against varying closed convex bodies is valid even when
the bodies collapse in dimension, provided their limiting frontier is null. -/
theorem moving_convex_mass (μ:ProbabilityMeasure E) (ν:ℕ→ProbabilityMeasure E)
    (hw:Tendsto ν atTop (𝓝 μ)) (C:Set E) (S:ℕ→Set E)
    (hc:∀n,Convex ℝ (S n)) (hcl:∀n,IsClosed (S n))
    (hfront:(μ:Measure E) (frontier C)=0)
    (ht:∀r:ℝ,0<r→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤r)∧
      (∀y∈C,∃x∈S n,dist y x≤r)):
    Tendsto (fun n=>(ν n:Measure E) (S n)) atTop (𝓝 ((μ:Measure E) C)):=by
  have upper:=moving_limsup μ ν hw C S (by
    intro r hr
    filter_upwards [ht r hr] with n hn
    intro x hx
    obtain ⟨y,hy,hd⟩:=hn.1 x hx
    exact mem_cthickening_of_dist_le x y r C hy hd)
  rw [measure_closure_of_null_frontier hfront] at upper
  have lower:=moving_limsup μ ν hw Cᶜ (fun n=>(S n)ᶜ) (by
    intro r hr
    filter_upwards [ht (r/2) (by linarith)] with n hn
    intro x hx
    by_contra outside
    apply hx
    apply ball_tracking_center (S n) (hc n) (hcl n) x (r/2) (by linarith)
    intro y hy
    apply hn.2
    by_contra hy'
    apply outside
    apply mem_cthickening_of_dist_le x y r Cᶜ hy'
    rw [dist_comm]
    have h':dist y x≤2*(r/2):=hy
    linarith)
  rw [measure_closure_of_null_frontier (by simpa only [frontier_compl] using hfront)] at lower
  have mC:NullMeasurableSet C (μ:Measure E):=nullMeasurableSet_of_null_frontier hfront
  have cfun:(fun n=>(ν n:Measure E) (S n)ᶜ)=(fun x:ENNReal=>1-x) ∘
      (fun n=>(ν n:Measure E) (S n)):=by
    funext n
    simp [measure_compl (hcl n).measurableSet (measure_ne_top _ _)]
  rw [cfun] at lower
  have key:=antitone_const_tsub.map_liminf_of_continuousAt (F:=atTop)
    (fun n=>(ν n:Measure E) (S n)) (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt
  rw [← key] at lower
  have ml:(μ:Measure E) Cᶜ=1-(μ:Measure E) C:=by
    simpa using measure_compl₀ mC (measure_ne_top _ _)
  rw [ml] at lower
  apply tendsto_of_le_liminf_of_limsup_le _ upper
  · have h1:(μ:Measure E) C≤1:=by simpa using measure_mono (μ:=(μ:Measure E)) (subset_univ C)
    have h2:(atTop.liminf fun n=>(ν n:Measure E) (S n))≤1:=by
      apply liminf_le_of_frequently_le'
      exact .of_forall fun n=>by simpa using measure_mono (μ:=(ν n:Measure E)) (subset_univ (S n))
    have hh:(1:ENNReal)-(1-(μ:Measure E) C)≤1-(1-atTop.liminf (fun n=>(ν n:Measure E) (S n))):=antitone_const_tsub lower
    simpa only [ENNReal.sub_sub_cancel ENNReal.one_ne_top h1,ENNReal.sub_sub_cancel ENNReal.one_ne_top h2] using hh
#print axioms moving_convex_mass
end EhrhartCluster
