module
public import WrongLimitBase
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal

/-- The genuine finite wrong-limit set, as a subset of the interval. -/
def wrongLimitSet (X:Rows) (f:C(Interval,ℝ)) : Set Interval :=
  {x | ∃ L:ℝ,L≠f x ∧ Tendsto
    (fun n:ℕ=>(interpolate X f n).eval (x:ℝ)) atTop (𝓝 L)}

/-- The still larger set where approximation eventually stays a
strictly positive distance from the right value. -/
def awaySet (X:Rows) (f:C(Interval,ℝ)) : Set Interval :=
  {x | ∃ δ:ℝ,0<δ ∧ ∀ᶠ n:ℕ in atTop,
      δ≤ |(interpolate X f n).eval (x:ℝ)-f x|}

def farSet (X:Rows) (f:C(Interval,ℝ)) (m N:ℕ) : Set Interval :=
  {x | ∀ n≥N,1/((m:ℝ)+1) ≤ |(interpolate X f n).eval (x:ℝ)-f x|}

theorem farSet_closed (X:Rows) (f:C(Interval,ℝ)) (m N:ℕ) :
    IsClosed (farSet X f m N) := by
  have he : farSet X f m N =
      ⋂ n : {n:ℕ // N≤n}, {x:Interval |
        1/((m:ℝ)+1)≤ |(interpolate X f n.val).eval (x:ℝ)-f x|} := by
    ext x
    simp only [farSet,Set.mem_ofPred_eq,Set.mem_iInter,Subtype.forall]
  rw [he]
  apply isClosed_iInter
  intro n
  exact isClosed_le continuous_const
    ((interpolate_continuous X f n.val).sub f.continuous).abs

theorem farSet_nowhereDense {X:Rows} {f:C(Interval,ℝ)}
    (hX:∀ n,Function.Injective (X n)) (hm:rows_mesh X) (m N:ℕ) :
    IsNowhereDense (farSet X f m N) := by
  apply (farSet_closed X f m N).isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨n,hn,hcov⟩ : ∃ n:ℕ,N≤n ∧
      ∀ x:Interval,∃ i:Fin (n+1),dist (X n i) x<ε :=
    ((eventually_ge_atTop N).and (hm ε hε)).exists
  obtain ⟨i,hi⟩ := hcov x
  have hmem : X n i ∈ farSet X f m N :=
    interior_subset (hball (Metric.mem_ball.mpr hi))
  have hbad := hmem n hn
  rw [interpolate_at_node hX n i,sub_self,abs_zero] at hbad
  have hp : 0<1/((m:ℝ)+1) := by positivity
  linarith

/-- Under the natural vanishing-mesh requirement, an approximation
which stays wrong cannot do so on a nonmeagre set. -/
theorem awaySet_meagre {X:Rows} {f:C(Interval,ℝ)}
    (hX:∀ n,Function.Injective (X n)) (hm:rows_mesh X) :
    IsMeagre (awaySet X f) := by
  have hun : IsMeagre (⋃ a : ℕ×ℕ, farSet X f a.1 a.2) :=
    isMeagre_iUnion (fun a=> (farSet_nowhereDense hX hm a.1 a.2).isMeagre)
  apply hun.mono
  intro x hx
  obtain ⟨δ,hδ,he⟩ := hx
  obtain ⟨m,hsmall⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply Set.mem_iUnion.mpr
  refine ⟨(m,N),?_⟩
  intro n hn
  exact hsmall.le.trans (hN n hn)

theorem wrongLimitSet_subset_awaySet (X:Rows) (f:C(Interval,ℝ)) :
    wrongLimitSet X f ⊆ awaySet X f := by
  intro x hx
  obtain ⟨L,hL,hconv⟩ := hx
  have hd : 0< |L-f x| := abs_pos.mpr (sub_ne_zero.mpr hL)
  have ht : Tendsto (fun n:ℕ=>|(interpolate X f n).eval (x:ℝ)-f x|)
      atTop (𝓝 |L-f x|) := (hconv.sub tendsto_const_nhds).abs
  refine ⟨|L-f x|/2,by positivity,?_⟩
  filter_upwards [(tendsto_order.mp ht).1 (|L-f x|/2) (by linarith)] with n hn
  exact hn.le

/-- Category is genuinely different from measure: all arrays with
vanishing mesh have a meagre set of wrong finite limits. -/
theorem wrongLimitSet_meagre {X:Rows} {f:C(Interval,ℝ)}
    (hX:∀ n,Function.Injective (X n)) (hm:rows_mesh X) :
    IsMeagre (wrongLimitSet X f) :=
  (awaySet_meagre hX hm).mono (wrongLimitSet_subset_awaySet X f)

end TuranErdos1980
