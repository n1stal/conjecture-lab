module
public import WrongLimitBase
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
namespace TuranErdos1980

open Polynomial Set Filter
open scoped Classical Topology Polynomial

private def steepSign (b : Bool) : ℝ := if b then 1 else -1

private theorem steepSign_false : steepSign false = -1 := rfl

private theorem steepSign_true : steepSign true = 1 := rfl

private theorem steepSign_abs (b : Bool) : |steepSign b| = 1 := by
  cases b <;> norm_num [steepSign]

/-- An actual arbitrarily steep right difference quotient, of a prescribed sign. -/
private def steepSet (q : Interval) (m k : ℕ) (b : Bool) : Set C(Interval,ℝ) :=
  ⋃ t : {x : Interval | (q:ℝ) < (x:ℝ) ∧
      (x:ℝ) < min 1 ((q:ℝ) + 1 / ((k:ℝ)+1))},
    {f | (m:ℝ)*((t.1:ℝ)-(q:ℝ)) < steepSign b * (f t.1 - f q)}

private theorem mem_steepSet_iff {q : Interval} {m k : ℕ} {b : Bool} {f : C(Interval,ℝ)} :
    f ∈ steepSet q m k b ↔ ∃ t : Interval, (q:ℝ)<(t:ℝ) ∧
      (t:ℝ)<min 1 ((q:ℝ)+1/((k:ℝ)+1)) ∧
      (m:ℝ)*((t:ℝ)-(q:ℝ)) < steepSign b * (f t - f q) := by
  simp only [steepSet, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    exact ⟨t, ht.1, ht.2, h⟩
  · rintro ⟨t, ht, ht', h⟩
    exact ⟨⟨t, ht, ht'⟩, h⟩

private theorem steepSet_open (q : Interval) (m k : ℕ) (b : Bool) :
    IsOpen (steepSet q m k b) := by
  unfold steepSet
  apply isOpen_iUnion
  intro t
  exact isOpen_lt continuous_const
    (continuous_const.mul ((continuous_eval_const t.1).sub (continuous_eval_const q)))

private theorem steepSet_dense (q : Interval) (hq : (q:ℝ)<1) (m k : ℕ) (b : Bool) :
    Dense (steepSet q m k b) := by
  rw [Metric.dense_iff]
  intro h ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := q)) (ε/4) (by positivity)
  let d : ℝ := min δ (min (1-(q:ℝ))
    (min (1 / ((k:ℝ)+1)) (ε / (4*((m:ℝ)+1)))))
  have hd : 0<d := by
    dsimp [d]
    exact lt_min hδ (lt_min (sub_pos.mpr hq) (lt_min (by positivity) (by positivity)))
  have hdδ : d≤δ := min_le_left _ _
  have hd1 : d≤1-(q:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hdk : d≤1/((k:ℝ)+1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdm : d≤ε/(4*((m:ℝ)+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let t : Interval := ⟨(q:ℝ)+d/2, ⟨by linarith [q.2.1], by linarith⟩⟩
  have htq : (q:ℝ)<(t:ℝ) := by change (q:ℝ)<(q:ℝ)+d/2; linarith
  have htk : (t:ℝ)<min 1 ((q:ℝ)+1/((k:ℝ)+1)) := by
    apply lt_min
    · change (q:ℝ)+d/2<1
      linarith
    · change (q:ℝ)+d/2<(q:ℝ)+1/((k:ℝ)+1)
      linarith
  have hdist : dist t q < δ := by
    change dist ((t:ℝ)) ((q:ℝ)) < δ
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
    change (q:ℝ)+d/2-(q:ℝ)<δ
    linarith
  have hdiff : |h t - h q| < ε/4 := by
    simpa only [Real.dist_eq] using hcont hdist
  have hmprod : (m:ℝ)*((t:ℝ)-(q:ℝ)) < ε/4 := by
    have hp : 0<4*((m:ℝ)+1) := by positivity
    have hm := (le_div_iff₀ hp).mp hdm
    change (m:ℝ)*((q:ℝ)+d/2-(q:ℝ))<ε/4
    nlinarith only [hm, hd]
  let a : Interval → ℝ := fun z =>
    max 0 (min 1 (((z:ℝ)-(q:ℝ))/((t:ℝ)-(q:ℝ))))
  have hac : Continuous a := by
    exact continuous_const.max
      (continuous_const.min ((continuous_subtype_val.sub continuous_const).div_const _))
  have ha0 (z : Interval) : 0≤a z := le_max_left _ _
  have ha1 (z : Interval) : a z≤1 := max_le (by norm_num) (min_le_left _ _)
  have haq : a q=0 := by simp [a]
  have hat : a t=1 := by
    dsimp [a]
    rw [div_self (sub_ne_zero.mpr (ne_of_gt htq))]
    norm_num
  let p : C(Interval,ℝ) := ⟨fun z => steepSign b * (ε/2) * a z,
    continuous_const.mul hac⟩
  let f := h+p
  have hnorm : ‖p‖≤ε/2 := by
    apply (ContinuousMap.norm_le p (by positivity : 0≤ε/2)).2
    intro z
    change ‖steepSign b * (ε/2) * a z‖≤ε/2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, steepSign_abs,
      abs_of_nonneg (by positivity : 0≤ε/2), abs_of_nonneg (ha0 z), one_mul]
    nlinarith only [mul_nonneg (show 0≤ε/2 by positivity) (sub_nonneg.mpr (ha1 z))]
  refine ⟨f, ?_, mem_steepSet_iff.mpr ⟨t, htq, htk, ?_⟩⟩
  · change dist f h<ε
    rw [dist_eq_norm, show f-h=p by simp [f]]
    linarith
  · have hfq : f q=h q := by
      change h q+steepSign b*(ε/2)*a q=h q
      rw [haq]
      ring
    have hft : f t=h t+steepSign b*(ε/2) := by
      change h t+steepSign b*(ε/2)*a t=h t+steepSign b*(ε/2)
      rw [hat, mul_one]
    rw [hfq,hft]
    have hdiff' := abs_lt.mp hdiff
    cases b
    · rw [steepSign_false]
      linarith only [hmprod, hdiff'.1, hdiff'.2]
    · rw [steepSign_true]
      linarith only [hmprod, hdiff'.1, hdiff'.2]

private abbrev SteepIndex := (Σ j : ℕ, Fin (j+1)) × ℕ × ℕ × Bool

private def indexedSteep (u : SteepIndex) : Set C(Interval,ℝ) :=
  steepSet (grid u.1.1 u.1.2) u.2.1 u.2.2.1 u.2.2.2

private theorem exists_steep_function :
    ∃ f:C(Interval,ℝ), (∀ x,1<f x ∧ f x<3) ∧
      ∀ j (i:Fin (j+1)) (m k:ℕ) (b:Bool), f∈steepSet (grid j i) m k b := by
  have hD : Dense (⋂ u : SteepIndex, indexedSteep u) :=
    dense_iInter_of_isOpen (fun u => steepSet_open _ _ _ _)
      (fun u => steepSet_dense _ (grid_interior u.1.1 u.1.2).2 _ _ _)
  obtain ⟨f, hfball, hf⟩ := (Metric.dense_iff.mp hD)
    (ContinuousMap.const Interval (2:ℝ)) 1 (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · intro x
    change dist f (ContinuousMap.const Interval (2:ℝ)) < 1 at hfball
    have h := (ContinuousMap.dist_lt_iff (by norm_num : (0:ℝ)<1)).mp hfball x
    change dist (f x) (2:ℝ)<1 at h
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro j i m k b
    exact Set.mem_iInter.mp hf (⟨⟨j,i⟩,m,k,b⟩ : SteepIndex)

/-- Finite polynomial slope, proved by division by the root of P-P(q). -/
private theorem polynomial_slope_bound (P : Polynomial ℝ) (q : Interval) :
    ∃ M:ℝ, ∀ t:Interval, (q:ℝ)<(t:ℝ) →
      |P.eval (t:ℝ)-P.eval (q:ℝ)|≤M*((t:ℝ)-(q:ℝ)) := by
  obtain ⟨Q,hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (q:ℝ)) (p := P)
  let G : C(Interval,ℝ) := ⟨fun x => Q.eval (x:ℝ), Q.continuous.comp continuous_subtype_val⟩
  refine ⟨‖G‖, ?_⟩
  intro t ht
  have he := congrArg (fun R : Polynomial ℝ => R.eval (t:ℝ)) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at he
  rw [he,abs_mul,abs_of_pos (sub_pos.mpr ht)]
  have hnorm := ContinuousMap.norm_coe_le_norm G t
  change ‖Q.eval (t:ℝ)‖ ≤ ‖G‖ at hnorm
  rw [Real.norm_eq_abs] at hnorm
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr ht.le)

/-- The positive and negative steep witnesses force a genuine intervening root. -/
private theorem exists_crossing_root {f:C(Interval,ℝ)}
    (hf:∀ j (i:Fin (j+1)) (m k:ℕ) (b:Bool),f∈steepSet (grid j i) m k b)
    (j:ℕ) (i:Fin (j+1)) (P:Polynomial ℝ)
    (he:P.eval (grid j i:ℝ)=f (grid j i)) {r:ℝ} (hr:0<r) :
    ∃ x:Interval, (grid j i:ℝ)<(x:ℝ) ∧
      (x:ℝ)<min 1 ((grid j i:ℝ)+r) ∧ P.eval (x:ℝ)=f x := by
  let q := grid j i
  obtain ⟨M,hM⟩ := polynomial_slope_bound P q
  obtain ⟨m,hm⟩ := exists_nat_gt M
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨u, huq, huclose, hu⟩ := mem_steepSet_iff.mp (hf j i m k false)
  obtain ⟨v, hvq, hvclose, hv⟩ := mem_steepSet_iff.mp (hf j i m k true)
  have hsmall (x:Interval) (hx:(q:ℝ)<(x:ℝ)) :
      |P.eval (x:ℝ)-f q| < (m:ℝ)*((x:ℝ)-(q:ℝ)) := by
    have h := hM x hx
    rw [show P.eval (q:ℝ)=f q from he] at h
    exact h.trans_lt (mul_lt_mul_of_pos_right hm (sub_pos.mpr hx))
  let F : Interval → ℝ := fun x => f x - P.eval (x:ℝ)
  have hF : Continuous F := f.continuous.sub (P.continuous.comp continuous_subtype_val)
  have huF : F u<0 := by
    have h := abs_lt.mp (hsmall u huq)
    change f u-P.eval (u:ℝ)<0
    change (m:ℝ)*((u:ℝ)-(q:ℝ)) < steepSign false*(f u-f q) at hu
    rw [steepSign_false, neg_one_mul] at hu
    linarith only [h.1, hu]
  have hvF : 0<F v := by
    have h := abs_lt.mp (hsmall v hvq)
    change 0<f v-P.eval (v:ℝ)
    change (m:ℝ)*((v:ℝ)-(q:ℝ)) < steepSign true*(f v-f q) at hv
    rw [steepSign_true, one_mul] at hv
    linarith only [h.2, hv]
  have hul : (u:ℝ)<min 1 ((q:ℝ)+r) :=
    huclose.trans_le (min_le_min_left _ (add_le_add_right hk.le _))
  have hvl : (v:ℝ)<min 1 ((q:ℝ)+r) :=
    hvclose.trans_le (min_le_min_left _ (add_le_add_right hk.le _))
  let : Fact ((-1:ℝ)≤1) := ⟨by norm_num⟩
  rcases le_total u v with huv | hvu
  · obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc huv hF.continuousOn
        (show (0:ℝ)∈Set.Icc (F u) (F v) from ⟨huF.le,hvF.le⟩)
    have hx1 : (u:ℝ)≤(x:ℝ) := hx.1
    have hx2 : (x:ℝ)≤(v:ℝ) := hx.2
    refine ⟨x,huq.trans_le hx1,hx2.trans_lt hvl,?_⟩
    change f x-P.eval (x:ℝ)=0 at hzero
    linarith
  · obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc' hvu hF.continuousOn
        (show (0:ℝ)∈Set.Icc (F u) (F v) from ⟨huF.le,hvF.le⟩)
    have hx1 : (v:ℝ)≤(x:ℝ) := hx.1
    have hx2 : (x:ℝ)≤(u:ℝ) := hx.2
    refine ⟨x,hvq.trans_le hx1,hx2.trans_lt hul,?_⟩
    change f x-P.eval (x:ℝ)=0 at hzero
    linarith

/-- One positive continuous function has infinitely many exact intersections
with every polynomial that passes through any of the countably many grid points. -/
theorem exists_positive_crossing :
    ∃ f:C(Interval,ℝ), (∀ x,1<f x ∧ f x<3) ∧ Crossing f := by
  obtain ⟨f,hf,hs⟩ := exists_steep_function
  refine ⟨f,hf,?_⟩
  intro j i P he r hr
  let q := grid j i
  let S : Set Interval := {x | (q:ℝ)<(x:ℝ) ∧ (x:ℝ)<min 1 ((q:ℝ)+r) ∧
    P.eval (x:ℝ)=f x}
  change S.Infinite
  intro hfin
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_crossing_root hs j i P he hr
    exact ⟨x,hx⟩
  obtain ⟨x,hx,hxmin⟩ := Set.exists_min_image S (fun x:Interval => (x:ℝ)) hfin hn
  have hgap : 0<(x:ℝ)-(q:ℝ) := sub_pos.mpr hx.1
  obtain ⟨y,hyq,hyl,hye⟩ := exists_crossing_root hs j i P he (lt_min hr hgap)
  have hyS : y∈S := ⟨hyq, hyl.trans_le
    (min_le_min_left _ (add_le_add_right (min_le_left _ _) _)), hye⟩
  have hyLt : (y:ℝ)<(x:ℝ) := by
    have h1 := hyl.trans_le (min_le_right _ _)
    have h2 : min r ((x:ℝ)-(q:ℝ)) ≤ (x:ℝ)-(q:ℝ) := min_le_right _ _
    change (y:ℝ)<(q:ℝ)+min r ((x:ℝ)-(q:ℝ)) at h1
    linarith only [h1,h2]
  exact (not_lt_of_ge (hxmin y hyS)) hyLt

end TuranErdos1980
