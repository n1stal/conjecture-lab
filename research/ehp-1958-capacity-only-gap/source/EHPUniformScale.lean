module
public import EHPUniformCircleCapacity
public import GHRAOneFekete
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open Set Filter Finset
open scoped BigOperators Classical Topology

/-- A genuine injective tuple in a compact supplies a positive transfinite
approximant, and a lower bound on its logarithm by the normalized log sum. -/
theorem log_transfinite_ge_tuple {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) (x : Fin (n+2) → K) (hi : Function.Injective x) :
    0 < transfiniteDiameter K n ∧
      pairLogSum n x / (((n:ℝ)+2)*((n:ℝ)+1)) ≤
        Real.log (transfiniteDiameter K n) := by
  obtain ⟨y,hy,hmax⟩ := exists_fekete hK hne n
  have hxpos := (diameterProduct_pos_iff n x).2 hi
  have hypos := hxpos.trans_le (hmax x)
  have hj := (diameterProduct_pos_iff n y).1 hypos
  constructor
  · unfold transfiniteDiameter
    rw [← hy]
    exact Real.rpow_pos_of_pos hypos _
  · rw [fekete_log_eq n y hy hj]
    have hlog := Real.log_le_log hxpos (hmax x)
    rw [log_diameterProduct n x hi,log_diameterProduct n y hj] at hlog
    exact div_le_div_of_nonneg_right hlog (by positivity)

/-- Scaling of the literal unit circle, with its inverse. -/
def scaleCircle (c : ℝ) (hc : 0 < c) (x : unitCircleSet) : circleSet c :=
  ⟨(c:ℂ)*(x:ℂ), by
    change ‖(c:ℂ)*(x:ℂ)‖ = c
    have hx : ‖(x:ℂ)‖ = 1 := x.property
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hx,mul_one]⟩

def unscaleCircle (c : ℝ) (hc : 0 < c) (x : circleSet c) : unitCircleSet :=
  ⟨(x:ℂ)/(c:ℂ), by
    change ‖(x:ℂ)/(c:ℂ)‖ = 1
    have hx : ‖(x:ℂ)‖ = c := x.property
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hx,div_self hc.ne']⟩

theorem scale_unscaleCircle (c : ℝ) (hc : 0<c) (x : circleSet c) :
    scaleCircle c hc (unscaleCircle c hc x) = x := by
  apply Subtype.ext
  change (c:ℂ)*((x:ℂ)/(c:ℂ)) = (x:ℂ)
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp [h] <;> ring

theorem unscale_scaleCircle (c : ℝ) (hc : 0<c) (x : unitCircleSet) :
    unscaleCircle c hc (scaleCircle c hc x) = x := by
  apply Subtype.ext
  change ((c:ℂ)*(x:ℂ))/(c:ℂ) = (x:ℂ)
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp [h] <;> ring

theorem scaleCircle_injective (c : ℝ) (hc : 0<c) : Function.Injective (scaleCircle c hc) :=
  (show Function.LeftInverse (unscaleCircle c hc) (scaleCircle c hc) from
    unscale_scaleCircle c hc).injective

theorem unscaleCircle_injective (c : ℝ) (hc : 0<c) : Function.Injective (unscaleCircle c hc) :=
  (show Function.LeftInverse (scaleCircle c hc) (unscaleCircle c hc) from
    scale_unscaleCircle c hc).injective

theorem scaleCircle_dist (c : ℝ) (hc : 0<c) (x y : unitCircleSet) :
    dist (scaleCircle c hc x) (scaleCircle c hc y) = c * dist x y := by
  change dist ((c:ℂ)*(x:ℂ)) ((c:ℂ)*(y:ℂ)) = c * dist (x:ℂ) (y:ℂ)
  simp only [dist_eq_norm, ←mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc]

/-- Exact logarithmic scaling for every injective finite unit-circle tuple;
the diagonal is omitted, so precisely (n+2)(n+1) terms are shifted. -/
theorem scaleCircle_pairLogSum (c : ℝ) (hc : 0<c) (n : ℕ)
    (x : Fin (n+2) → unitCircleSet) (hi : Function.Injective x) :
    pairLogSum n (scaleCircle c hc ∘ x) = pairLogSum n x +
      (((n:ℝ)+2)*((n:ℝ)+1))*Real.log c := by
  have ht (i j : Fin (n+2)) :
      (if i=j then 0 else logKernel (scaleCircle c hc (x i)) (scaleCircle c hc (x j))) =
      (if i=j then 0 else logKernel (x i) (x j)) + (if i=j then 0 else Real.log c) := by
    by_cases h : i=j
    · simp [h]
    · have hd : dist (x i) (x j) ≠ 0 := dist_ne_zero.mpr (fun he=>h (hi he))
      simp only [h,if_false,logKernel,scaleCircle_dist c hc]
      rw [Real.log_mul hc.ne' hd,add_comm]
  have hrow (i : Fin (n+2)) :
      (∑ j : Fin (n+2), if i=j then 0 else Real.log c) = ((n:ℝ)+1)*Real.log c := by
    have he (j : Fin (n+2)) : (if i=j then 0 else Real.log c) =
        Real.log c - (if i=j then Real.log c else 0) := by
      by_cases h : i=j <;> simp [h]
    simp_rw [he,Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
    <;> ring
  unfold pairLogSum
  simp only [Function.comp_apply]
  simp_rw [ht,Finset.sum_add_distrib,hrow]
  congr 1
  simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  <;> ring

/-- At every positive unit approximant, the scaled radius approximant has
exactly the expected normalized logarithm. -/
theorem circleSet_log_transfinite_scale (c : ℝ) (hc : 0<c) (n : ℕ)
    (hp : 0<transfiniteDiameter unitCircleSet n) :
    0<transfiniteDiameter (circleSet c) n ∧
      Real.log (transfiniteDiameter (circleSet c) n) =
        Real.log c + Real.log (transfiniteDiameter unitCircleSet n) := by
  obtain ⟨x,hx,_⟩ := exists_fekete unitCircle_compact unitCircle_nonempty n
  have hix := fekete_injective_of_pos n x hx hp
  let y := scaleCircle c hc ∘ x
  have hiy : Function.Injective y := (scaleCircle_injective c hc).comp hix
  obtain ⟨hpos,hlower⟩ := log_transfinite_ge_tuple (circleSet_compact c)
    (circleSet_nonempty hc.le) n y hiy
  refine ⟨hpos,le_antisymm ?_ ?_⟩
  · obtain ⟨v,hv,_⟩ := exists_fekete (circleSet_compact c) (circleSet_nonempty hc.le) n
    have hiv := fekete_injective_of_pos n v hv hpos
    let u := unscaleCircle c hc ∘ v
    have hiu : Function.Injective u := (unscaleCircle_injective c hc).comp hiv
    have hs : scaleCircle c hc ∘ u = v := by
      funext i
      exact scale_unscaleCircle c hc (v i)
    have hscale := scaleCircle_pairLogSum c hc n u hiu
    rw [hs] at hscale
    have hbound := (log_transfinite_ge_tuple unitCircle_compact unitCircle_nonempty n u hiu).2
    rw [fekete_log_eq n v hv hiv,hscale]
    rw [add_div]
    have hden : (((n:ℝ)+2)*((n:ℝ)+1)) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hden]
    linarith
  · change pairLogSum n (scaleCircle c hc ∘ x) / _ ≤ _ at hlower
    rw [scaleCircle_pairLogSum c hc n x hix,add_div] at hlower
    have hden : (((n:ℝ)+2)*((n:ℝ)+1)) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hden] at hlower
    rw [fekete_log_eq n x hx hix]
    linarith

/-- Genuine radius-c transfinite diameter by scaling the unit circle. -/
theorem circleSet_transfinite {c : ℝ} (hc : 0<c) :
    Tendsto (transfiniteDiameter (circleSet c)) atTop (𝓝 c) := by
  have hunit : Tendsto (transfiniteDiameter unitCircleSet) atTop (𝓝 1) :=
    unitCircle_capacityOne
  have hpos : ∀ᶠ n in atTop, 0<transfiniteDiameter unitCircleSet n :=
    hunit.eventually_const_lt zero_lt_one
  have hlog : Tendsto (fun n=>Real.log (transfiniteDiameter unitCircleSet n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hunit
  have hlim : Tendsto (fun n=>Real.log (transfiniteDiameter (circleSet c) n))
      atTop (𝓝 (Real.log c)) := by
    have h := (tendsto_const_nhds (x:=Real.log c)).add hlog
    have he : ∀ᶠ n in atTop, Real.log c + Real.log (transfiniteDiameter unitCircleSet n) =
        Real.log (transfiniteDiameter (circleSet c) n) :=
      hpos.mono (fun n hn=>(circleSet_log_transfinite_scale c hc n hn).2.symm)
    simpa only [add_zero] using h.congr' he
  have he : ∀ᶠ n in atTop, Real.exp (Real.log (transfiniteDiameter (circleSet c) n)) =
      transfiniteDiameter (circleSet c) n :=
    hpos.mono (fun n hn=>Real.exp_log (circleSet_log_transfinite_scale c hc n hn).1)
  have H := Real.continuous_exp.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def,Real.exp_log hc] using H.congr' he

end GHRAOne
