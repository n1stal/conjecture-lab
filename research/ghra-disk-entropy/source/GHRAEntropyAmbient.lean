module
public import GHRAEntropyMean

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Metric Complex Real Bornology
open scoped Topology Classical ENNReal Interval

variable {K : Set ℂ}

/-- Every positive-radius circle contains a point farther from the origin
than its center. The point can be taken at angle zero or pi. -/
private theorem circle_farther_angle (a : ℂ) {r : ℝ} (hr : 0<r) :
    ∃ θ ∈ Icc (0:ℝ) (2*π), ‖a‖ < ‖circleMap a r θ‖ := by
  by_cases ha : 0≤a.re
  · refine ⟨0,⟨le_rfl,Real.two_pi_pos.le⟩,?_⟩
    have he : circleMap a r 0 = a+(r:ℂ) := by simp [circleMap]
    rw [he]
    by_contra hn
    have h := pow_le_pow_left₀ (norm_nonneg (a+(r:ℂ))) (le_of_not_gt hn) 2
    rw [Complex.sq_norm,Complex.sq_norm] at h
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,add_zero] at h
    nlinarith [sq_pos_of_pos hr,mul_nonneg ha hr.le]
  · refine ⟨π,⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩,?_⟩
    have he : circleMap a r π = a-(r:ℂ) := by
      simp [circleMap,Complex.exp_pi_mul_I,sub_eq_add_neg]
    rw [he]
    by_contra hn
    have h := pow_le_pow_left₀ (norm_nonneg (a-(r:ℂ))) (le_of_not_gt hn) 2
    rw [Complex.sq_norm,Complex.sq_norm] at h
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero] at h
    nlinarith [sq_pos_of_pos hr,mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge ha) hr.le]

private theorem circleAverage_lt_const_of_angle (f : ℂ→ℝ) (hf : Continuous f)
    (a : ℂ) (r C : ℝ) (h : ∀ θ:ℝ, f (circleMap a r θ)≤C)
    (hlt : ∃ θ∈Icc (0:ℝ) (2*π), f (circleMap a r θ)<C) :
    Real.circleAverage f a r < C := by
  have hi :
      (∫ θ in 0..2*π,f (circleMap a r θ)) <
        ∫ θ in 0..2*π, C :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.two_pi_pos (hf.comp (continuous_circleMap a r)).continuousOn
      continuous_const.continuousOn (fun θ _=>h θ) hlt
  rw [←Real.circleAverage_const C a r]
  simp only [Real.circleAverage_def,smul_eq_mul]
  exact mul_lt_mul_of_pos_left hi (inv_pos.mpr Real.two_pi_pos)

/-- An elementary maximum principle for any continuous circle-submean
function. The farthest global maximizer must be on the frontier. -/
private theorem circle_extremum_frontier (f : ℂ→ℝ) (hf : Continuous f)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (L : ℝ) (hL : 0<L)
    (hsub : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ L → closedBall a r ⊆ Ω →
      f a≤Real.circleAverage f a r)
    {x : ℂ} (hx : x∈Ω) : ∃ z∈frontier Ω, f x≤f z := by
  have hc : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨a,ha,hamax⟩ := hc.exists_isMaxOn ⟨x,subset_closure hx⟩ hf.continuousOn
  let M : Set ℂ := closure Ω ∩ {z | f z=f a}
  have hM : IsCompact M := hc.inter_right (isClosed_eq hf continuous_const)
  have haM : a∈M := ⟨ha,rfl⟩
  obtain ⟨b,hbM,hbnorm⟩ := hM.exists_isMaxOn ⟨a,haM⟩ continuous_norm.continuousOn
  have hbcl : b∈closure Ω := hbM.1
  have hbf : f b=f a := hbM.2
  have hmax : ∀ z∈closure Ω, f z≤f a := fun z hz=>hamax hz
  by_cases hbΩ : b∈Ω
  · obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ b hbΩ
    let r : ℝ := min d L / 2
    have hr : 0<r := half_pos (lt_min hd hL)
    have hrd : r<d := by
      have hh : min d L≤d := min_le_left _ _
      dsimp [r]
      linarith
    have hrL : r≤L := by
      have hh : min d L≤L := min_le_right _ _
      dsimp [r]
      linarith
    have hclosed : closedBall b r⊆Ω :=
      (closedBall_subset_ball hrd).trans hball
    have hcircle (θ : ℝ) : circleMap b r θ∈closure Ω :=
      subset_closure (hclosed (circleMap_mem_closedBall b hr.le θ))
    obtain ⟨θ,hθ,hfar⟩ := circle_farther_angle b hr
    have hlt : f (circleMap b r θ)<f a := by
      refine lt_of_le_of_ne (hmax _ (hcircle θ)) ?_
      intro he
      have hm : circleMap b r θ∈M := ⟨hcircle θ,he⟩
      exact (not_le_of_gt hfar) (hbnorm hm)
    have havg := circleAverage_lt_const_of_angle f hf b r (f a)
      (fun s=>hmax _ (hcircle s)) ⟨θ,hθ,hlt⟩
    have hs := hsub b hbΩ r hr hrL hclosed
    rw [hbf] at hs
    exact False.elim ((not_le_of_gt havg) hs)
  · refine ⟨b,?_,?_⟩
    · change b∈closure Ω \ interior Ω
      exact ⟨hbcl,fun h=>hbΩ (interior_subset h)⟩
    · rw [hbf]
      exact hmax x (subset_closure hx)

/-- Minimum at the frontier of an arbitrary bounded open region separated
from a full-measure subset of the support. -/
theorem ambientTruncPotential_min_frontier (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (A : Set K)
    (hA : ∀ᵐ y ∂μ,y∈A) (R : ℕ) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hsep : ∀ z∈closure Ω,∀ y∈A,Real.exp (-(R:ℝ))≤dist z (y:ℂ))
    {x : ℂ} (hx : x∈Ω) :
    ∃ z∈frontier Ω,ambientTruncPotential μ R z≤ambientTruncPotential μ R x := by
  let f : ℂ→ℝ := fun z=> -ambientTruncPotential μ R z
  have hf : Continuous f := (continuous_ambientTruncPotential hK μ R).neg
  have hsub : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ Real.exp (-(R:ℝ)) → closedBall a r ⊆ Ω →
      f a≤Real.circleAverage f a r := by
    intro a ha r hr hrR hclosed
    have he := ambientTruncPotential_circle_eq_of_separated hK μ A hA R a hr hrR
      (fun z hz y hy=>hsep z (subset_closure (hclosed hz)) y hy)
    have hn : Real.circleAverage f a r =
        -Real.circleAverage (ambientTruncPotential μ R) a r := by
      simp only [f,Real.circleAverage_def,intervalIntegral.integral_neg,smul_neg]
    simpa only [hn,he,f] using (le_rfl : -ambientTruncPotential μ R a≤-ambientTruncPotential μ R a)
  obtain ⟨z,hz,hzx⟩ := circle_extremum_frontier f hf Ω hΩ hb
    (Real.exp (-(R:ℝ))) (Real.exp_pos _) hsub hx
  exact ⟨z,hz,neg_le_neg_iff.mp hzx⟩

/-- A truncated potential attains its maximum over any disk on the boundary. -/
theorem ambientTruncPotential_boundary_max (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℕ) {r : ℝ} (hr : 0<r) :
    ∃ y:ℂ,‖y‖=r ∧ ∀ z:ℂ,‖z‖≤r→
      ambientTruncPotential μ R z≤ambientTruncPotential μ R y := by
  let f := ambientTruncPotential μ R
  have hf := continuous_ambientTruncPotential hK μ R
  have hne : (sphere (0:ℂ) r).Nonempty :=
    ⟨circleMap 0 r 0,circleMap_mem_sphere 0 hr.le 0⟩
  obtain ⟨y,hy,hymax⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn hne hf.continuousOn
  refine ⟨y,?_,?_⟩
  · simpa only [mem_sphere,dist_zero_right] using hy
  intro z hz
  by_cases hzr : ‖z‖=r
  · exact hymax (by simpa only [mem_sphere,dist_zero_right] using hzr)
  · have hzin : z∈ball (0:ℂ) r := by
      simpa only [mem_ball,dist_zero_right] using lt_of_le_of_ne hz hzr
    obtain ⟨w,hw,hzw⟩ := circle_extremum_frontier f hf (ball (0:ℂ) r)
      isOpen_ball isBounded_ball 1 zero_lt_one
      (fun a _ t ht _ _=>ambientTruncPotential_submean hK μ R a ht) hzin
    exact hzw.trans (hymax (frontier_ball_subset_sphere hw))

/-- Genuine extended logarithmic potential, with possible value minus infinity,
attains a boundary maximum on every disk. Compactness and antitonicity let
the maximizing boundary points of the finite truncations converge. -/
theorem ambientExtendedPotential_boundary_max (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) :
    ∃ y:ℂ,‖y‖=r ∧ ∀ z:ℂ,‖z‖≤r→
      ambientExtendedPotential μ z≤ambientExtendedPotential μ y := by
  choose y hy hmax using fun R:ℕ=>ambientTruncPotential_boundary_max hK μ R hr
  have hys (R : ℕ) : y R∈sphere (0:ℂ) r := by
    simpa only [mem_sphere,dist_zero_right] using hy R
  obtain ⟨w,hw,φ,hφ,hlim⟩ := (isCompact_sphere (0:ℂ) r).tendsto_subseq hys
  refine ⟨w,?_,?_⟩
  · simpa only [mem_sphere,dist_zero_right] using hw
  intro z hz
  change ambientExtendedPotential μ z≤⨅ S:ℕ,(ambientTruncPotential μ S w:EReal)
  apply le_iInf
  intro S
  have hlimS : Tendsto (fun n=>
      (ambientTruncPotential μ S (y (φ n)):EReal)) atTop
      (𝓝 (ambientTruncPotential μ S w:EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_ambientTruncPotential hK μ S)).continuousAt.tendsto.comp hlim
  apply ge_of_tendsto hlimS
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop S)] with n hn
  calc
    ambientExtendedPotential μ z ≤ (ambientTruncPotential μ (φ n) z:EReal) :=
      iInf_le (fun R:ℕ=>(ambientTruncPotential μ R z:EReal)) (φ n)
    _ ≤ (ambientTruncPotential μ (φ n) (y (φ n)):EReal) :=
      EReal.coe_le_coe_iff.mpr (hmax (φ n) z hz)
    _ ≤ (ambientTruncPotential μ S (y (φ n)):EReal) :=
      EReal.coe_le_coe_iff.mpr (ambientTruncPotential_antitone hK μ (y (φ n)) hn)

end GHRAOne
