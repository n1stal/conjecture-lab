module
public import NegativeWalshLift
public import PhysicalMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Actual Walsh moments of the lifted Schmidt amplitudes. The zero-character
contribution cancels *exactly*, leaving a continuous scaled difference. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical Topology
open Filter
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-- The zero-character part of the literal absolute Walsh moment. -/
def affineDCMoment {n} (g : H n → ℝ) (r : ℝ) : ℝ :=
  ∑ a : H n, |walshAF g a 0| ^ r

/-- The nonzero-character part, with the zero label represented by a literal zero. -/
def affineNonDCMoment {n} (g : H n → ℝ) (r : ℝ) : ℝ :=
  ∑ h : H n, if h = 0 then 0 else ∑ a : H n, |walshAF g a h| ^ r

lemma absWalshMoment_split {n} (g : H n → ℝ) (r : ℝ) :
    absWalshMoment g r = affineDCMoment g r + affineNonDCMoment g r := by
  classical
  unfold absWalshMoment affineDCMoment affineNonDCMoment
  rw [Finset.sum_comm]
  have he (h : H n) :
      (∑ a : H n, |walshAF g a h| ^ r) =
      (if h = 0 then (∑ a : H n, |walshAF g a 0| ^ r) else 0) +
      (if h = 0 then 0 else ∑ a : H n, |walshAF g a h| ^ r) := by
    by_cases hz : h = 0 <;> simp [hz]
  calc
    (∑ h : H n, ∑ a : H n, |walshAF g a h| ^ r) =
        ∑ h : H n, ((if h = 0 then (∑ a : H n, |walshAF g a 0| ^ r) else 0) +
          (if h = 0 then 0 else ∑ a : H n, |walshAF g a h| ^ r)) :=
      Finset.sum_congr rfl (fun h _ => he h)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The exact non-DC moment after dividing out the common perturbation
factor. It is well defined at zero, without taking a quotient. -/
def scaledNonDC {n} (g : H n → ℝ) (r t : ℝ) : ℝ :=
  ∑ h : H n, if h = 0 then 0 else
    ∑ a : H n, |lead g a h + t * walshAF g a h| ^ r

def scaledDiff {n} (g gp : H n → ℝ) (r t : ℝ) : ℝ :=
  scaledNonDC g r t - scaledNonDC gp r t

lemma nonDC_factor {n} (g : H n → ℝ) (r t : ℝ) (ht : 0 ≤ t) :
    affineNonDCMoment (perturbed g t) r = t ^ r * scaledNonDC g r t := by
  classical
  unfold affineNonDCMoment scaledNonDC
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hz : h = 0
  · simp [hz]
  · rw [ite_eq_right hz, ite_eq_right hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [walsh_perturbed, ite_eq_right hz, zero_add,
      show t * lead g a h + t ^ 2 * walshAF g a h =
        t * (lead g a h + t * walshAF g a h) by ring,
      abs_mul, abs_of_nonneg ht, Real.mul_rpow ht (abs_nonneg _)]

lemma scaledNonDC_continuous {n} (g : H n → ℝ) (r : ℝ) (hr : 0 < r) :
    Continuous (scaledNonDC g r) := by
  classical
  unfold scaledNonDC
  refine continuous_finsetSum Finset.univ ?_
  intro h _
  by_cases hz : h = 0
  · simp only [hz, ite_true]
    exact continuous_const
  · simp only [ite_eq_right hz]
    refine continuous_finsetSum Finset.univ ?_
    intro a _
    have hlin : Continuous (fun t : ℝ => lead g a h + t * walshAF g a h) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (Real.continuous_rpow_const hr.le).comp (continuous_abs.comp hlin)

theorem scaledDiff_continuous {n} (g gp : H n → ℝ) (r : ℝ) (hr : 0 < r) :
    Continuous (scaledDiff g gp r) :=
  (scaledNonDC_continuous g r hr).sub (scaledNonDC_continuous gp r hr)

theorem scaledDiff_zero_lift {n} (u v vp : H n → ℝ) (r : ℝ) :
    scaledDiff (liftWith u v) (liftWith u vp) r 0 =
      (Fintype.card (H (n+1)) : ℝ)/2 *
        ((∑ h : H n, |4 * vectorWalsh v h| ^ r) -
         (∑ h : H n, |4 * vectorWalsh vp h| ^ r)) := by
  unfold scaledDiff scaledNonDC
  simp only [zero_mul, add_zero]
  exact lead_lift_difference u v vp (fun x => |x| ^ r)

theorem scaledDiff_zero_lift_scaled {n} (u v vp : H n → ℝ) (r : ℝ) :
    scaledDiff (liftWith u v) (liftWith u vp) r 0 =
      ((Fintype.card (H (n+1)) : ℝ)/2 * (4 : ℝ)^r) *
        ((∑ h : H n, |vectorWalsh v h| ^ r) -
         (∑ h : H n, |vectorWalsh vp h| ^ r)) := by
  have he (z : ℝ) : |4*z|^r = (4:ℝ)^r * |z|^r := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg z)]
  rw [scaledDiff_zero_lift]
  simp_rw [he, ← Finset.mul_sum]
  ring

/-- Exact factorization of the actual absolute Walsh moment difference;
the DC terms cancel without an approximation. -/
theorem absWalshMoment_lift_factor {n} (u v vp : H n → ℝ)
    (hv : ∀ a, autoCorr vp a = autoCorr v a ∨ autoCorr vp a = -autoCorr v a)
    (r t : ℝ) (ht : 0 ≤ t) :
    absWalshMoment (perturbed (liftWith u v) t) r -
      absWalshMoment (perturbed (liftWith u vp) t) r =
      t^r * scaledDiff (liftWith u v) (liftWith u vp) r t := by
  have hdc :
      affineDCMoment (perturbed (liftWith u v) t) r =
      affineDCMoment (perturbed (liftWith u vp) t) r :=
    dc_test_eq u v vp hv t (fun x => |x| ^ r)
  rw [absWalshMoment_split, absWalshMoment_split, hdc,
    nonDC_factor _ _ _ ht, nonDC_factor _ _ _ ht, scaledDiff]
  ring

lemma scaledDiff_neg_near {n} (g gp : H n → ℝ) (r : ℝ) (hr : 0 < r)
    (hneg : scaledDiff g gp r 0 < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → scaledDiff g gp r t < 0 := by
  have hc : ContinuousAt (scaledDiff g gp r) (0 : ℝ) :=
    (scaledDiff_continuous g gp r hr).continuousAt
  have hz : ContinuousAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) := continuousAt_const
  have he : ∀ᶠ t : ℝ in 𝓝 0, scaledDiff g gp r t < 0 :=
    hc.eventually_lt hz hneg
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun t ht htd => hs ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_pos ht]
  exact htd

lemma scaledDiff_pos_near {n} (g gp : H n → ℝ) (r : ℝ) (hr : 0 < r)
    (hpos : 0 < scaledDiff g gp r 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → 0 < scaledDiff g gp r t := by
  have hc : ContinuousAt (scaledDiff g gp r) (0 : ℝ) :=
    (scaledDiff_continuous g gp r hr).continuousAt
  have hz : ContinuousAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) := continuousAt_const
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < scaledDiff g gp r t :=
    hz.eventually_lt hc hpos
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun t ht htd => hs ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_pos ht]
  exact htd

lemma lift_scale_pos (n : ℕ) (r : ℝ) :
    0 < (Fintype.card (H (n+1)) : ℝ)/2 * (4:ℝ)^r := by
  have hc : 0 < (Fintype.card (H (n+1)):ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:H (n+1))⟩)
  exact mul_pos (div_pos hc (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Any strict negative leading Walsh-majorant gap becomes a strict
negative gap of the actual moments at all sufficiently small positive t. -/
theorem absWalshMoment_lift_lt_near {n} (u v vp : H n → ℝ)
    (hv : ∀ a, autoCorr vp a = autoCorr v a ∨ autoCorr vp a = -autoCorr v a)
    (r : ℝ) (hr : 0 < r)
    (hW : (∑ h : H n, |vectorWalsh v h|^r) < ∑ h : H n, |vectorWalsh vp h|^r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      absWalshMoment (perturbed (liftWith u v) t) r <
      absWalshMoment (perturbed (liftWith u vp) t) r := by
  have hneg : scaledDiff (liftWith u v) (liftWith u vp) r 0 < 0 := by
    rw [scaledDiff_zero_lift_scaled]
    exact mul_neg_of_pos_of_neg (lift_scale_pos n r) (sub_neg.mpr hW)
  obtain ⟨δ, hδ, hs⟩ := scaledDiff_neg_near _ _ r hr hneg
  refine ⟨δ, hδ, ?_⟩
  intro t ht htd
  apply sub_neg.mp
  rw [absWalshMoment_lift_factor u v vp hv r t ht.le]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht r) (hs t ht htd)

/-- The positive-gap counterpart, needed for Rényi orders below one. -/
theorem absWalshMoment_lift_gt_near {n} (u v vp : H n → ℝ)
    (hv : ∀ a, autoCorr vp a = autoCorr v a ∨ autoCorr vp a = -autoCorr v a)
    (r : ℝ) (hr : 0 < r)
    (hW : (∑ h : H n, |vectorWalsh vp h|^r) < ∑ h : H n, |vectorWalsh v h|^r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      absWalshMoment (perturbed (liftWith u v) t) r >
      absWalshMoment (perturbed (liftWith u vp) t) r := by
  have hpos : 0 < scaledDiff (liftWith u v) (liftWith u vp) r 0 := by
    rw [scaledDiff_zero_lift_scaled]
    exact mul_pos (lift_scale_pos n r) (sub_pos.mpr hW)
  obtain ⟨δ, hδ, hs⟩ := scaledDiff_pos_near _ _ r hr hpos
  refine ⟨δ, hδ, ?_⟩
  intro t ht htd
  apply sub_pos.mp
  rw [absWalshMoment_lift_factor u v vp hv r t ht.le]
  exact mul_pos (Real.rpow_pos_of_pos ht r) (hs t ht htd)

#print axioms scaledDiff_continuous
#print axioms scaledDiff_zero_lift_scaled
#print axioms absWalshMoment_lift_factor
#print axioms absWalshMoment_lift_lt_near
#print axioms absWalshMoment_lift_gt_near
end E27
end
