module
public import TailRowWeight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Real intervalIntegral
open scoped Classical BigOperators Topology Polynomial Interval

private theorem rampEta_pos (Δ : ℝ) (j : ℕ) : 0<scaleEta Δ j := Real.exp_pos _

private theorem rampEta_zero (Δ : ℝ) : scaleEta Δ 0=1 := by simp [scaleEta,scaleL]

private theorem rampEta_step (Δ : ℝ) (j : ℕ) :
    scaleEta Δ j = scaleR Δ*scaleEta Δ (j+1) := by
  unfold scaleEta scaleL scaleR
  rw [←Real.exp_add]
  congr 1
  push_cast
  ring

private theorem rampEta_mono {Δ : ℝ} (hΔ : 0<Δ) (j : ℕ) :
    scaleEta Δ (j+1)≤scaleEta Δ j := by
  unfold scaleEta scaleL
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

private theorem rampEta_le_one {Δ : ℝ} (hΔ : 0<Δ) (j : ℕ) :
    scaleEta Δ j≤1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg j) hΔ.le))

private theorem rampInvKernel_integrable (d : ℝ) {a b : ℝ} (ha : 0<a) (hab:a≤b) :
    IntervalIntegrable (fun s:ℝ=>(s^2+d^2)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply (continuous_id.pow 2 |>.add continuous_const).continuousOn.inv₀
  intro s hs
  change s^2+d^2≠0
  exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha.trans_le hs.1)) (sq_nonneg d))

private theorem rampScale_step {Δ : ℝ} (hΔ : 0<Δ) (j : ℕ) (d : ℝ) :
    (Δ/scaleR Δ)*(scaleEta Δ (j+1)/(scaleEta Δ (j+1)^2+d^2)) ≤
      ∫ s in scaleEta Δ (j+1)..scaleEta Δ j,(s^2+d^2)⁻¹ := by
  let a:=scaleEta Δ (j+1)
  let b:=scaleEta Δ j
  let r:=scaleR Δ
  have ha:0<a:=rampEta_pos Δ _
  have hb:0<b:=rampEta_pos Δ _
  have hr:0<r:=Real.exp_pos _
  have hr1:1≤r:=Real.one_le_exp (by exact hΔ.le)
  have hab:a≤b:=rampEta_mono hΔ j
  have hba:b=r*a:=rampEta_step Δ j
  let c := a/(r*(a^2+d^2))
  have hi : IntervalIntegrable (fun s:ℝ=>c*s⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun s hs=>(ha.trans_le hs.1).ne')
  have hpt : ∀ s∈Icc a b, c*s⁻¹≤(s^2+d^2)⁻¹ := by
    intro s hs
    have hs0:=ha.trans_le hs.1
    have hsra:s≤r*a:=hs.2.trans_eq hba
    have H1:=mul_le_mul_of_nonneg_right hsra hs0.le
    have H2:=mul_le_mul_of_nonneg_right hs.1 (sq_nonneg d)
    have H3:=mul_le_mul_of_nonneg_right hr1 (mul_nonneg hs0.le (sq_nonneg d))
    dsimp [c]
    rw [div_eq_mul_inv]
    have hd:0<a^2+d^2:=by positivity
    have hd':0<s^2+d^2:=by positivity
    rw [show a*(r*(a^2+d^2))⁻¹*s⁻¹=a/(r*(a^2+d^2)*s) by field_simp [hr.ne',hd.ne',hs0.ne'] <;> ring]
    rw [←one_div (s^2+d^2)]
    apply (div_le_div_iff₀ (by positivity) hd').2
    nlinarith only [mul_le_mul_of_nonneg_left H1 ha.le,H2,H3]
  have H:=intervalIntegral.integral_mono_on hab hi (rampInvKernel_integrable d ha hab) hpt
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb,hba,mul_div_cancel_right₀ r ha.ne'] at H
  have hlog:Real.log r=Δ:=Real.log_exp _
  rw [hlog,←hba] at H
  change (Δ/r)*(a/(a^2+d^2))≤_
  calc
    _ = c*Δ := by
      dsimp [c]
      field_simp [hr.ne',show a^2+d^2≠0 from ne_of_gt (by positivity)] <;> ring
    _ ≤ _ := H

private def rampScalarJ (Δ : ℝ) (j : ℕ) (d : ℝ) : ℝ :=
  (Δ/scaleR Δ)*∑ k ∈ range j, scaleEta Δ (k+1)/(scaleEta Δ (k+1)^2+d^2)

private theorem rampScalarJ_integral {Δ : ℝ} (hΔ:0<Δ) (j:ℕ) (d:ℝ) :
    rampScalarJ Δ j d ≤ ∫ s in scaleEta Δ j..1,(s^2+d^2)⁻¹ := by
  induction j with
  | zero => simp [rampScalarJ,rampEta_zero]
  | succ j ih =>
      unfold rampScalarJ at ih ⊢
      rw [Finset.sum_range_succ,mul_add]
      have hend : (∫ s in scaleEta Δ (j+1)..scaleEta Δ j,(s^2+d^2)⁻¹)+
          (∫ s in scaleEta Δ j..1,(s^2+d^2)⁻¹) =
          ∫ s in scaleEta Δ (j+1)..1,(s^2+d^2)⁻¹ :=
        intervalIntegral.integral_add_adjacent_intervals
          (rampInvKernel_integrable d (rampEta_pos Δ _) (rampEta_mono hΔ j))
          (rampInvKernel_integrable d (rampEta_pos Δ _) (rampEta_le_one hΔ j))
      calc
        _ ≤ (∫ s in scaleEta Δ j..1,(s^2+d^2)⁻¹)+(∫ s in scaleEta Δ (j+1)..scaleEta Δ j,(s^2+d^2)⁻¹) :=
          add_le_add ih (rampScale_step hΔ j d)
        _ = _ := by rw [add_comm,hend]

private theorem rampIntegral_bound {η:ℝ} (hη:0<η) (hη1:η≤1) (d:ℝ) :
    (∫ s in η..1,(s^2+d^2)⁻¹) ≤ Real.pi/(2*max η |d|) := by
  by_cases hd:|d|≤η
  · rw [max_eq_left hd]
    have hi : IntervalIntegrable (fun s:ℝ=>(s^2)⁻¹) volume η 1 := by
      simpa using rampInvKernel_integrable 0 hη hη1
    have hle := intervalIntegral.integral_mono_on hη1
      (rampInvKernel_integrable d hη hη1) hi (fun s hs=>by
        exact inv_anti₀ (sq_pos_of_pos (hη.trans_le hs.1)) (by linarith [sq_nonneg d]))
    have hi0 : (0:ℝ)∉uIcc η 1 := by
      rw [uIcc_of_le hη1]
      exact fun h=>not_le_of_gt hη h.1
    have he : (∫ s in η..1,(s^2)⁻¹)=η⁻¹-1 := by
      have H := integral_zpow (a:=η) (b:=1) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hi0⟩)
      norm_num [zpow_neg] at H
      linarith only [H]
    rw [he] at hle
    apply hle.trans
    have hp' : 1≤Real.pi/2 := Real.one_le_pi_div_two
    calc
      η⁻¹-1≤η⁻¹ := by linarith
      _≤Real.pi/(2*η) := by
        rw [show Real.pi/(2*η)=(Real.pi/2)*η⁻¹ by ring]
        exact le_mul_of_one_le_left (inv_nonneg.mpr hη.le) hp'
  · have hd0 : 0 < |d| := lt_trans hη (lt_of_not_ge hd)
    rw [max_eq_right (le_of_not_ge hd)]
    have he : (∫ s in η..1,(s^2+d^2)⁻¹) = |d|⁻¹ *
        (Real.arctan (1/|d|)-Real.arctan (η/|d|)) := by
      have h := integral_inv_sq_add_sq (a:=η) (b:=1) hd0.ne'
      simpa only [sq_abs,add_comm (d^2)] using h
    rw [he,show Real.pi/(2*|d|) = |d|⁻¹ *(Real.pi/2) by ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd0.le)
    have h0 : 0≤Real.arctan (η/|d|) := Real.arctan_nonneg.mpr (div_nonneg hη.le hd0.le)
    linarith [Real.arctan_lt_pi_div_two (1/|d|)]

/-- Finite true scale sum is bounded by the reciprocal-distance ramp
majorant, with the sharp pi/2 coefficient. -/
theorem scaleJ_le_ramp_sum {n : ℕ} (R : Row n) {Δ:ℝ} (hΔ:0<Δ)
    (j:ℕ) (x:ℝ) :
    scaleJ R Δ j x ≤ (Real.pi/2)*
      ∑ i, rowWeight R i/max (scaleEta Δ j) |x-node R i| := by
  have hscalar (i:Fin n) : rampScalarJ Δ j (x-node R i) ≤
      Real.pi/(2*max (scaleEta Δ j) |x-node R i|) :=
    (rampScalarJ_integral hΔ j _).trans
      (rampIntegral_bound (rampEta_pos Δ j) (rampEta_le_one hΔ j) _)
  have hswap : scaleJ R Δ j x = ∑ i, rowWeight R i*rampScalarJ Δ j (x-node R i) := by
    unfold scaleJ rowGamma rampScalarJ
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hswap,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ rowWeight R i*(Real.pi/(2*max (scaleEta Δ j) |x-node R i|)) :=
      mul_le_mul_of_nonneg_left (hscalar i) (rowWeight_pos R i).le
    _ = _ := by
      field_simp [show max (scaleEta Δ j) |x-node R i|≠0 from
        ne_of_gt ((rampEta_pos Δ j).trans_le (le_max_left _ _))]
      <;> ring

end Erdos1968Tail
