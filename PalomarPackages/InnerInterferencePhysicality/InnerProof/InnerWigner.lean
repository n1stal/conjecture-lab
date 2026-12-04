module

/- Actual Fourier kernels, L¹ phase space, inverse Weyl kernel, normalization,
   strip separation. Source-only pending kernel replay. -/
public import InnerProof.InnerPartialFourier
public import Mathlib.Tactic.Abel

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff FourierTransform ComplexConjugate
namespace InnerInterference

/-- Positive momentum sign; the signed Hermitian sum below is even in momentum,
so it agrees with the negative-sign physical convention of the paper. -/
def W (f g : Wave) (z : Phase) : ℂ :=
  (tau:ℂ)⁻¹ * partialTransform (jointKernel f g) z

theorem W_raw (f g : Wave) (x p : ℝ) :
    W f g (x,p) = (tau:ℂ)⁻¹ *
      ∫ y : ℝ, phaseExp (p*y)*f (x+y/2)*g (x-y/2) := by
  rw [W,partial_raw]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold jointKernel
  ring

theorem W_integrable (f g : Wave) :
    Integrable (W f g) :=
  (partial_integrable (jointKernel_smooth f g) (kernel_compact f g)).const_mul _

theorem W_measurable (f g : Wave) : StronglyMeasurable (W f g) :=
  stronglyMeasurable_const.mul (partial_measurable (jointKernel_smooth f g).continuous)

theorem W_bounded (f g : Wave) : ∃ C : ℝ, ∀ z : Phase, ‖W f g z‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := partial_decay (jointKernel_smooth f g) (kernel_compact f g)
  refine ⟨tau⁻¹*B,?_⟩
  intro z
  have hb : ‖partialTransform (jointKernel f g) z‖ ≤ B := by
    apply (h z).trans
    apply (div_le_iff₀ (by positivity : (0:ℝ)<1+z.2^2)).2
    nlinarith [mul_nonneg hB (sq_nonneg z.2)]
  rw [W,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tau_pos.le]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.2 tau_pos.le)

/-- Each actual momentum fibre has ordinary inverse Fourier representation. -/
theorem W_fourier_fibre (f g : Wave) (x p : ℝ) :
    W f g (x,p) = (tau:ℂ)⁻¹ *
      (𝓕⁻ (fun y : ℝ => jointKernel f g (x,y))) (p/tau) := rfl

theorem W_fibre_integrable (f g : Wave) (x : ℝ) :
    Integrable (fun p : ℝ => W f g (x,p)) :=
  (partial_fibre_integrable (jointKernel_smooth f g) (kernel_compact f g) x).const_mul _

theorem integral_div_tau (f : ℝ → ℂ) :
    (∫ p : ℝ, f (p/tau)) = (tau:ℂ) * ∫ y : ℝ, f y := by
  rw [Measure.integral_comp_div,abs_of_nonneg tau_pos.le,RCLike.real_smul_eq_coe_mul]
  rfl

theorem inverseW (f g : Wave) (u v : ℝ) :
    (∫ p : ℝ, phaseExp (-(p*(u-v))) * W f g ((u+v)/2,p)) = f u*g v := by
  let K : ℝ → ℂ := fun y => jointKernel f g ((u+v)/2,y)
  let a : ℝ := u-v
  let H : ℝ → ℂ := fun q => phaseExp (-(tau*q*a)) * (𝓕⁻ K) q
  have ht : (tau:ℂ) ≠ 0 := by exact_mod_cast tau_pos.ne'
  calc
    _ = (tau:ℂ)⁻¹ * ∫ p : ℝ, H (p/tau) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      rw [W_fourier_fibre]
      unfold H a K
      have he : tau*(p/tau)*(u-v)=p*(u-v) := by
        field_simp [tau_pos.ne']
      rw [he]
      ring
    _ = ∫ q : ℝ, H q := by
      rw [integral_div_tau,← mul_assoc,inv_mul_cancel₀ ht,one_mul]
    _ = (𝓕 (𝓕⁻ K)) a := by rw [fourier_minus]
    _ = _ := by
      have he : 𝓕 (𝓕⁻ K)=K :=
        fibre_inverse_eq (jointKernel_smooth f g) (kernel_compact f g) ((u+v)/2)
      rw [he]
      unfold K a jointKernel
      congr 1 <;> congr 1 <;> ring

theorem W_fibre_mass (f g : Wave) (x : ℝ) :
    (∫ p : ℝ, W f g (x,p)) = f x*g x := by
  simpa using inverseW f g x x

theorem W_mass (i j : Fin 3) :
    (∫ z : Phase, W (wave i) (wave j) z) = if i=j then 1 else 0 := by
  rw [Measure.volume_eq_prod,integral_prod]
  · simp_rw [W_fibre_mass]
    exact wave_orthogonal i j
  · rw [← Measure.volume_eq_prod]
    exact W_integrable _ _

/-- Momentum reflection simply interchanges the two arguments. -/
theorem W_reflect (f g : Wave) (x p : ℝ) :
    W f g (x,-p)=W g f (x,p) := by
  rw [W_raw,W_raw]
  congr 1
  let H : ℝ → ℂ := fun y => phaseExp (p*y)*g (x+y/2)*f (x-y/2)
  calc
    _ = ∫ y : ℝ, H ((-1:ℝ)*y+0) := by
      apply integral_congr_ae
      filter_upwards with y
      unfold H
      have h1 : p*((-1:ℝ)*y+0)=(-p)*y := by ring
      rw [h1]
      have h2 : x+((-1:ℝ)*y+0)/2=x-y/2 := by ring
      have h3 : x-((-1:ℝ)*y+0)/2=x+y/2 := by ring
      rw [h2,h3]
      ring
    _ = ∫ y : ℝ, H y := by rw [integral_affine]; norm_num
    _ = _ := rfl

theorem W_conj (i j : Fin 3) (x p : ℝ) :
    star (W (wave i) (wave j) (x,p))=W (wave j) (wave i) (x,p) := by
  calc
    _ = W (wave i) (wave j) (x,-p) := by
      rw [W_raw,W_raw]
      change starRingEnd ℂ _ = _
      simp only [map_mul,map_inv₀,Complex.conj_ofReal]
      rw [← integral_conj]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      change star (phaseExp (p*y)*(wave i) (x+y/2)*(wave j) (x-y/2)) = _
      simp only [star_mul,wave_real,phaseExp_star]
      have he : -(p*y)=(-p)*y := by ring
      rw [he]
      ring
    _ = _ := W_reflect (wave i) (wave j) x p

theorem W_strip (i j : Fin 3) (z : Phase)
    (h : W (wave i) (wave j) z ≠ 0) :
    |z.1-(center i+center j)/2| < 1 := by
  by_contra! hb
  apply h
  rcases z with ⟨x,p⟩
  rw [W_raw]
  have hz : ∀ y : ℝ,
      phaseExp (p*y)*(wave i) (x+y/2)*(wave j) (x-y/2)=0 := by
    intro y
    by_contra hne
    have hi : |x+y/2-center i| < 1 := by
      by_contra! hi
      exact hne (by rw [wave_zero i hi,mul_zero,zero_mul])
    have hj : |x-y/2-center j| < 1 := by
      by_contra! hj
      exact hne (by rw [wave_zero j hj,mul_zero])
    rcases abs_lt.mp hi with ⟨hi0,hi1⟩
    rcases abs_lt.mp hj with ⟨hj0,hj1⟩
    have hh : |x-(center i+center j)/2| < 1 :=
      abs_lt.mpr ⟨by linarith,by linarith⟩
    exact not_lt_of_ge hb hh
  simp [hz]

theorem W_disjoint (i j k l : Fin 3) (z : Phase)
    (h : ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    W (wave i) (wave j) z * W (wave k) (wave l) z = 0 := by
  by_contra hn
  have h1 := W_strip i j z (fun hz => hn (by rw [hz,zero_mul]))
  have h2 := W_strip k l z (fun hz => hn (by rw [hz,mul_zero]))
  have h3 := abs_sub_le ((center i+center j)/2) z.1 ((center k+center l)/2)
  rw [abs_sub_comm ((center i+center j)/2) z.1] at h3
  linarith [center_pair_sep i j k l h]

end InnerInterference
