module
public import NormingOrthogonal
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

namespace ErdosDiscreteNorm

theorem fejerAmp_nonneg (L : ℕ) (t : ℝ) : 0 ≤ fejerAmp L t := by
  unfold fejerAmp
  positivity

theorem fejerAmp_le_one {L : ℕ} (hL : 0<L) (t : ℝ) :
    fejerAmp L t ≤ 1 := by
  have hs : ‖∑ a ∈ Finset.range L, wave (a:ℤ) t‖ ≤ (L:ℝ) := calc
    _ ≤ ∑ a ∈ Finset.range L, ‖wave (a:ℤ) t‖ := norm_sum_le _ _
    _ = _ := by simp [norm_wave]
  unfold fejerAmp
  apply (div_le_one (by positivity)).2
  exact pow_le_pow_left₀ (norm_nonneg _) hs 2

/-- Away from a multiple of 2π the normalized Fejér amplitude
decays quadratically, from the ordinary finite geometric sum. -/
theorem fejerAmp_le_inv {L : ℕ} (hL : 0<L) (t : ℝ)
    (hδ : 0 < |Real.sin (t/2)|) :
    fejerAmp L t ≤ (((L:ℝ)*|Real.sin (t/2)|)^2)⁻¹ := by
  let z := wave 1 t
  have hz : ‖z‖ = 1 := norm_wave _ _
  have hchord : ‖z-1‖ = 2*|Real.sin (t/2)| := by
    have h := Complex.norm_exp_I_mul_ofReal_sub_one t
    simpa [z,wave,mul_comm Complex.I,Real.norm_eq_abs,abs_mul] using h
  have hzne : z ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hchord
    linarith
  have hsum : ‖∑ a ∈ Finset.range L, wave (a:ℤ) t‖ ≤ 1/|Real.sin (t/2)| := calc
    _ = ‖(z^L-1)/(z-1)‖ := by
      simp_rw [wave_nat_power]
      change ‖∑ a ∈ Finset.range L, z^a‖=_
      rw [geom_sum_eq hzne]
    _ = ‖z^L-1‖/‖z-1‖ := norm_div _ _
    _ ≤ 2/(2*|Real.sin (t/2)|) := by
      rw [hchord]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ‖z^L‖+‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow,hz]; norm_num
    _ = 1/|Real.sin (t/2)| := by field_simp
  have hL' : (L:ℝ) ≠ 0 := by positivity
  have hδ' : |Real.sin (t/2)| ≠ 0 := hδ.ne'
  unfold fejerAmp
  calc
    _ ≤ (1/|Real.sin (t/2)|)^2/(L:ℝ)^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (by positivity)
    _ = _ := by field_simp [hL',hδ']

private theorem fejer_norm_square (L : ℕ) (t : ℝ) :
    ((‖∑ a ∈ Finset.range L, wave (a:ℤ) t‖^2:ℝ):ℂ) =
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, wave ((a:ℤ)-(b:ℤ)) t := by
  let S : ℂ := ∑ a ∈ Finset.range L, wave (a:ℤ) t
  have hnorm : ((‖S‖^2:ℝ):ℂ) = S * star S := by
    rw [Complex.star_def]
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' S).symm
  change ((‖S‖^2:ℝ):ℂ)=_
  rw [hnorm]
  unfold S
  rw [star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [wave_sub, wave_neg]

/-- The exact normalized double Fourier expansion, including diagonal terms. -/
theorem fejerAmp_eq_sum (L : ℕ) (t : ℝ) :
    (fejerAmp L t:ℂ) =
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
        termWeight L * wave ((a:ℤ)-(b:ℤ)) t := by
  unfold fejerAmp
  rw [Complex.ofReal_div,fejer_norm_square,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [← Finset.mul_sum]
  unfold termWeight
  ring

theorem packet_eq_sum {L : ℕ} (_hL : 0<L) (t : ℝ) :
    packet L t =
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
        termWeight L * wave (offset L a b:ℤ) t := by
  unfold packet
  rw [fejerAmp_eq_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hab : b ≤ 2*L+a := by
    have := Finset.mem_range.mp hb
    omega
  have he : (offset L a b:ℤ) = ((2*L:ℕ):ℤ)+((a:ℤ)-(b:ℤ)) := by
    unfold offset
    push_cast [Nat.cast_sub hab]
    ring
  rw [he,wave_add]
  ring

private theorem fejerAmp_grid_average_of {L M : ℕ}
    (hL : 0<L) (hLM : L≤M) (angles : Fin M → ℝ)
    (havg : ∀ h : ℤ, |h| < (M:ℤ) →
      (∑ a : Fin M, wave h (angles a)) = if h=0 then (M:ℂ) else 0) :
    (∑ a : Fin M, fejerAmp L (angles a))/(M:ℝ) = 1/(L:ℝ) := by
  have hM : 0<M := lt_of_lt_of_le hL hLM
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hM' : (M:ℝ) ≠ 0 := by positivity
  have hLr : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hsum : (∑ a : Fin M, (fejerAmp L (angles a):ℂ)) = (M:ℂ)/(L:ℂ) := calc
    _ = ∑ a : Fin M, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          termWeight L * wave ((i:ℤ)-(j:ℤ)) (angles a) := by
      simp_rw [fejerAmp_eq_sum]
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, ∑ a : Fin M,
          termWeight L * wave ((i:ℤ)-(j:ℤ)) (angles a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          if i=j then termWeight L*(M:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hfreq : |(i:ℤ)-(j:ℤ)| < (M:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
      rw [← Finset.mul_sum,havg _ hfreq]
      by_cases hij : i=j
      · simp [hij]
      · have hne : (i:ℤ)-(j:ℤ) ≠ 0 := by omega
        simp [hij,hne]
    _ = ∑ _i ∈ Finset.range L, termWeight L*(M:ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_ite_eq]
      simp [hi]
    _ = (M:ℂ)/(L:ℂ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,termWeight]
      field_simp [hL']
  have hsreal : (∑ a : Fin M, fejerAmp L (angles a)) = (M:ℝ)/(L:ℝ) := by
    exact_mod_cast hsum
  rw [hsreal]
  field_simp [hM',hLr]

/-- Average over every shifted minus-grid: the normalization is 1/L
exactly whenever the angular grid has at least L points. -/
theorem fejerAmp_grid_average {L M : ℕ} (hL : 0<L) (hLM : L≤M) (θ : ℝ) :
    (∑ a : Fin M, fejerAmp L (θ-gridAngle M a))/(M:ℝ) = 1/(L:ℝ) := by
  apply fejerAmp_grid_average_of hL hLM
  intro h hh
  exact gridWave_sum_sub M (lt_of_lt_of_le hL hLM) h hh θ

theorem fejerAmp_grid_average_add {L M : ℕ} (hL : 0<L) (hLM : L≤M) (θ : ℝ) :
    (∑ a : Fin M, fejerAmp L (θ+gridAngle M a))/(M:ℝ) = 1/(L:ℝ) := by
  apply fejerAmp_grid_average_of hL hLM
  intro h hh
  exact gridWave_sum_add M (lt_of_lt_of_le hL hLM) h hh θ

end ErdosDiscreteNorm
