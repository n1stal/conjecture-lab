module
public import NormingWave
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace ErdosDiscreteNorm

private theorem wave_root_pow (M : ℕ) (hM : 0 < M) (h : ℤ) :
    wave h (2*Real.pi/(M:ℝ)) ^ M = 1 := by
  rw [← wave_nat_mul_angle]
  have hM' : (M:ℝ) ≠ 0 := by positivity
  have ha : (M:ℝ)*(2*Real.pi/(M:ℝ)) = 2*Real.pi := by field_simp
  rw [ha]
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I h using 1
  push_cast
  ring

private theorem wave_root_ne_one (M : ℕ) (hM : 0 < M) (h : ℤ)
    (hh : |h| < (M:ℤ)) (hn : h ≠ 0) :
    wave h (2*Real.pi/(M:ℝ)) ≠ 1 := by
  intro he
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp he
  have hzR : (h:ℝ)*(2*Real.pi/(M:ℝ)) = (z:ℝ)*(2*Real.pi) := by
    have hi := congrArg Complex.im hz
    simpa [Complex.mul_im, Complex.mul_re] using hi
  have hMR : (M:ℝ) ≠ 0 := by positivity
  have hr : (h:ℝ)*(2*Real.pi) = ((z:ℝ)*(M:ℝ))*(2*Real.pi) := calc
    _ = ((h:ℝ)*(2*Real.pi/(M:ℝ)))*(M:ℝ) := by field_simp
    _ = _ := by rw [hzR]; ring
  have heq : (h:ℝ) = (z:ℝ)*(M:ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' hr
  have heq' : h = z*(M:ℤ) := by exact_mod_cast heq
  have hzn : z ≠ 0 := by intro hz0; rw [hz0,zero_mul] at heq'; exact hn heq'
  have hz1 : 1 ≤ |z| := by
    by_cases hz0 : 0 ≤ z
    · rw [abs_of_nonneg hz0]; omega
    · rw [abs_of_neg (lt_of_not_ge hz0)]; omega
  have hm0 : 0 ≤ (M:ℤ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hz1 hm0
  rw [one_mul] at hm
  rw [heq',abs_mul,abs_of_nonneg hm0] at hh
  exact (not_lt_of_ge hm) hh

/-- Finite geometric-sum orthogonality on the unshifted auxiliary grid. -/
theorem gridWave_sum (M : ℕ) (hM : 0 < M) (h : ℤ) (hh : |h| < (M:ℤ)) :
    (∑ a : Fin M, wave h (gridAngle M a)) = if h=0 then (M:ℂ) else 0 := by
  classical
  by_cases hz : h=0
  · subst h; simp
  · rw [ite_eq_right hz]
    let z := wave h (2*Real.pi/(M:ℝ))
    have hz1 : z ≠ 1 := wave_root_ne_one M hM h hh hz
    have hzM : z^M=1 := wave_root_pow M hM h
    calc
      (∑ a : Fin M, wave h (gridAngle M a)) = ∑ a : Fin M, z^a.val := by
        apply Finset.sum_congr rfl
        intro a _
        have he : gridAngle M a = (a.val:ℝ)*(2*Real.pi/(M:ℝ)) := by
          unfold gridAngle
          ring
        rw [he,wave_nat_mul_angle]
      _ = ∑ a ∈ Finset.range M, z^a := by rw [Fin.sum_univ_eq_sum_range]
      _ = (z^M-1)/(z-1) := geom_sum_eq hz1 M
      _ = 0 := by rw [hzM]; simp

theorem gridWave_sum_add (M : ℕ) (hM : 0 < M) (h : ℤ)
    (hh : |h| < (M:ℤ)) (θ : ℝ) :
    (∑ a : Fin M, wave h (θ+gridAngle M a)) = if h=0 then (M:ℂ) else 0 := by
  simp_rw [wave_add_angle, ← Finset.mul_sum]
  rw [gridWave_sum M hM h hh]
  by_cases hz : h=0
  · simp [hz]
  · simp [hz]

theorem gridWave_sum_sub (M : ℕ) (hM : 0 < M) (h : ℤ)
    (hh : |h| < (M:ℤ)) (θ : ℝ) :
    (∑ a : Fin M, wave h (θ-gridAngle M a)) = if h=0 then (M:ℂ) else 0 := by
  simp_rw [wave_sub_angle, ← Finset.mul_sum]
  rw [gridWave_sum M hM (-h) (by simpa only [abs_neg] using hh)]
  by_cases hz : h=0
  · simp [hz]
  · simp [hz]

theorem gridWave_average (M : ℕ) (hM : 0 < M) (h : ℤ)
    (hh : |h| < (M:ℤ)) (θ : ℝ) :
    (M:ℂ)⁻¹ * (∑ a : Fin M, wave h (θ-gridAngle M a)) = if h=0 then 1 else 0 := by
  rw [gridWave_sum_sub M hM h hh θ]
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hz : h=0 <;> simp [hz,hM']

theorem gridWave_average_add (M : ℕ) (hM : 0 < M) (h : ℤ)
    (hh : |h| < (M:ℤ)) (θ : ℝ) :
    (M:ℂ)⁻¹ * (∑ a : Fin M, wave h (θ+gridAngle M a)) = if h=0 then 1 else 0 := by
  rw [gridWave_sum_add M hM h hh θ]
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hz : h=0 <;> simp [hz,hM']

theorem gridCos_sum (M : ℕ) (hM : 0 < M) (h : ℤ) (hh : |h| < (M:ℤ)) :
    (∑ a : Fin M, (Real.cos ((h:ℝ)*gridAngle M a):ℂ)) =
      if h=0 then (M:ℂ) else 0 := by
  simp_rw [cos_eq_wave,← Finset.sum_div,Finset.sum_add_distrib]
  rw [gridWave_sum M hM h hh,
    gridWave_sum M hM (-h) (by simpa only [abs_neg] using hh)]
  by_cases hz : h=0
  · simp only [hz, neg_zero, ite_true]
    ring
  · simp [hz]

theorem mode_interval_prod (k l : ℕ) (t : ℝ) :
    mode .interval k t * mode .interval l t =
      ((Real.cos ((((k:ℤ)+(l:ℤ)):ℝ)*t):ℂ) +
        (Real.cos ((((k:ℤ)-(l:ℤ)):ℝ)*t):ℂ))/2 := by
  have he : Real.cos ((k:ℝ)*t)*Real.cos ((l:ℝ)*t) =
      (Real.cos ((((k:ℤ)+(l:ℤ)):ℝ)*t) +
        Real.cos ((((k:ℤ)-(l:ℤ)):ℝ)*t))/2 := by
    push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  change ((Real.cos ((k:ℝ)*t):ℝ):ℂ)*((Real.cos ((l:ℝ)*t):ℝ):ℂ)=_
  exact_mod_cast he

/-- Product-to-sum for two angles in a fixed cosine mode. -/
theorem mode_interval_two_angles (k : ℕ) (θ t : ℝ) :
    mode .interval k θ * (2:ℂ) * mode .interval k t =
      mode .interval k (θ-t) + mode .interval k (θ+t) := by
  have h : Real.cos ((k:ℝ)*θ)*2*Real.cos ((k:ℝ)*t) =
      Real.cos ((k:ℝ)*(θ-t)) + Real.cos ((k:ℝ)*(θ+t)) := by
    rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
    ring
  simp only [mode]
  exact_mod_cast h

/-- Genuine discrete coefficient extraction for the Fourier/cosine basis.
The zero cosine mode has exceptional normalization exactly as in Base. -/
theorem coefficient_mode_orthogonal (g : ModeKind) (M k l : ℕ)
    (hM : 0 < M) (hk : 2*k<M) (hl : 2*l<M) :
    coefficient g M k (fun a => mode g l (gridAngle M a)) =
      if k=l then 1 else 0 := by
  classical
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  cases g with
  | circle =>
    have hh : |-(k:ℤ)+(l:ℤ)| < (M:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
    calc
      _ = (M:ℂ)⁻¹ * ∑ a : Fin M, wave (-(k:ℤ)+(l:ℤ)) (gridAngle M a) := by
        rw [coefficient, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [coefKernel,mode,mul_assoc,wave_add]
      _ = if k=l then 1 else 0 := by
        rw [gridWave_sum M hM _ hh]
        by_cases hkl : k=l
        · subst l; simp [hM']
        · have hn : -(k:ℤ)+(l:ℤ) ≠ 0 := by omega
          simp [hkl,hn]
  | interval =>
    have hp : |(k:ℤ)+(l:ℤ)| < (M:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
    have hm : |(k:ℤ)-(l:ℤ)| < (M:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
    let c : ℂ := (if k=0 then (1:ℂ) else 2)/(M:ℂ)
    have hprod : coefficient .interval M k (fun a => mode .interval l (gridAngle M a)) =
        c * ∑ a : Fin M, mode .interval k (gridAngle M a) *
          mode .interval l (gridAngle M a) := by
      rw [coefficient,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [coefKernel,c,mul_assoc]
    rw [hprod]
    simp_rw [mode_interval_prod,← Finset.sum_div,Finset.sum_add_distrib]
    have hpSum := gridCos_sum M hM _ hp
    have hmSum := gridCos_sum M hM _ hm
    simp only [Int.cast_add] at hpSum
    simp only [Int.cast_sub] at hmSum
    rw [hpSum,hmSum]
    by_cases hkl : k=l
    · subst l
      by_cases hk0 : k=0
      · subst k
        simp only [c,ite_true,Nat.cast_zero,zero_add,sub_self]
        field_simp; ring
      · have hn : (k:ℤ)+(k:ℤ) ≠ 0 := by omega
        simp only [c,ite_eq_right hk0,ite_eq_right hn,sub_self,ite_true,zero_add]
        field_simp
    · have hpn : (k:ℤ)+(l:ℤ) ≠ 0 := by omega
      have hmn : (k:ℤ)-(l:ℤ) ≠ 0 := by omega
      simp [hkl,hpn,hmn]

end ErdosDiscreteNorm
