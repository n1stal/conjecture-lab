module
public import NormingDyadic
public import NormingFourier

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Finset
open scoped BigOperators ComplexConjugate

/-- Elementary multiple-angle estimate, used to avoid choosing a
representative of a circle point in a principal period. -/
theorem abs_sin_nat_mul (k : ℕ) (x : ℝ) :
    |Real.sin ((k:ℝ)*x)| ≤ (k:ℝ)* |Real.sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _ ≤ |Real.sin ((k:ℝ)*x)*Real.cos x| +
            |Real.cos ((k:ℝ)*x)*Real.sin x| := abs_add_le _ _
      _ = |Real.sin ((k:ℝ)*x)| * |Real.cos x| +
            |Real.cos ((k:ℝ)*x)| * |Real.sin x| := by rw [abs_mul,abs_mul]
      _ ≤ |Real.sin ((k:ℝ)*x)| *1 + 1* |Real.sin x| :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ ((k:ℝ)+1)* |Real.sin x| := by simpa [add_mul] using add_le_add_right ih |Real.sin x|

theorem termWeight_eq_real (L : ℕ) :
    termWeight L = ((((L:ℝ)^2)⁻¹:ℝ):ℂ) := by
  unfold termWeight
  push_cast
  rfl

theorem packet_norm_eq (L : ℕ) (t : ℝ) : ‖packet L t‖ = fejerAmp L t := by
  unfold packet
  rw [norm_mul,norm_wave,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (fejerAmp_nonneg L t)]

theorem packet_im_eq (L : ℕ) (t : ℝ) :
    (packet L t).im = Real.sin (2*(L:ℝ)*t)*fejerAmp L t := by
  unfold packet
  rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    wave_im]
  push_cast; ring

theorem packet_im_small {L : ℕ} (hL : 0<L) (t : ℝ) :
    |(packet L t).im| ≤ 4*(L:ℝ)* |Real.sin (t/2)| := by
  rw [packet_im_eq,abs_mul,abs_of_nonneg (fejerAmp_nonneg L t)]
  calc
    _ ≤ |Real.sin (2*(L:ℝ)*t)| *1 :=
      mul_le_mul_of_nonneg_left (fejerAmp_le_one hL t) (abs_nonneg _)
    _ = |Real.sin (2*(L:ℝ)*t)| := mul_one _
    _ ≤ 4*(L:ℝ)* |Real.sin (t/2)| := by
      have h := abs_sin_nat_mul (4*L) (t/2)
      push_cast at h
      have he : (4*(L:ℝ))*(t/2)=2*(L:ℝ)*t := by ring
      rw [he] at h
      exact h

theorem packet_im_large {L : ℕ} (hL : 0<L) (t : ℝ)
    (hδ : 0< |Real.sin (t/2)|) :
    |(packet L t).im| ≤ (((L:ℝ)* |Real.sin (t/2)|)^2)⁻¹ := by
  rw [packet_im_eq,abs_mul,abs_of_nonneg (fejerAmp_nonneg L t)]
  calc
    _ ≤ 1*fejerAmp L t :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (fejerAmp_nonneg L t)
    _ = fejerAmp L t := one_mul _
    _ ≤ _ := fejerAmp_le_inv hL t hδ

theorem packet_sum_im_bound (r J : ℕ) (t : ℝ) :
    |(∑ s ∈ Finset.range J, packet (scale r s) t).im| ≤ 10 := by
  rw [Complex.im_sum]
  calc
    _ ≤ ∑ s ∈ Finset.range J, |(packet (scale r s) t).im| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ 10 := dyadic_two_bounds_sum r J |Real.sin (t/2)| (abs_nonneg _) _
      (fun s => packet_im_small (scale_pos r s) t)
      (fun s hδ => packet_im_large (scale_pos r s) t hδ)

private theorem weightedSum_re (D r : ℕ) (f : ℕ → ℂ) :
    weightedSum D r (fun j => ((f j).re:ℂ)) = ((weightedSum D r f).re:ℂ) := by
  apply Complex.ext
  · simp only [weightedSum,Complex.re_sum,Complex.mul_re,termWeight_eq_real,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · simp only [weightedSum,Complex.im_sum,Complex.mul_im,termWeight_eq_real,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,Finset.sum_const_zero]

theorem highKernel_circle_eq (D r : ℕ) (t : ℝ) :
    highKernel .circle D r t = wave (D:ℤ) t *
      (∑ s ∈ Finset.range (bandCount D r), packet (scale r s) t) := by
  rw [Finset.mul_sum]
  unfold highKernel weightedSum
  apply Finset.sum_congr rfl
  intro s _hs
  rw [packet_eq_sum (scale_pos r s) t]
  simp only [Finset.mul_sum,mode,Nat.cast_add,wave_add]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  ring

theorem lowKernel_circle_eq (D r : ℕ) (t : ℝ) :
    lowKernel .circle D r t = wave (D:ℤ) t *
      star (∑ s ∈ Finset.range (bandCount D r), packet (scale r s) t) := by
  rw [star_sum,Finset.mul_sum]
  unfold lowKernel weightedSum
  apply Finset.sum_congr rfl
  intro s hs
  rw [packet_eq_sum (scale_pos r s) t]
  simp only [star_sum,star_mul,Finset.mul_sum,mode]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hoff := band_frequency_bounds (r:=r) (D:=D) (Finset.mem_range.1 hs)
    (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  rw [Nat.cast_sub hoff.2.1.le,sub_eq_add_neg,wave_add,wave_neg]
  have hw : star (termWeight (scale r s)) = termWeight (scale r s) := by
    rw [termWeight_eq_real]
    exact Complex.conj_ofReal _
  rw [hw]
  ring

theorem highKernel_interval_eq (D r : ℕ) (t : ℝ) :
    highKernel .interval D r t = ((highKernel .circle D r t).re:ℂ) := by
  unfold highKernel
  rw [← weightedSum_re]
  congr 1
  funext j
  simp only [mode,wave_re,Int.cast_natCast]

theorem lowKernel_interval_eq (D r : ℕ) (t : ℝ) :
    lowKernel .interval D r t = ((lowKernel .circle D r t).re:ℂ) := by
  unfold lowKernel
  rw [← weightedSum_re]
  congr 1
  funext j
  simp only [mode,wave_re,Int.cast_natCast]

theorem edgeKernel_interval_eq (D r : ℕ) (t : ℝ) :
    edgeKernel .interval D r t = ((edgeKernel .circle D r t).re:ℂ) := by
  simp only [edgeKernel,highKernel_interval_eq,lowKernel_interval_eq,
    Complex.sub_re,Complex.ofReal_sub]

private theorem norm_star_sub_self (z : ℂ) : ‖star z-z‖ = 2* |z.im| := by
  have he : star z-z = ((-(2*z.im):ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · change (conj z-z).re = _
      simp [Complex.mul_re]
    · change (conj z-z).im = _
      simp [Complex.mul_im]; ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

theorem edgeKernel_norm_le (g : ModeKind) (D r : ℕ) (t : ℝ) :
    ‖edgeKernel g D r t‖ ≤ 20 := by
  have hc : ‖edgeKernel .circle D r t‖ ≤ 20 := by
    rw [edgeKernel,lowKernel_circle_eq,highKernel_circle_eq,← mul_sub,norm_mul,
      norm_wave,one_mul,norm_star_sub_self]
    have h := packet_sum_im_bound r (bandCount D r) t
    linarith
  cases g with
  | circle => exact hc
  | interval =>
    rw [edgeKernel_interval_eq,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hc

theorem highKernel_norm_le_amp (g : ModeKind) (D r : ℕ) (t : ℝ) :
    ‖highKernel g D r t‖ ≤ ∑ s ∈ Finset.range (bandCount D r),
      fejerAmp (scale r s) t := by
  have hc : ‖highKernel .circle D r t‖ ≤
      ∑ s ∈ Finset.range (bandCount D r), fejerAmp (scale r s) t := by
    rw [highKernel_circle_eq,norm_mul,norm_wave,one_mul]
    calc
      _ ≤ ∑ s ∈ Finset.range (bandCount D r), ‖packet (scale r s) t‖ :=
        norm_sum_le _ _
      _ = _ := by simp only [packet_norm_eq]
  cases g with
  | circle => exact hc
  | interval =>
    rw [highKernel_interval_eq,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hc

theorem lowKernel_norm_le_amp (g : ModeKind) (D r : ℕ) (t : ℝ) :
    ‖lowKernel g D r t‖ ≤ ∑ s ∈ Finset.range (bandCount D r),
      fejerAmp (scale r s) t := by
  have hc : ‖lowKernel .circle D r t‖ ≤
      ∑ s ∈ Finset.range (bandCount D r), fejerAmp (scale r s) t := by
    rw [lowKernel_circle_eq,norm_mul,norm_wave,one_mul]
    rw [Complex.star_def,Complex.norm_conj]
    calc
      _ ≤ ∑ s ∈ Finset.range (bandCount D r), ‖packet (scale r s) t‖ :=
        norm_sum_le _ _
      _ = _ := by simp only [packet_norm_eq]
  cases g with
  | circle => exact hc
  | interval =>
    rw [lowKernel_interval_eq,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hc

/-- Shifted average for either low or high kernel, using only the
finite uniformly spaced auxiliary grid. -/
theorem kernel_grid_average {D r M : ℕ}
    (hM : 0<M) (hDM : D≤M) (f : ℝ → ℂ)
    (hf : ∀ t, ‖f t‖ ≤ ∑ s ∈ Finset.range (bandCount D r), fejerAmp (scale r s) t)
    (θ : ℝ) (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) :
    (∑ a : Fin M, ‖f (θ+sgn*gridAngle M a)‖)/(M:ℝ) ≤
      2/((r+1:ℕ):ℝ) := by
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  calc
    _ ≤ (∑ a : Fin M, ∑ s ∈ Finset.range (bandCount D r),
      fejerAmp (scale r s) (θ+sgn*gridAngle M a))/(M:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hf _)) hMp.le
    _ = ∑ s ∈ Finset.range (bandCount D r),
      (∑ a : Fin M, fejerAmp (scale r s) (θ+sgn*gridAngle M a))/(M:ℝ) := by
      rw [Finset.sum_comm,Finset.sum_div]
    _ = ∑ s ∈ Finset.range (bandCount D r), (1:ℝ)/(scale r s:ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hL : scale r s≤M := by
        have hh := bandCount_before (Finset.mem_range.1 hs)
        omega
      rcases hsgn with h | h
      · subst sgn
        simpa using fejerAmp_grid_average_add (scale_pos r s) hL θ
      · subst sgn
        simpa [sub_eq_add_neg] using fejerAmp_grid_average (scale_pos r s) hL θ
    _ ≤ _ := sum_inv_scale_le _ _

theorem highKernel_grid_average (g : ModeKind) {D r M : ℕ}
    (hM : 0<M) (hDM : D≤M) (θ : ℝ) (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) :
    (∑ a : Fin M, ‖highKernel g D r (θ+sgn*gridAngle M a)‖)/(M:ℝ) ≤
      2/((r+1:ℕ):ℝ) :=
  kernel_grid_average hM hDM _ (highKernel_norm_le_amp g D r) θ sgn hsgn

theorem lowKernel_grid_average (g : ModeKind) {D r M : ℕ}
    (hM : 0<M) (hDM : D≤M) (θ : ℝ) (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) :
    (∑ a : Fin M, ‖lowKernel g D r (θ+sgn*gridAngle M a)‖)/(M:ℝ) ≤
      2/((r+1:ℕ):ℝ) :=
  kernel_grid_average hM hDM _ (lowKernel_norm_le_amp g D r) θ sgn hsgn

end ErdosDiscreteNorm
