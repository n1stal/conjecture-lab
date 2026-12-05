module
public import NormingBase
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

namespace ErdosDiscreteNorm

@[simp] theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

theorem wave_add (k l : ℤ) (t : ℝ) :
    wave (k+l) t = wave k t * wave l t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem wave_neg (k : ℤ) (t : ℝ) :
    wave (-k) t = star (wave k t) := by
  unfold wave
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [Int.cast_neg, neg_mul, Complex.ofReal_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem wave_sub (k l : ℤ) (t : ℝ) :
    wave (k-l) t = wave k t * wave (-l) t := by
  rw [sub_eq_add_neg, wave_add]

theorem norm_wave (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_re (k : ℤ) (t : ℝ) :
    (wave k t).re = Real.cos ((k:ℝ)*t) :=
  Complex.exp_ofReal_mul_I_re _

theorem wave_im (k : ℤ) (t : ℝ) :
    (wave k t).im = Real.sin ((k:ℝ)*t) :=
  Complex.exp_ofReal_mul_I_im _

theorem wave_add_angle (k : ℤ) (t u : ℝ) :
    wave k (t+u) = wave k t * wave k u := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem wave_neg_angle (k : ℤ) (t : ℝ) :
    wave k (-t) = wave (-k) t := by
  unfold wave
  congr 1
  push_cast; ring

theorem wave_sub_angle (k : ℤ) (t u : ℝ) :
    wave k (t-u) = wave k t * wave (-k) u := by
  rw [sub_eq_add_neg, wave_add_angle, wave_neg_angle]

theorem wave_nat_power (n : ℕ) (t : ℝ) :
    wave (n:ℤ) t = wave 1 t ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem wave_nat_mul_angle (k : ℤ) (n : ℕ) (t : ℝ) :
    wave k ((n:ℝ)*t) = wave k t ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem cos_eq_wave (k : ℤ) (t : ℝ) :
    (Real.cos ((k:ℝ)*t):ℂ) = (wave k t + wave (-k) t)/2 := by
  rw [wave_neg, Complex.star_def, Complex.add_conj, wave_re]
  push_cast; ring

theorem mode_interval_wave (k : ℕ) (t : ℝ) :
    mode .interval k t = (wave (k:ℤ) t + wave (-(k:ℤ)) t)/2 := by
  simpa only [mode, Int.cast_natCast] using cos_eq_wave (k:ℤ) t

end ErdosDiscreteNorm
