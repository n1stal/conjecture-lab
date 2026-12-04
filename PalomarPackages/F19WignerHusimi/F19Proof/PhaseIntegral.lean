module
public import F19Proof.PhysicalTranslation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Set
open scoped BigOperators ENNReal ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def rot (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)

theorem rot_norm (t:ℝ):‖rot t‖=1:=by
  simp [rot,Complex.norm_exp,Complex.mul_re]
theorem rot_add (a b:ℝ):rot (a+b)=rot a*rot b:=by
  simp [rot,add_mul,Complex.exp_add]
theorem rot_re (t:ℝ):(rot t).re=Real.cos t:=Complex.exp_ofReal_mul_I_re t
theorem rot_continuous : Continuous rot:=by unfold rot; fun_prop

theorem abs_re_rot (z:ℂ)(t:ℝ):|(rot t*z).re|=‖z‖*|Real.cos (t+Complex.arg z)|:=by
  have h:rot t*z=(‖z‖:ℂ)*rot (t+Complex.arg z):=by
    rw [rot_add,←mul_assoc,mul_comm (↑‖z‖:ℂ),mul_assoc]
    congr 1
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    rot_re,abs_mul,abs_of_nonneg (norm_nonneg z)]

theorem abs_cos_integral_shift (a:ℝ):
    ∫ t in (0:ℝ)..Real.pi, |Real.cos (t+a)|=2:=by
  have hp: Function.Periodic (fun x:ℝ=>|Real.cos x|) Real.pi:=by
    intro x; simp [Real.cos_add_pi]
  rw [intervalIntegral.integral_comp_add_right (fun t:ℝ=>|Real.cos t|) a]
  simp only [zero_add,add_comm Real.pi a]
  rw [hp.intervalIntegral_add_eq a (-Real.pi/2)]
  rw [show -Real.pi/2+Real.pi=Real.pi/2 by ring]
  have hle:-Real.pi/2≤Real.pi/2:=by linarith [Real.pi_pos]
  calc
    _ = ∫ t in (-Real.pi/2)..(Real.pi/2),Real.cos t:=by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (by convert ht using 1 <;> ring))
    _=2:=by rw [integral_cos]; simp [Real.sin_neg,Real.sin_pi_div_two,
          show -Real.pi/2=-(Real.pi/2) by ring] <;> norm_num

theorem phase_integral (z:ℂ):
    ∫ t in (0:ℝ)..Real.pi,|(rot t*z).re|=2*‖z‖:=by
  simp_rw [abs_re_rot,intervalIntegral.integral_const_mul,abs_cos_integral_shift]
  ring

theorem phase_integral_shifted (z:ℂ)(a:ℝ):
    ∫ t in (0:ℝ)..Real.pi,|(rot (a+t)*z).re|=2*‖z‖:=by
  simp_rw [rot_add,mul_comm (rot a),mul_assoc]
  rw [phase_integral,norm_mul,rot_norm,one_mul]

theorem abs_re_rot_le (t:ℝ)(z:ℂ):|(rot t*z).re|≤‖z‖:=by
  calc
    _ ≤ ‖rot t*z‖:=Complex.abs_re_le_norm _
    _ = ‖z‖:=by rw [norm_mul,rot_norm,one_mul]

theorem abs_re_rot_diff (t:ℝ)(z w:ℂ):
    |(rot t*z).re|≤|(rot t*w).re|+‖z-w‖:=by
  have he:(rot t*z).re=(rot t*w).re+(rot t*(z-w)).re:=by
    rw [←Complex.add_re,←mul_add]
    congr 1; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_re_rot_le t (z-w)) _)

end
end F19
