module
public import WangFourierCurvature
@[expose] public section
open Finset
open scoped BigOperators
namespace WangRegular
theorem phase_exp (m:ℕ)(i:Fin (2*m+1)):
    phase m i = Complex.exp (((phaseAngle m*(i.val:ℝ):ℝ):ℂ)*Complex.I):=by
  rw [phase]
  congr 1
  push_cast
  ring
theorem phase_exp_neg (m:ℕ)(i:Fin (2*m+1)):
    phase m (-i) = Complex.exp (-((phaseAngle m*(i.val:ℝ):ℝ):ℂ)*Complex.I):=by
  apply mul_right_cancel₀ (Complex.exp_ne_zero (((phaseAngle m*(i.val:ℝ):ℝ):ℂ)*Complex.I))
  rw [←phase_exp m i,←phase_add,neg_add_cancel,phase_zero]
  rw [phase_exp,←Complex.exp_add]
  simp
theorem phase_pair (m:ℕ)(i:Fin (2*m+1)):
    phase m i+phase m (-i)=(2*Real.cos (phaseAngle m*(i.val:ℝ)):ℝ):=by
  rw [phase_exp,phase_exp_neg]
  let x:=phaseAngle m*(i.val:ℝ)
  change Complex.exp ((x:ℂ)*Complex.I)+Complex.exp (-(x:ℂ)*Complex.I)=((2*Real.cos x:ℝ):ℂ)
  calc
    _ = 2*Complex.cos (x:ℂ) := by rw [Complex.cos];ring
    _ = _ := by
      rw [←Complex.ofReal_cos]
      exact_mod_cast (rfl : 2*Real.cos x=2*Real.cos x)
theorem phase_angle_pi (m:ℕ):phaseAngle m=Real.pi-Real.pi/((2*m+1:ℕ):ℝ):=by
  unfold phaseAngle
  field_simp
  push_cast
  ring
theorem denominator_eval (m:ℕ)(hm:1≤m):
    2+phase m (-1)+phase m 1=(4*Real.sin (Real.pi/(2*((2*m+1:ℕ):ℝ)))^2:ℝ):=by
  rw [add_assoc,add_comm (phase m (-1)),phase_pair]
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<2*m+1)]
  simp only [Nat.cast_one,mul_one,phase_angle_pi,Real.cos_pi_sub]
  have e: Real.pi/((2*m+1:ℕ):ℝ)=2*(Real.pi/(2*((2*m+1:ℕ):ℝ))):=by ring
  rw [e,Real.cos_two_mul_eq_one_sub]
  push_cast
  ring
theorem numerator_eval (m:ℕ)(hm:1≤m):
    2+(((-1:ℝ)^(m-1)):ℂ)*(phase m (antileft m)+phase m (antiright m hm)) =
       (4*Real.sin ((m:ℝ)*Real.pi/(2*((2*m+1:ℕ):ℝ)))^2:ℝ):=by
  rw [←antileft_neg m hm,phase_pair]
  have e: (antileft m).val=m:=rfl
  rw [e,phase_angle_pi]
  have e': (Real.pi-Real.pi/((2*m+1:ℕ):ℝ))*(m:ℝ)=(m:ℝ)*Real.pi-(m:ℝ)*Real.pi/((2*m+1:ℕ):ℝ):=by ring
  rw [e',Real.cos_nat_mul_pi_sub]
  have hsign:(-1:ℝ)^(m-1)*(-1:ℝ)^m=-1:=by
    rw [←pow_add,show m-1+m=2*(m-1)+1 by omega,pow_succ,pow_mul]
    norm_num
  have e'' : (m:ℝ)*Real.pi/((2*m+1:ℕ):ℝ)=2*((m:ℝ)*Real.pi/(2*((2*m+1:ℕ):ℝ))):=by ring
  rw [e'',Real.cos_two_mul_eq_one_sub]
  let y:=Real.sin ((m:ℝ)*Real.pi/(2*((2*m+1:ℕ):ℝ)))
  change 2+(((-1:ℝ)^(m-1)):ℂ)*((2*((-1:ℝ)^m*(1-2*y^2)):ℝ):ℂ)=((4*y^2:ℝ):ℂ)
  have H:2+(-1:ℝ)^(m-1)*(2*((-1:ℝ)^m*(1-2*y^2)))=4*y^2:=by
    linear_combination 2*(1-2*y^2)*hsign
  exact_mod_cast H
theorem centered_fourier_eval (m:ℕ)(hm:1≤m):
    ∑i,phase m i*(centered m i:ℂ)=(A_g m:ℂ):=by
  have H:=curvature_weighted m hm
  dsimp only at H
  rw [denominator_eval m hm,numerator_eval m hm] at H
  have harg:0<Real.pi/(2*((2*m+1:ℕ):ℝ)):=by positivity
  have hup:Real.pi/(2*((2*m+1:ℕ):ℝ))<Real.pi:=by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*((2*m+1:ℕ):ℝ))).mpr
    have hh:(1:ℝ)<2*((2*m+1:ℕ):ℝ):=by push_cast;linarith [show (0:ℝ)≤m by positivity]
    nlinarith [Real.pi_pos]
  have hs:=Real.sin_pos_of_pos_of_lt_pi harg hup
  have hd:((4*Real.sin (Real.pi/(2*((2*m+1:ℕ):ℝ)))^2:ℝ):ℂ)≠0:=by exact_mod_cast (show (4*Real.sin (Real.pi/(2*((2*m+1:ℕ):ℝ)))^2:ℝ)≠0 by positivity)
  apply mul_left_cancel₀ hd
  rw [H,A_g]
  let s:=Real.sin (Real.pi/(2*((2*m+1:ℕ):ℝ)))
  let t:=Real.sin ((m:ℝ)*Real.pi/(2*((2*m+1:ℕ):ℝ)))
  change ((4*t^2:ℝ):ℂ)=((4*s^2:ℝ):ℂ)*((t^2/s^2:ℝ):ℂ)
  rw [←Complex.ofReal_mul]
  congr 1
  have hsn:s≠0:=hs.ne'
  field_simp
theorem cone_fourier_eval (m:ℕ)(hm:1≤m)(j:Fin (2*m+1)):
    ∑i,phase m i*(coneProfile m (cycDist i j):ℂ)=phase m j*(A_g m:ℂ):=by
  rw [cone_fourier_shift]
  exact congrArg (phase m j * ·) (centered_fourier_eval m hm)
#print axioms cone_fourier_eval
end WangRegular
