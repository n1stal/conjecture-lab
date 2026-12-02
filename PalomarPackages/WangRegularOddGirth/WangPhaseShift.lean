module
public import WangFourierDefs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Basic
@[expose] public section
open Finset
open scoped BigOperators
namespace WangRegular
noncomputable def root (m:ℕ):ℂ := Complex.exp (Complex.I*(phaseAngle m:ℂ))
theorem phase_pow (m:ℕ)(i:Fin (2*m+1)):phase m i=root m ^ i.val:=by
  rw [phase,root,←Complex.exp_nat_mul]
  congr 1
  ring
theorem root_period (m:ℕ):root m^(2*m+1)=1:=by
  rw [root,←Complex.exp_nat_mul]
  have H:((2*m+1:ℕ):ℂ) * (Complex.I*(phaseAngle m:ℂ))=(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
    have E: ((2*m+1:ℕ):ℝ)*phaseAngle m=2*Real.pi*m :=by
      unfold phaseAngle
      field_simp
    have E': ((2*m+1:ℕ):ℂ)*(phaseAngle m:ℂ)=(2:ℂ)*(Real.pi:ℂ)*m:=by exact_mod_cast E
    linear_combination Complex.I*E'
  rw [H,Complex.exp_nat_mul_two_pi_mul_I]
theorem phase_zero (m:ℕ):phase m 0=1:=by
  rw [phase_pow]
  rfl
theorem phase_add (m:ℕ)(i j:Fin (2*m+1)):phase m (i+j)=phase m i*phase m j:=by
  rw [phase_pow,phase_pow,phase_pow,Fin.val_add_eq_ite,←pow_add]
  split
  · rename_i h
    have e : i.val+j.val=(i.val+j.val-(2*m+1))+(2*m+1):=by omega
    calc
      root m^(i.val+j.val-(2*m+1)) =
        root m^(i.val+j.val-(2*m+1))*root m^(2*m+1):=by rw [root_period,mul_one]
      _ = root m^(i.val+j.val):=by rw [←pow_add,←e]
  · rfl
theorem cycDist_shift (m:ℕ)(i j:Fin (2*m+1)):cycDist (i+j) j=cycDist i 0:=by
  unfold cycDist
  rw [Fin.val_zero,Fin.val_add_eq_ite]
  split <;> omega
theorem profile_shift (m:ℕ)(i j:Fin (2*m+1)):
    coneProfile m (cycDist (i+j) j)=coneProfile m (cycDist i 0):=by rw [cycDist_shift]
theorem cone_fourier_shift (m:ℕ)(j:Fin (2*m+1)):
    ∑i,phase m i*(coneProfile m (cycDist i j):ℂ)=
      phase m j * ∑i,phase m i*(coneProfile m (cycDist i 0):ℂ):=by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-j)) _ _ ?_
  intro i
  change phase m i*(coneProfile m (cycDist i j):ℂ)=phase m j*(phase m (i+-j)*(coneProfile m (cycDist (i+-j) 0):ℂ))
  have h: (i + -j)+j=i:=by abel
  have H:=profile_shift m (i+-j) j
  rw [h] at H
  rw [H,←mul_assoc,←phase_add,add_comm j,h]
end WangRegular
