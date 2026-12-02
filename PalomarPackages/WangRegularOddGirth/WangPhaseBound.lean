module
public import WangGridIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
@[expose] public section
open Finset
open scoped BigOperators
namespace WangRegular
noncomputable def rootIndex (m:ℕ):Fin (2*m+1)≃Fin (2*m+1) := by
  let g:=2*m+1
  let f:Fin g→Fin g:=fun i=>⟨(m*i.val)%g,Nat.mod_lt _ (by dsimp [g];omega)⟩
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro i j he
  apply Fin.ext
  have hmod:m*i.val≡m*j.val [MOD g] := congrArg Fin.val he
  have hcop:Nat.Coprime g m:=by
    dsimp [g]
    rw [add_comm,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have eq:=Nat.ModEq.cancel_left_of_coprime hcop hmod
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using eq
theorem rootIndex_val (m:ℕ)(i:Fin (2*m+1)) :
    (rootIndex m i).val = (m*i.val)%(2*m+1) := rfl
theorem phase_cos_equiv (m:ℕ)(i:Fin (2*m+1))(t:ℝ):
    Real.cos (t+phaseAngle m*(i.val:ℝ)) =
       Real.cos (t+2*Real.pi*((rootIndex m i).val:ℝ)/((2*m+1:ℕ):ℝ)) := by
  let g:=2*m+1
  have hg:0<(g:ℝ):=by dsimp [g];positivity
  have H:(m:ℝ)*(i.val:ℝ)=((rootIndex m i).val:ℝ)+(g:ℝ)*((m*i.val)/g:ℕ) :=by
    exact_mod_cast (Nat.mod_add_div (m*i.val) g).symm
  have E:t+phaseAngle m*(i.val:ℝ)=
      (t+2*Real.pi*((rootIndex m i).val:ℝ)/(g:ℝ)) + ((m*i.val)/g:ℕ)*(2*Real.pi) :=by
    dsimp [phaseAngle]
    change t+2*Real.pi*(m:ℝ)/(g:ℝ)*(i.val:ℝ)=_
    field_simp
    nlinarith only [congrArg (fun x:ℝ=>2*Real.pi*x) H]
  rw [E,Real.cos_add_nat_mul_two_pi]
theorem rotation_norm (z:ℂ):
    (Complex.exp (Complex.I * ((-Complex.arg z:ℝ):ℂ))*z).re=‖z‖ :=by
  have H:Complex.exp (Complex.I * ((-Complex.arg z:ℝ):ℂ))*z=(‖z‖:ℂ) :=by
    have e:Complex.I*((-Complex.arg z:ℝ):ℂ)=-(Complex.arg z:ℂ)*Complex.I:=by push_cast;ring
    rw [e]
    calc
      _ = Complex.exp (-(Complex.arg z:ℂ)*Complex.I)*((‖z‖:ℂ)*Complex.exp ((Complex.arg z:ℂ)*Complex.I)) :=
        congrArg (Complex.exp (-(Complex.arg z:ℂ)*Complex.I)*·) (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = (‖z‖:ℂ)*(Complex.exp (-(Complex.arg z:ℂ)*Complex.I)*Complex.exp ((Complex.arg z:ℂ)*Complex.I)) := by ring
      _ = (‖z‖:ℂ) := by rw [←Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
  exact_mod_cast congrArg Complex.re H
theorem rotate_phase_re (m:ℕ)(i:Fin (2*m+1))(t a:ℝ):
    (Complex.exp (Complex.I*(t:ℂ))*(phase m i*(a:ℂ))).re =
      Real.cos (t+phaseAngle m*(i.val:ℝ))*a :=by
  have E:Complex.I*(t:ℂ)+(Complex.I*(phaseAngle m:ℂ)*(i.val:ℂ))=
      ((t+phaseAngle m*(i.val:ℝ):ℝ):ℂ)*Complex.I :=by push_cast;ring
  rw [phase,←mul_assoc,←Complex.exp_add,E,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,Complex.ofReal_re]
theorem phase_bound (m:ℕ)(a:Fin (2*m+1)→ℝ)(ha:∀i,|a i|≤1):
    ‖∑i,phase m i*(a i:ℂ)‖≤B_g m :=by
  let z:ℂ:=∑i,phase m i*(a i:ℂ)
  let t:ℝ:= -Complex.arg z
  have H:‖z‖=∑i,Real.cos (t+phaseAngle m*(i.val:ℝ))*a i:=by
    rw [←rotation_norm z]
    change (Complex.exp (Complex.I*(t:ℂ))*z).re=_
    rw [show z=∑i,phase m i*(a i:ℂ) from rfl,Finset.mul_sum]
    change Complex.reCLM (∑i,Complex.exp (Complex.I*(t:ℂ))*(phase m i*(a i:ℂ)))=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact rotate_phase_re m i t (a i)
  change ‖z‖≤_
  rw [H]
  calc
    _ ≤ ∑i:Fin (2*m+1),|Real.cos (t+phaseAngle m*(i.val:ℝ))| := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _≤ |Real.cos (t+phaseAngle m*(i.val:ℝ))*a i|:=le_abs_self _
        _≤ _:=by rw [abs_mul];nlinarith [abs_nonneg (Real.cos (t+phaseAngle m*(i.val:ℝ))),ha i]
    _ = ∑i:Fin (2*m+1),|Real.cos (t+2*Real.pi*(i.val:ℝ)/((2*m+1:ℕ):ℝ))| := by
      apply Fintype.sum_equiv (rootIndex m)
      intro i
      rw [phase_cos_equiv]
    _ ≤ B_g m :=regular_grid_bound _ (by omega) t
#print axioms phase_bound
end WangRegular
