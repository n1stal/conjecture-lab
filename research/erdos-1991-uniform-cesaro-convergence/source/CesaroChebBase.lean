module
public import CesaroBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro
open Polynomial Finset Real
open scoped BigOperators Classical

def chebAngle {n : ℕ} (i : Fin n) : ℝ :=
  ((i.val:ℝ)+1/2)*Real.pi/(n:ℝ)

theorem chebAngle_pos {n : ℕ} (i : Fin n) : 0 < chebAngle i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  unfold chebAngle
  positivity

theorem chebAngle_lt_pi {n : ℕ} (i : Fin n) : chebAngle i < Real.pi := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast i.isLt
  unfold chebAngle
  apply (div_lt_iff₀ hn).2
  nlinarith [Real.pi_pos, mul_lt_mul_of_pos_right (show (i.val:ℝ)+1/2 < n by linarith)
    Real.pi_pos]

theorem chebAngle_inj {n : ℕ} : Function.Injective (@chebAngle n) := by
  intro i j hij
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold chebAngle at hij
  apply Fin.ext
  have he := (div_left_inj₀ hn.ne').mp hij
  have hh := (mul_left_injective₀ hp) he
  have hcast : (i.val:ℝ) = (j.val:ℝ) := by linarith
  exact_mod_cast hcast

def chebRow (n : ℕ) : Row n where
  toFun i := ⟨Real.cos (chebAngle i),Real.cos_mem_Icc _⟩
  inj' := by
    intro i j hij
    apply chebAngle_inj
    exact Real.injOn_cos ⟨(chebAngle_pos i).le,(chebAngle_lt_pi i).le⟩
      ⟨(chebAngle_pos j).le,(chebAngle_lt_pi j).le⟩ (congrArg Subtype.val hij)

theorem chebRow_node {n : ℕ} (i : Fin n) :
    node (chebRow n) i = Real.cos (chebAngle i) := rfl

theorem chebAngle_mul {n : ℕ} (i : Fin n) :
    (n:ℝ)*chebAngle i = Real.pi/2+(i.val:ℝ)*Real.pi := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne')
  unfold chebAngle
  field_simp [hn]
  ring

theorem chebAngle_cos_zero {n : ℕ} (i : Fin n) :
    Real.cos ((n:ℝ)*chebAngle i) = 0 := by
  rw [chebAngle_mul,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]

theorem chebAngle_sin_abs_one {n : ℕ} (i : Fin n) :
    |Real.sin ((n:ℝ)*chebAngle i)| = 1 := by
  rw [chebAngle_mul,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two,mul_one,abs_pow]
  norm_num

theorem chebAngle_sin_pos {n : ℕ} (i : Fin n) : 0 < Real.sin (chebAngle i) :=
  Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos i) (chebAngle_lt_pi i)

def chebPoly (n : ℕ) : ℝ[X] := Polynomial.Chebyshev.T ℝ (n:ℤ)

theorem chebPoly_eval_cos (n : ℕ) (theta : ℝ) :
    (chebPoly n).eval (Real.cos theta) = Real.cos ((n:ℝ)*theta) := by
  simpa only [chebPoly,Int.cast_natCast] using
    (Polynomial.Chebyshev.T_real_cos theta (n:ℤ))

theorem chebPoly_eval_node {n : ℕ} (i : Fin n) :
    (chebPoly n).eval (node (chebRow n) i) = 0 := by
  rw [chebRow_node,chebPoly_eval_cos,chebAngle_cos_zero]

theorem chebPoly_deriv_abs_sin {n : ℕ} (i : Fin n) :
    |(chebPoly n).derivative.eval (node (chebRow n) i)| *
      Real.sin (chebAngle i) = (n:ℝ) := by
  have hu := Polynomial.Chebyshev.U_real_cos (chebAngle i) ((n:ℤ)-1)
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_add_cancel] at hu
  have hd : (chebPoly n).derivative.eval (node (chebRow n) i) *
      Real.sin (chebAngle i) = (n:ℝ)*Real.sin ((n:ℝ)*chebAngle i) := by
    unfold chebPoly
    rw [chebRow_node,Polynomial.Chebyshev.T_derivative_eq_U,Polynomial.eval_mul,
      Polynomial.eval_intCast,Int.cast_natCast,mul_assoc,hu]
  have h := congrArg (fun x : ℝ => |x|) hd
  rw [abs_mul,abs_mul,abs_of_pos (chebAngle_sin_pos i),abs_of_nonneg (show 0≤(n:ℝ) by positivity),
    chebAngle_sin_abs_one,mul_one] at h
  exact h

theorem chebPoly_deriv_node_ne {n : ℕ} (i : Fin n) :
    (chebPoly n).derivative.eval (node (chebRow n) i) ≠ 0 := by
  intro h
  have hh := chebPoly_deriv_abs_sin i
  rw [h,abs_zero,zero_mul] at hh
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  linarith

#print axioms chebRow
#print axioms chebPoly_deriv_abs_sin
end Erdos1991Cesaro
