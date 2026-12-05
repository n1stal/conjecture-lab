module
public import CesaroChebBase
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro
open Polynomial Finset
open scoped BigOperators Classical

def chebNodal (n : ℕ) : ℝ[X] := Lagrange.nodal Finset.univ (node (chebRow n))

theorem chebPoly_eq_nodal (n : ℕ) :
    chebPoly n = C (chebPoly n).leadingCoeff * chebNodal n := by
  have hd : (chebPoly n).degree = (n:WithBot ℕ) := by
    simp [chebPoly,Polynomial.Chebyshev.degree_T]
  have hne : chebPoly n ≠ 0 := by
    intro h
    simp [h] at hd
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
  apply Polynomial.eq_of_degree_le_of_eval_index_eq
    (s:=(Finset.univ : Finset (Fin n))) (v:=node (chebRow n)) (node_inj _).injOn
  · simp [hd]
  · rw [Polynomial.degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hlc),hd]
    rw [chebNodal,Lagrange.degree_nodal]
    simp
  · change _ = (C (chebPoly n).leadingCoeff *
      Lagrange.nodal Finset.univ (node (chebRow n))).leadingCoeff
    rw [(Lagrange.nodal_monic (s:=(Finset.univ : Finset (Fin n)))
      (v:=node (chebRow n))).leadingCoeff_C_mul]
  · intro i hi
    rw [chebPoly_eval_node,Polynomial.eval_mul,Polynomial.eval_C]
    have he : (chebNodal n).eval (node (chebRow n) i)=0 :=
      Lagrange.eval_nodal_at_node hi
    rw [he,mul_zero]

theorem chebPoly_lead_ne_zero (n : ℕ) : (chebPoly n).leadingCoeff ≠ 0 := by
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro h
  have hd : (chebPoly n).degree = (n:WithBot ℕ) := by
    simp [chebPoly,Polynomial.Chebyshev.degree_T]
  simp [h] at hd

theorem chebPoly_derivative_eq_nodal (n : ℕ) :
    (chebPoly n).derivative = C (chebPoly n).leadingCoeff * (chebNodal n).derivative := by
  conv_lhs => rw [chebPoly_eq_nodal n]
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]

theorem chebNodal_deriv_ne {n : ℕ} (i : Fin n) :
    (chebNodal n).derivative.eval (node (chebRow n) i) ≠ 0 := by
  intro h
  have hn := chebPoly_deriv_node_ne i
  rw [chebPoly_derivative_eq_nodal,Polynomial.eval_mul,Polynomial.eval_C,h,mul_zero] at hn
  exact hn rfl

/-- Actual fundamental Lagrange polynomial at a noncorresponding node, with
its exact Chebyshev numerator and derivative normalization. -/
theorem cheb_cardinal_abs_formula {n : ℕ} (i : Fin n) (theta : ℝ)
    (h : Real.cos theta ≠ node (chebRow n) i) :
    |(cardPoly (chebRow n) i).eval (Real.cos theta)| =
      |Real.cos ((n:ℝ)*theta)| * Real.sin (chebAngle i) /
        ((n:ℝ)* |Real.cos theta-Real.cos (chebAngle i)|) := by
  let N := chebNodal n
  let c := (chebPoly n).leadingCoeff
  let x := Real.cos theta
  let y := node (chebRow n) i
  have hnum : |Real.cos ((n:ℝ)*theta)| = |c| * |N.eval x| := by
    rw [← chebPoly_eval_cos]
    change |(chebPoly n).eval x| = _
    conv_lhs => rw [chebPoly_eq_nodal n]
    rw [Polynomial.eval_mul,Polynomial.eval_C,abs_mul]
  have hden : |c| * |N.derivative.eval y| *Real.sin (chebAngle i) = (n:ℝ) := by
    have he := chebPoly_deriv_abs_sin i
    rw [chebPoly_derivative_eq_nodal,Polynomial.eval_mul,Polynomial.eval_C,abs_mul] at he
    exact he
  have hc : |c| ≠ 0 := abs_ne_zero.mpr (chebPoly_lead_ne_zero n)
  have hd : |N.derivative.eval y| ≠ 0 := abs_ne_zero.mpr (chebNodal_deriv_ne i)
  have hs : Real.sin (chebAngle i) ≠ 0 := (chebAngle_sin_pos i).ne'
  have hxy : |x-y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
  change |(Lagrange.basis Finset.univ (node (chebRow n)) i).eval x| =
    |Real.cos ((n:ℝ)*theta)| *Real.sin (chebAngle i)/((n:ℝ)* |x-y|)
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) h,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  change |N.eval x*((N.derivative.eval y)⁻¹*(x-y)⁻¹)| = _
  rw [abs_mul,abs_mul,abs_inv,abs_inv,hnum,←hden]
  field_simp [hc,hd,hs,hxy] <;> ring

#print axioms cheb_cardinal_abs_formula
end Erdos1991Cesaro
