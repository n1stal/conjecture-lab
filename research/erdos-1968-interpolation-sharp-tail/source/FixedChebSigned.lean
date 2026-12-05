module
public import FixedChebKernelBase
public import CesaroChebGlobal
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Polynomial Finset Set
open scoped BigOperators Classical

/-- Actual signed nodal derivative normalization. -/
def derivWeight {n : ℕ} (i : Fin n) : ℝ :=
  ((chebPoly n).derivative.eval (node (chebRow n) i))⁻¹

theorem derivWeight_abs {n : ℕ} (i : Fin n) :
    |derivWeight i| = Real.sin (chebAngle i)/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have he := chebPoly_deriv_abs_sin i
  have hw := abs_ne_zero.mpr (chebPoly_deriv_node_ne i)
  unfold derivWeight
  rw [abs_inv]
  apply (eq_div_iff hn.ne').2
  rw [←he]
  field_simp [hw]

theorem derivWeight_abs_le {n : ℕ} (i : Fin n) :
    |derivWeight i| ≤ 1/(n:ℝ) := by
  rw [derivWeight_abs]
  exact div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)

/-- Retain the sign, necessary for oscillatory cancellation in the row index. -/
theorem signed_cardinal {n : ℕ} (i : Fin n) {t : ℝ}
    (hne : Real.cos t ≠ node (chebRow n) i) :
    (cardPoly (chebRow n) i).eval (Real.cos t) =
       Real.cos ((n:ℝ)*t) * (derivWeight i/(Real.cos t-node (chebRow n) i)) := by
  let c := (chebPoly n).leadingCoeff
  let Q := chebNodal n
  let x := Real.cos t
  let y := node (chebRow n) i
  have hc : c ≠ 0 := chebPoly_lead_ne_zero n
  have hq : Q.derivative.eval y ≠ 0 := chebNodal_deriv_ne i
  have hx : x-y ≠ 0 := sub_ne_zero.mpr hne
  have num : Real.cos ((n:ℝ)*t) = c*Q.eval x := by
    rw [← chebPoly_eval_cos]
    change (chebPoly n).eval x = _
    conv_lhs => rw [chebPoly_eq_nodal]
    rw [eval_mul,eval_C]
  have den : (chebPoly n).derivative.eval y = c*Q.derivative.eval y := by
    rw [chebPoly_derivative_eq_nodal,eval_mul,eval_C]
  change (Lagrange.basis Finset.univ (node (chebRow n)) i).eval x = _
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) hne,
     Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  change Q.eval x * ((Q.derivative.eval y)⁻¹ * (x-y)⁻¹) =
    Real.cos ((n:ℝ)*t) * (((chebPoly n).derivative.eval y)⁻¹/(x-y))
  rw [num,den]
  field_simp [hc,hq,hx] <;> ring

end Erdos1991Cesaro.FixedCheb
