module
public import EhrhartSharp
public import PruneActual

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric Polynomial
open scoped Topology Pointwise
namespace DouaiSharp
/-- Uniform h*-variance excess for every full-dimensional reflexive lattice
polytope in every dimension n=k+2, without irredundancy of input normals. -/
theorem ehrhart_variance_excess {k:ℕ} (P:ReflexiveHV (Dim k)) (H:ℤ[X]) (hH:IsEhrhartNumerator P H):
    0<(hMass H:ℝ) ∧ sharpConstant<(centeredSecondMoment H (k+2):ℝ)/(hMass H:ℝ)-(k+2:ℝ)/12:=by
  obtain ⟨Q,_,_,body,strict⟩:=exists_irredundant P
  exact ehrhart_variance_excess_irredundant Q H (sameBody_ehrhart P Q body.symm hH) strict
/-- Two-sided rational enclosure of the defining Sylvester series from
its exact finite prefix and remaining mass. -/
theorem series_tail_enclosure (m:ℕ):
    squareSeries≤(∑i∈range m,(term i)^2)+term m/(den m:ℝ):=by
  let F:=fun n=>∑i∈range n,(term i)^2
  have B:∀n, m≤n→F n≤F m+term m*(pref term n-pref term m):=by
    intro n hn;induction n,hn using Nat.le_induction with
    | base=>simp
    | succ n le ih =>
      have d:term n≤term m:=one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (den_mono le) 1)
      have step:F (n+1)=F n+(term n)^2:=sum_range_succ _ _
      rw [step,pref_succ]
      nlinarith [mul_nonneg (term_pos n).le (sub_nonneg.mpr d)]
  apply le_of_tendsto term_sq_summable.tendsto_sum_tsum_nat
  filter_upwards [eventually_ge_atTop m] with n hn
  specialize B n hn
  rw [term_pref,term_pref] at B
  change F n≤F m+term m/(den m:ℝ)
  have dn:0<(den n:ℝ):=by exact_mod_cast den_pos n
  nlinarith [mul_nonneg (term_pos m).le (by positivity:0≤1/(den n:ℝ)),show term m/(den m:ℝ)=term m*(1/(den m:ℝ)) from by ring]
theorem sharpConstant_decimal : (5149496554:ℝ)/100000000000<sharpConstant ∧
    sharpConstant<(5149496555:ℝ)/100000000000:=by
  obtain H:=series_tail_enclosure 5
  obtain L:=prefix_le_series 5
  norm_num [Finset.sum_range_succ,term,den] at H L
  constructor <;> unfold sharpConstant <;> linarith
/-- A simple, rational and independently checkable answer to the explicit
positive-gap question in Douai's Remark 3.13. -/
theorem ehrhart_variance_uniform_rational {k:ℕ} (P:ReflexiveHV (Dim k)) (H:ℤ[X]) (hH:IsEhrhartNumerator P H):
    (1:ℝ)/20 < (centeredSecondMoment H (k+2):ℝ)/(hMass H:ℝ)-(k+2:ℝ)/12:=by
  exact (lt_trans (by norm_num) sharpConstant_decimal.1).trans (ehrhart_variance_excess P H hH).2
end DouaiSharp
#print axioms DouaiSharp.ehrhart_variance_excess
#print axioms DouaiSharp.ehrhart_variance_uniform_rational
