module
public import ReddyRates
public import ReddyGrowth

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter
open scoped Topology ENNReal

/-- Negative answer to Erdős–Reddy 1976 Problem 1 (Periodica p.32;
Advances in Mathematics p.104). All coefficients, even the gap
coefficients, are strictly positive; the actual entire function has
order one. The genuine best reciprocal error on the positive real
half-axis has n-th root limsup strictly below one but liminf zero. -/
theorem erdos_reddy1976_problem1_negative :
    ∃ a:ℕ→ℝ,
      0<a 0 ∧ (∀ k,0<a k) ∧
      Differentiable ℂ (series a) ∧
      (∀ z:ℂ, Summable (fun k:ℕ=>(a k:ℂ)*z^k)) ∧
      (∀ x:ℝ, series a (x:ℂ)=(realSeries a x:ℂ)) ∧
      (∀ x:ℝ, 0≤x → 0<realSeries a x) ∧
      (∀ n, approximationError (realSeries a) n≠⊤) ∧
      limsup (fun r:ℝ=>Real.log (Real.log (maxModulus a r))/Real.log r) atTop=1 ∧
      limsup (rootError (realSeries a)) atTop<1 ∧
      liminf (rootError (realSeries a)) atTop=0 := by
  refine ⟨coefficient,coefficient_pos 0,coefficient_pos,
    series_differentiable coefficient_positiveCoeffs,
    series_summable coefficient_positiveCoeffs,series_real coefficient,
    ?_,approximationError_ne_top coefficient_positiveCoeffs,exact_growth_order,
    rootError_limsup_lt_one,rootError_liminf_zero⟩
  intro x hx
  exact zero_lt_one.trans_le (realSeries_ge_one coefficient_positiveCoeffs hx)

/-- A direct bound for each positive degree, and the explicit cofinal
subsequence of faster-than-geometric approximation. -/
theorem explicit_geometric_and_subsequence :
    (∀ n:ℕ, 0<n → approximationError (realSeries coefficient) n ≤
      ENNReal.ofReal (((2:ℝ)^(n/64))⁻¹)) ∧
    Tendsto cutoff atTop atTop ∧
    Tendsto (fun j:ℕ=>rootError (realSeries coefficient) (cutoff j)) atTop (𝓝 0) :=
  ⟨fun _ hn=>all_degree_error hn,cutoff_tendsto,rootError_cutoff_zero⟩

end ErdosReddy1976

#print axioms ErdosReddy1976.erdos_reddy1976_problem1_negative
#print axioms ErdosReddy1976.explicit_geometric_and_subsequence
#print axioms ErdosReddy1976.exact_growth_order
#print axioms ErdosReddy1976.rootError_limsup_lt_one
#print axioms ErdosReddy1976.rootError_liminf_zero
