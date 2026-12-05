module
public import FixedChebDataLimit
public import FixedChebAvoid

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- Fixed Chebyshev roots, signed means before taking absolute values, and
the actual continuous target. No change of array or point after each row. -/
theorem fixed_chebyshev_local_full_dimension (f : C(Domain,ℝ))
    {v w : ℝ} (hv : -1 ≤ v) (hvw : v<w) (hw : w≤1) :
    dimH (Ioo v w ∩ ConvSet f) = 1 :=
  open_interval_full_dim bounded_rows_dim f hv hvw hw

theorem fixed_chebyshev_local_convergence_point (f : C(Domain,ℝ))
    {v w : ℝ} (hv : -1 ≤ v) (hvw : v<w) (hw : w≤1) :
    ∃ x : Domain, (x:ℝ)∈Ioo v w ∧
      Tendsto (fun M=>fixedMean M f x) atTop (𝓝 (f x)) := by
  have hd := fixed_chebyshev_local_full_dimension f hv hvw hw
  have hn : (Ioo v w ∩ ConvSet f).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,dimH_empty] at hd
    exact zero_ne_one hd
  obtain ⟨z,hz,⟨x,hx,hlim⟩⟩ := hn
  exact ⟨x,hx.symm ▸ hz,hlim⟩

#print axioms fixed_chebyshev_local_full_dimension
#print axioms fixed_chebyshev_local_convergence_point
end Erdos1991Cesaro.FixedCheb
