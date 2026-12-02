module
public import ClarkeValidity
public import BipyramidReduction
public import BipyramidConvex
public import BipyramidEigenTotal
@[expose] public section
namespace ClarkeDilates
/-- All positive dilates in the only eigenspace regime that can be non-effective. -/
theorem clarke_all_dilates_p_ge_q {d:ℕ}
    (V:Finset (Fin d→ℤ))(height:Fin d)(σ:Matrix (Fin d) (Fin d) ℤ)
    (m:ℕ)(hm:0<m)(h:actualEffective V height σ 1)
    (hpq:minusMultiplicity σ≤plusMultiplicity σ):
    actualEffective V height σ m :=
  clarke_all_dilates_from_known_fixed_positivity V height σ m hm h (Or.inl hpq)

#print axioms clarke_balanced_realization
#print axioms clarke_conjecture_8_5_from_corollary_4_4
#print axioms actual_cone_slice
#print axioms eigenspace_multiplicity_sum
#print axioms clarke_odd_dilates
#print axioms clarke_all_dilates_p_ge_q
#print axioms clarke_example_effective_exact
#print axioms example_sigma_involutive
#print axioms example_rays_span
end ClarkeDilates
