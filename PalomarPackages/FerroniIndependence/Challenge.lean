module
public import Model
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

/-- The remaining independence-polytope branch of Ferroni's thesis Conjecture 5.1.2
fails for the loopless rank-two matroid with parallel class sizes (3,561,600).
The earlier base-polytope disproof of Fu is distinct. -/
theorem ferroni_independence_counterexample :
    ∃ p:ℝ[X], IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p ∧
      ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

theorem ferroni_independence_all_numerators (p : ℝ[X])
    (hp : IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p) :
    ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

end FerroniIndependence
