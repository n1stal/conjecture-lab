module
public import InfiniteSolution
public import FiniteThreshold
public import FiniteWordBridge
@[expose] public section
namespace AbelianDichotomy

universe u
/-- The finite Ramsey threshold exists uniformly, even for arbitrary alphabets. -/
theorem abelian_finite_threshold (m k:ℕ) :
    ∃ L:ℕ,0<L ∧ ∀ (α:Type u)[_hDec:DecidableEq α](w:Fin L→α),
      FiniteAbelianPower w m ∨ FiniteAbelianAntiPower w k := by
  obtain ⟨L,hL,h⟩:=additive_finite_threshold.{u} m k
  refine ⟨L,hL,?_⟩
  intro α _ w
  exact finite_word_threshold_from_additive hL m k (h (α→ℤ)) w

end AbelianDichotomy
#print axioms AbelianDichotomy.additive_power_antipower_dichotomy
#print axioms AbelianDichotomy.abelian_power_antipower_dichotomy
#print axioms AbelianDichotomy.additive_finite_threshold
#print axioms AbelianDichotomy.abelian_finite_threshold
