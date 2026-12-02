module
public import SourceNormalization
public import Statement
public import Mathlib.LinearAlgebra.Dimension.Finite
@[expose] public section
namespace LWWAlgebraClaim
open LWWAlgebra
open Finset Classical Module
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
universe u
variable {E:Type u} [hF:Fintype E] [hD:DecidableEq E] [hO:LinearOrder E]

theorem varList_eq {R:Type*}(m:ℕ)(p q:Fin m→R)(odd:Bool)(t:R):
    varList m p q odd t=LWWAlgebra.varList m p q odd t := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change q (Fin.last m)::p (Fin.last m)::varList m (fun i=>p i.castSucc) (fun i=>q i.castSucc) odd t = _
    rw [ih,LWWAlgebra.varList]

theorem normalized_eq (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):
    normalizedChainPolynomial M U m odd=LWWAlgebra.normalizedChainPolynomial M U m odd := by
  unfold normalizedChainPolynomial LWWAlgebra.normalizedChainPolynomial
  rw [varList_eq]
  rfl

theorem lazzaro_wakefield_weiss_problem_4_2_corrected
    (M:Matroid E)(hG:M.E=Set.univ)(m:ℕ)(odd:Bool):
    ∃ (A:Type u) (r:CommRing A) (a:@Algebra ℚ A _ r.toSemiring),
      letI := r
      letI := a
      ∃ (G:Grade m→Submodule ℚ A) (D:Finset (Grade m)),
        Module.Finite ℚ A ∧ DirectSum.IsInternal G ∧ (1:A)∈G 0 ∧
        (∀ d e (x y:A), x∈G d→y∈G e→x*y∈G (d+e)) ∧
        (∀ d, d∉D→finrank ℚ (G d)=0) ∧
        (∀ d∈D, odd=false→d.2=0) ∧
        (∑ d∈D,MvPolynomial.C (finrank ℚ (G d):ℤ)*gradeMonomial d)=normalizedChainPolynomial M univ m odd := by
  have hU:flat M univ:=cl_univ M hG
  let A:=Reduced (ChainMonoid M univ m odd hG hU)
  let : Module.Finite ℚ A := Module.Finite.of_basis (chainBasis M univ m odd hG hU)
  refine ⟨A,inferInstance,inferInstance,gradeSubspace M univ m odd hG hU,degreeSupport M univ m odd,
    inferInstance,grade_internal M univ m odd hG hU,grade_one M univ m odd hG hU,?_,?_,?_,?_⟩
  · intro d e x y hx hy
    exact grade_mul M univ m odd hG hU hx hy
  · exact fun d hd=>degree_outside_support_zero M univ m odd hG hU d hd
  · intro d hd ho
    subst odd
    exact even_base_grade_zero M univ m d hd
  · rw [normalized_eq]
    exact actual_hilbert_polynomial M univ m odd hG hU

#print axioms lazzaro_wakefield_weiss_problem_4_2_corrected
end
end LWWAlgebraClaim
