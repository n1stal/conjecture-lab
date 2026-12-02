module
public import Statement
public import LogProductFidelity
public import FaceCertAll
@[expose] public section
namespace LWWFreeClaim
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section

theorem freeWithDegrees_proof (chain:Bool):freeWithDegrees chain := by
  refine ⟨LWWFree.basisVec (K:=ℝ) chain,LWWFree.basis_linearIndependent chain,?_,LWWFree.basis_homogeneous chain⟩
  intro z
  change (∀e:Fin 7,LWWFree.factor (K:=ℝ) chain e∣LWWFree.derive z (LWWFree.factor chain e)) ↔ _
  simp_rw [LWWFree.derive_factor]
  rw [LWWFree.basis_span]
  rfl

theorem jacobianResolution_proof (chain:Bool):jacobianResolution chain := by
  refine ⟨fun _=>(LWWFree.Q_homogeneous (K:=ℝ) chain).pderiv,?_,LWWFree.syzygyVec (K:=ℝ) chain,
    LWWFree.syzygy_linearIndependent chain,?_,LWWFree.syzygy_homogeneous chain,?_⟩
  · intro p
    change p∈(LWWFree.jacobianIdeal (K:=ℝ) chain:Submodule S S) ↔ ∃z:Vectors,LWWFree.jacobianMap chain z=p
    rw [←LWWFree.jacobian_range]
    rfl
  · intro z
    change LWWFree.jacobianMap (K:=ℝ) chain z=0 ↔ _
    rw [LWWFree.syzygy_span]
    exact LinearMap.mem_ker.symm
  · exact LWWFree.all_relations_constant_zero chain

/-- Negative answer to determination from exponents or graded Jacobian Betti
numbers: both have identical true free and minimal resolution data, but
their actual second chain characteristic evaluations differ. -/
theorem lazzaro_wakefield_weiss_problem_4_4 :
    (∀ chain:Bool,freeWithDegrees chain ∧ jacobianResolution chain) ∧
    (∀ chain:Bool,∀e:Fin 7,∀x:VG,MvPolynomial.aeval x (factor chain e)=formsReal chain e x) ∧
    ∃ M0 M1 : Matroid (Fin 7),
      represents false M0 ∧ represents true M1 ∧
      (M0.eRk Set.univ).toNat=4 ∧ (M1.eRk Set.univ).toNat=4 ∧
      realChainEvaluation M0 2=277 ∧ realChainEvaluation M1 2=269 := by
  refine ⟨fun c=>⟨freeWithDegrees_proof c,jacobianResolution_proof c⟩,LWWFree.factor_evaluation,
    LWWFree.graphM false,LWWFree.graphM true,LWWFree.graphM_rep false,LWWFree.graphM_rep true,
    LWWFree.graphM_rank false,LWWFree.graphM_rank true,?_,?_⟩
  · change LWWReal.realChainEvaluation (LWWFree.graphM false) 2=277
    rw [LWWFree.chi2_face_count,LWWFree.faces_eq_profiles,LWWFree.fan_profile_count]
    rfl
  · change LWWReal.realChainEvaluation (LWWFree.graphM true) 2=269
    rw [LWWFree.chi2_face_count,LWWFree.faces_eq_profiles,LWWFree.chain_profile_count]
    rfl

#print axioms lazzaro_wakefield_weiss_problem_4_4
end
end LWWFreeClaim
