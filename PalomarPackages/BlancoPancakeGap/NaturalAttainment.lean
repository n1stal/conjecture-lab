module

public import NaturalUnsigned

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Matrix Complex
noncomputable section

theorem beta2_eigen_attains {n:ℕ}(hn:0<n):
    ∃v:Fin n→ℂ,v≠0 ∧ naturalMat (-1) v=fun i=>(beta2 n:ℂ)*v i:=by
  obtain ⟨i,hi⟩:=minEig_attains hn (natA n) (natA_hermitian n)
  let v:= (natA_hermitian n).eigenvectorBasis i
  refine ⟨v,?_,?_⟩
  · intro hz
    have h: v=(0:EuclideanSpace ℂ (Fin n)):=by
      apply PiLp.ext
      intro j
      exact congrFun hz j
    have hn:‖v‖=1:=(natA_hermitian n).eigenvectorBasis.orthonormal.1 i
    rw [h,norm_zero] at hn
    norm_num at hn
  · rw [naturalMat_neg_one]
    have h: (natA n*ᵥ ⇑v) = ((natA_hermitian n).eigenvalues i:ℂ) • ⇑v :=
      (natA_hermitian n).mulVec_eigenvectorBasis i
    rw [hi] at h
    exact h

#print axioms beta2_eigen_attains
end
end Pancake
