module

public import NaturalBounds
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Matrix Complex
noncomputable section

theorem naturalNorm_nonnegative {n:ℕ}(v:Fin n→ℂ):0≤naturalNorm v:=by
  rw [naturalNorm_eq_norm_sq]
  positivity

theorem naturalNorm_zero_iff {n:ℕ}(v:Fin n→ℂ):naturalNorm v=0↔v=0:=by
  rw [naturalNorm_eq_norm_sq,sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg ‖v i‖)]
  constructor
  · intro h
    funext i
    have hh:=h i (mem_univ _)
    simpa using hh
  · intro h i _
    simp [h]

theorem natural_shift_surjective {n:ℕ}{lam:ℝ}(h:lam<beta2 n):
    Function.Surjective (fun v:Fin n→ℂ=>fun i=>naturalMat (-1) v i-(lam:ℂ)*v i):=by
  let T:Matrix (Fin n) (Fin n) ℂ := natA n-(lam:ℂ) • 1
  have ht:T.mulVec = (fun v:Fin n→ℂ=>fun i=>naturalMat (-1) v i-(lam:ℂ)*v i):=by
    funext v i
    rw [naturalMat_neg_one]
    change ((natA n-(lam:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ))*ᵥv) i=_
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [←ht,←Matrix.coe_mulVecLin]
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0:T.mulVec v=0:=LinearMap.mem_ker.mp hv
  have he: naturalMat (-1) v=fun i=>(lam:ℂ)*v i:=by
    funext i
    have hh:=congrFun hv0 i
    rw [ht] at hh
    exact sub_eq_zero.mp hh
  have hE:naturalEnergy (-1) v=lam*naturalNorm v:=by
    unfold naturalEnergy naturalNorm
    rw [he]
    have h1:(∑i:Fin n,conj (v i)*((lam:ℂ)*v i))=
      (lam:ℂ)*(∑i:Fin n,conj (v i)*v i):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [h1,Complex.mul_re]
    simp
  have hl:=beta2_lower v
  rw [hE] at hl
  have hnon:=naturalNorm_nonnegative v
  have hz:naturalNorm v=0:=by nlinarith
  exact (naturalNorm_zero_iff v).mp hz

#print axioms natural_shift_surjective
end
end Pancake
