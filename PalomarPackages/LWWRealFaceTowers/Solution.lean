module
public import Statement
public import LiteralWeighted
@[expose] public section
namespace LWWRealClaim
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E V:Type*} [hE:Fintype E] [hDec:DecidableEq E]
variable [hAdd:AddCommGroup V] [hModule:Module ℝ V] [hFin:Module.Finite ℝ V]

theorem towerPair_eq (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(k:ℕ):
    towerPair L S k=(fun A=>LWWReal.towerCount L S A k,fun A=>LWWReal.towerCount L S A (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((towerPair L S k).2,fun A=>∑ f∈faces L S A,(towerPair L S k).1 (zeros A f)) = _
    rw [ih]
    apply Prod.ext
    · rfl
    · funext A
      change (∑ f∈LWWReal.faces L S A,LWWReal.towerCount L S (LWWReal.zeros A f) k)=_
      change _ = LWWReal.towerCount L S A (k+2)
      rw [LWWReal.towerCount.eq_def]

theorem towerCount_eq (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(k:ℕ):
    towerCount L S A k=LWWReal.towerCount L S A k := by
  unfold towerCount; rw [towerPair_eq]

theorem lazzaro_wakefield_weiss_problem_4_1
    (M:Matroid E)(v:E→V)(h:Represents M v)(k:ℕ) :
    realChainEvaluation M k=(-1:ℤ)^(k*(M.eRk Set.univ).toNat)*(towerCount (forms v) ⊤ univ k:ℤ) := by
  rw [towerCount_eq]
  change LWWReal.realChainEvaluation M k =
    (-1:ℤ)^(k*(M.eRk Set.univ).toNat)*(LWWReal.towerCount (LWWReal.forms v) ⊤ univ k:ℤ)
  exact LWWReal.lazzaro_wakefield_weiss_problem_4_1 M v h k

#print axioms lazzaro_wakefield_weiss_problem_4_1
end
end LWWRealClaim
