module
public import PurePOVMExtension
public import PurePlan

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Finset Matrix
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {m d n:ℕ}

def actualPosterior {k:ℕ}(M:PhysicalPOVM d k)(ψ:Fin m→Hilbert d)(p:Prior m)
    (y:Fin k):Prior m:=fun i=>actualWeightedBorn M ψ p y i

lemma actualPosterior_eq {k:ℕ}(M:PhysicalPOVM d k)(ψ:Fin m→Hilbert d)(p:Prior m)
    (y:Fin k):actualPosterior M ψ p y=posterior (weightedOfPOVM M ψ p) y := by
  funext i
  exact (weightedOfPOVM_born M ψ p y i).symm

lemma actualPosterior_zero {k:ℕ}(M:PhysicalPOVM d k)(ψ:Fin m→Hilbert d)(y:Fin k):
    actualPosterior M ψ (fun _=>0) y=(fun _=>0) := by
  funext i
  simp [actualPosterior,actualWeightedBorn,scaledSignal]

/-- Actual adaptive finite classical histories of measurements by
positive semidefinite complex matrices summing to the identity.
Every branch uses the literal Born posterior; a new tensor copy is
measured at each step. No quantum register is retained. -/
inductive MatrixPlan {m d:ℕ}(ψ:Fin m→Hilbert d):(N:ℕ)→Prior m→Type
  | done (p):MatrixPlan ψ 0 p
  | branch {N:ℕ}{p:Prior m}{k:ℕ}(M:PhysicalPOVM d k)
      (next:∀y:Fin k,MatrixPlan ψ N (actualPosterior M ψ p y)):MatrixPlan ψ (N+1) p

def matrixTotal {ψ:Fin m→Hilbert d}(φ:Prior m→ℝ):
    {N:ℕ}→{p:Prior m}→MatrixPlan ψ N p→ℝ
  | _,_,.done p=>φ p
  | _,_,@MatrixPlan.branch _ _ _ _ _ k M next=>∑y:Fin k,matrixTotal φ (next y)

lemma matrixTotal_cast {ψ:Fin m→Hilbert d}{N:ℕ}{p q:Prior m}(h:p=q)
    (P:MatrixPlan ψ N p)(φ:Prior m→ℝ):
    matrixTotal φ (h ▸ P)=matrixTotal φ P := by subst q;rfl

lemma total_prior_cast {Γ:Gram m}{N:ℕ}{p q:Prior m}(h:p=q)
    (P:Plan Γ N p)(φ:Prior m→ℝ):
    total φ (h ▸ P)=total φ P := by subst q;rfl

def dummyPOVM (d:ℕ):PhysicalPOVM d 1 where
  effect:=fun _=>1
  positive _:=Matrix.PosSemidef.one
  complete:=by simp

def zeroMatrixPlan (ψ:Fin m→Hilbert d):(N:ℕ)→MatrixPlan ψ N (fun _=>0)
  | 0=>.done _
  | N+1=>.branch (dummyPOVM d) (fun y=>
    (actualPosterior_zero (dummyPOVM d) ψ y).symm ▸ zeroMatrixPlan ψ N)

lemma zeroMatrixPlan_total (ψ:Fin m→Hilbert d)(N:ℕ)
    (φ:Prior m→ℝ)(hφ:φ (fun _=>0)=0):
    matrixTotal φ (zeroMatrixPlan ψ N)=0 := by
  induction N with
  | zero=>exact hφ
  | succ N ih=>
    simp [zeroMatrixPlan,matrixTotal,matrixTotal_cast,ih]

theorem matrixPlan_weighted {ψ:Fin m→Hilbert d}{N:ℕ}{p:Prior m}
    (P:MatrixPlan ψ N p):
    ∃ Q:Plan (actualGram ψ) N p,∀φ:Prior m→ℝ,total φ Q=matrixTotal φ P := by
  classical
  induction P with
  | done p=>exact ⟨.done p,fun _=>rfl⟩
  | @branch N p k M next ih=>
    let B:=weightedOfPOVM M ψ p
    choose Q hQ using ih
    let children:∀y:Fin B.outcomes,Plan (actualGram ψ) N (posterior B y):=
      fun y=>actualPosterior_eq M ψ p y ▸ Q y
    refine ⟨.branch B children,?_⟩
    intro φ
    change (∑y:Fin k,total φ (children y))=∑y:Fin k,matrixTotal φ (next y)
    apply sum_congr rfl
    intro y _
    simpa only [children,total_prior_cast] using hQ y φ

theorem weightedPlan_matrix {ψ:Fin m→Hilbert d}{N:ℕ}{p:Prior m}
    (P:Plan (actualGram ψ) N p):
    ∃ Q:MatrixPlan ψ N p,∀φ:Prior m→ℝ,φ (fun _=>0)=0→matrixTotal φ Q=total φ P := by
  classical
  induction P with
  | done p=>exact ⟨.done p,fun _ _=>rfl⟩
  | @branch N p M next ih=>
    obtain ⟨E,hcompat,hzero⟩:=weightedStep_full_POVM ψ p M
    have he(y:Fin M.outcomes):actualPosterior E ψ p y.castSucc=posterior M y:=funext (hcompat y)
    have hz:actualPosterior E ψ p (Fin.last M.outcomes)=(fun _=>0):=funext hzero
    choose Q hQ using ih
    let children:∀y:Fin (M.outcomes+1),MatrixPlan ψ N (actualPosterior E ψ p y):=
      Fin.lastCases
        (motive:=fun y=>MatrixPlan ψ N (actualPosterior E ψ p y))
        (hz.symm ▸ zeroMatrixPlan ψ N)
        (fun y=> (he y).symm ▸ Q y)
    refine ⟨.branch E children,?_⟩
    intro φ hφ
    change (∑y:Fin (M.outcomes+1),matrixTotal φ (children y))=
      ∑y:Fin M.outcomes,total φ (next y)
    rw [Fin.sum_univ_castSucc]
    simp only [children,Fin.lastCases_castSucc,Fin.lastCases_last,matrixTotal_cast,
      zeroMatrixPlan_total ψ N φ hφ,add_zero]
    exact sum_congr rfl (fun y _=>hQ y φ hφ)

#print axioms matrixPlan_weighted
#print axioms weightedPlan_matrix
end PurePrefactor
end
