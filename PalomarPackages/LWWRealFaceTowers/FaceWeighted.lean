module
public import RealArrangement
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem generalized_pair (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(g:Finset E→ℤ) :
    (∑ D∈A.powerset,(-1:ℤ)^D.card*weight L S D*
      (∑ C∈D.powerset,(-1:ℤ)^C.card*g C)) =
    ∑ f∈faces L S A,weight L S (zeros A f)*g (zeros A f) := by
  rw [face_cancellation]
  apply sum_congr rfl
  intro f _
  rw [inner_boolean]
  have hs : (-1:ℤ)^(zeros A f).card * (-1:ℤ)^(zeros A f).card=1 := by
    rw [←pow_add,←two_mul,pow_mul]; norm_num
  calc
    _ = weight L S (zeros A f)*((-1:ℤ)^(zeros A f).card * (-1:ℤ)^(zeros A f).card) * g (zeros A f) := by ring
    _ = _ := by rw [hs,mul_one]

def chainStage (A:Finset E)(b:Finset E→ℤ)(g:Finset E→ℤ):ℤ :=
  ∑ B∈A.powerset,(-1:ℤ)^B.card*b B*g B

/-- List of stage weights is listed from last stage to first stage. -/
def evalWeights (A:Finset E):List (Finset E→ℤ)→ℤ
  | []=>1
  | b::bs=>chainStage A b (fun B=>evalWeights B bs)

def dimWeight (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(t:ℤ)(B:Finset E):ℤ :=
  t^(finrank ℝ (zeroSpace L S B))

/-- Evaluates at (-t₁,-1,...,-tₘ,-1) with t listed in reverse stage order. -/
def pairedWeights (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V):List ℤ→List (Finset E→ℤ)
  | []=>[]
  | t::ts=>weight L S::dimWeight L S (-t)::pairedWeights L S ts

/-- Weighted face choices; each face contributes t to the power of its dimension. -/
def weightedTower (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E):List ℤ→ℤ
  | []=>1
  | t::ts=>∑ f∈faces L S A,dimWeight L S t (zeros A f)*weightedTower L S (zeros A f) ts

theorem paired_eval (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(ts:List ℤ) :
    evalWeights A (pairedWeights L S ts)=weightedTower L S A ts := by
  induction ts generalizing A with
  | nil => rfl
  | cons t ts ih =>
    simp only [pairedWeights,evalWeights,chainStage,weightedTower]
    simp_rw [ih]
    rw [show (∑ B∈A.powerset,(-1:ℤ)^B.card*weight L S B*
      ∑ B_1∈B.powerset,(-1:ℤ)^B_1.card*dimWeight L S (-t) B_1*weightedTower L S B_1 ts)=
      ∑ B∈A.powerset,(-1:ℤ)^B.card*weight L S B*
      ∑ B_1∈B.powerset,(-1:ℤ)^B_1.card*(dimWeight L S (-t) B_1*weightedTower L S B_1 ts) by
        simp only [mul_assoc]]
    rw [generalized_pair]
    apply sum_congr rfl
    intro f _
    unfold dimWeight weight
    rw [←mul_assoc,←mul_pow]
    simp

#print axioms paired_eval
end
end LWWReal
