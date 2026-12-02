module
public import FaceBoolean
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

def chainEval (w:Finset E→ℤ) (A:Finset E) : ℕ→ℤ
  | 0 => 1
  | k+1 => ∑ B∈A.powerset,(-1:ℤ)^B.card*w B*chainEval w B k

def towerCount (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E) : ℕ→ℕ
  | 0 => 1
  | 1 => ((faces L S A).filter (fun f=>zeros A f=∅)).card
  | k+2 => ∑ f∈faces L S A,towerCount L S (zeros A f) k

theorem zeros_subset (A:Finset E)(f:E→Fin 3):zeros A f⊆A := filter_subset _ _

theorem face_cancellation (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(g:Finset E→ℤ) :
    (∑ D∈A.powerset,(-1:ℤ)^D.card*weight L S D*g D)
      = ∑ f∈faces L S A,weight L S (zeros A f)*
         (∑ D∈(zeros A f).powerset,(-1:ℤ)^D.card*g D) := by
  calc
    _ = ∑ D∈A.powerset,∑ f∈faces L S A,
          if D⊆zeros A f then weight L S (zeros A f)*((-1:ℤ)^D.card*g D) else 0 := by
      apply sum_congr rfl
      intro D hD
      rw [←signed_faces_superset L S A D (mem_powerset.mp hD),sum_filter]
      rw [show (-1:ℤ)^D.card*(∑ f∈faces L S A, if D⊆zeros A f then weight L S (zeros A f) else 0)*g D =
        (∑ f∈faces L S A, if D⊆zeros A f then weight L S (zeros A f) else 0)*((-1:ℤ)^D.card*g D) by ring]
      rw [sum_mul]
      apply sum_congr rfl
      intro f _
      by_cases h:D⊆zeros A f <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      have hf : (zeros A f).powerset=A.powerset.filter (fun D=>D⊆zeros A f) := by
        ext D; simp only [mem_powerset,mem_filter]
        exact ⟨fun h=>⟨h.trans (zeros_subset A f),h⟩,fun h=>h.2⟩
      rw [hf,sum_filter,mul_sum]
      apply sum_congr rfl
      intro D _
      by_cases h:D⊆zeros A f <;> simp [h]

theorem chainEval_pair (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(k:ℕ) :
    chainEval (weight L S) A (k+2) = ∑ f∈faces L S A,chainEval (weight L S) (zeros A f) k := by
  rw [chainEval]
  rw [face_cancellation]
  apply sum_congr rfl
  intro f _
  simp only [chainEval]
  rw [inner_boolean]
  -- signs and repeated dimension weights cancel
  calc
    _ = weight L S (zeros A f)*weight L S (zeros A f)*
        (((-1:ℤ)^(zeros A f).card)*((-1:ℤ)^(zeros A f).card))*
        chainEval (weight L S) (zeros A f) k := by ring
    _ = _ := by
      rw [weight_sq,←pow_add,←two_mul,pow_mul]
      norm_num

theorem chainEval_one (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E) :
    chainEval (weight L S) A 1 = (-1:ℤ)^(finrank ℝ S)*(towerCount L S A 1:ℤ) := by
  rw [chainEval,face_cancellation]
  simp only [chainEval]
  simp_rw [mul_one,sum_powerset_neg_one_pow_card]
  rw [towerCount]
  calc
    _ = ∑ f∈faces L S A, if zeros A f=∅ then (-1:ℤ)^(finrank ℝ S) else 0 := by
      apply sum_congr rfl
      intro f _
      by_cases h:zeros A f=∅ <;> simp [h,weight]
      exact congrArg (fun Z:Submodule ℝ V => (-1:ℤ)^(finrank ℝ ↥Z)) (show zeroSpace L S (zeros A f)=S from by rw [h,zeroSpace_empty])
    _ = _ := by
      rw [←sum_filter]
      simp [mul_comm]

theorem chainEval_tower (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(k:ℕ) :
    chainEval (weight L S) A k = (-1:ℤ)^(k*(finrank ℝ S))*(towerCount L S A k:ℤ) := by
  induction k using Nat.twoStepInduction generalizing A with
  | zero => simp [chainEval,towerCount]
  | one => simpa using chainEval_one L S A
  | more k ih _ =>
    rw [chainEval_pair,towerCount]
    simp_rw [ih]
    rw [Nat.cast_sum,←mul_sum]
    have hp : (-1:ℤ)^((k+2)*finrank ℝ S)=(-1:ℤ)^(k*finrank ℝ S) := by
      rw [Nat.add_mul,pow_add,pow_mul]
      norm_num
    rw [hp]

#print axioms chainEval_tower
end
end LWWReal
