module
public import UnanimousQutritLower
public import UnanimousQuantumUpper

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

def paddedMat {n d k:ℕ}(A:LocalMatrices n d 3)(i:Fin n)(x:Bool)(a:Fin k):Mat d := 
  if ha:a.val < 3 then A.mat i x ⟨a.val,ha⟩ else 0

/-- Enlarge the reported output alphabet of actual local qutrit
PVMs by zero projections, without changing the physical dimension. -/
def LocalMatrices.pad {n d k:ℕ}(A:LocalMatrices n d 3)(hk:3 ≤ k):LocalMatrices n d k where
  mat := paddedMat A
  sym i x a s t := by
    unfold paddedMat
    split_ifs
    · exact A.sym _ _ _ _ _
    · rfl
  idem i x a := by
    unfold paddedMat
    split_ifs
    · exact A.idem _ _ _
    · simp
  ortho i x a b hab := by
    unfold paddedMat
    split_ifs with ha hb
    · apply A.ortho
      intro h
      exact hab (Fin.ext (congrArg (fun x:Fin 3 => x.val) h))
    · simp
    · simp
    · simp
  complete i x := by
    classical
    let f:Fin 3 → Fin k := Fin.castLE hk
    let S:Finset (Fin k) := Finset.univ.image f
    have he:(∑ a:Fin k,paddedMat A i x a)=∑ a∈S,paddedMat A i x a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a ha hnot
      unfold paddedMat
      apply dite_eq_right
      intro hh
      exact hnot (Finset.mem_image.mpr ⟨⟨a.val,hh⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    rw [he]
    unfold S
    rw [Finset.sum_image (g:=f) (fun a _ b _ h => Fin.ext (congrArg (fun x:Fin k => x.val) h))]
    have hf(a:Fin 3):paddedMat A i x (f a)=A.mat i x a := by
      unfold paddedMat
      rw [dite_eq_left (show (f a).val < 3 from a.isLt)]
      rfl
    simp_rw [hf]
    exact A.complete i x

lemma padded_model_prob {n d k:ℕ}(A:LocalMatrices n d 3)(hk:3 ≤ k)(ψ:Space n d)(hψ:‖ψ‖=1)
    (x:Input n)(z:Word n k):
    ((A.pad hk).model ψ hψ).prob x z=padProbability hk ((A.model ψ hψ).prob x) z := by
  classical
  unfold padProbability
  by_cases hz:∀ i,(z i).val < 3
  · rw [dite_eq_left hz]
    unfold PVMModel.prob PVMModel.event
    apply congrArg (fun w:Space n d => ‖w‖^2)
    apply applyList_congr
    intro i hi
    unfold PVMModel.ops
    change locMat i (paddedMat A i (x i) (z i))=locMat i (A.mat i (x i) ⟨(z i).val,hz i⟩)
    rw [paddedMat,dite_eq_left (hz i)]
  · rw [dite_eq_right hz]
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    unfold PVMModel.prob
    rw [PVMModel.event_omit _ _ _ i]
    change ‖locMat i (paddedMat A i (x i) (z i)) _‖^2=0
    rw [paddedMat,dite_eq_right (Nat.not_lt.mpr hi),loc_zero,norm_zero,zero_pow (by decide)]

theorem qutrit_violation_all_outputs {n k:ℕ}(hn:3 ≤ n)(ho:n%2=1)(hk:3 ≤ k):
    ∃ Q:PVMModel (Space n 3) n k,1 < score Q.behavior := by
  obtain ⟨ψ,hψ,hscore⟩ := qutrit_physical_violation hn ho
  let A := reflectionMatrices n (qphi n) (qphi_unit (by omega))
  let Q := (A.pad hk).model ψ hψ
  refine ⟨Q,?_⟩
  have he:score Q.behavior=score (A.model ψ hψ).behavior := by
    unfold score diag
    simp_rw [show ∀ x z,Q.behavior.prob x z=padProbability hk ((A.model ψ hψ).behavior.prob x) z from
      fun x z => padded_model_prob A hk ψ hψ x z]
    have hf(x:Input n):(∑ a:Fin k,padProbability hk ((A.model ψ hψ).behavior.prob x)
      (fun _ => a))=∑ a:Fin 3,(A.model ψ hψ).behavior.prob x (fun _ => a) := 
      pad_diag (by omega) hk (A.model ψ hψ).behavior x
    simp_rw [hf]
  rw [he]
  exact hscore

/-- The complete finite-dimensional strict hierarchy at all odd
party counts and all output counts >=3, with the actual qutrit
witness, exact full subset-NS maximum, and dimension-independent
upper bound for actual commuting projective measurements. -/
theorem full_odd_hierarchy {m k:ℕ}(hm:0 < m)(hk:3 ≤ k):
    (∀ f:Fin (2*m+1) → Bool → Fin k,score (detBehavior f) ≤ 1) ∧
    (∃ f:Fin (2*m+1) → Bool → Fin k,score (detBehavior f)=1) ∧
    (∃ Q:PVMModel (Space (2*m+1) 3) (2*m+1) k,1 < score Q.behavior) ∧
    (∃ P:Behavior (2*m+1) k,score P=ceiling m) ∧
    (∀ P:Behavior (2*m+1) k,score P ≤ ceiling m)  :=  by
  obtain ⟨hn1,hn2⟩ := odd_ns_exact hm hk
  exact ⟨local_odd_upper,odd_local_attains hm hk,
    qutrit_violation_all_outputs (by omega) (by omega) hk,hn1,hn2⟩

#print axioms qutrit_violation_all_outputs
#print axioms full_odd_hierarchy
end UnanimousNS
