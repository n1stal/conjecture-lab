module
public import BaxterEchoEndpoint
public import NLFTNativeSequence
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Counterexamples in literal bilateral finite-sequence variables.
The sum is over all integers and the exact transform is the original
ordered product. -/
theorem finite_sequence_echo_counterexamples (R cap:ℝ)(hR:0<R)(hcap:0<cap):
    ∃ F:Laurent,∃ P:LoopPair,ActualFiniteNLFT .compact F P ∧
      Summable (fun k:ℤ=>‖coef F k‖^2) ∧ (∀ k:ℤ,‖coef F k‖<cap) ∧
      R<(∑' k:ℤ,‖coef F k‖) ∧ FiniteOuter P.a ∧ pairNorm P≤centralBound+1 := by
  obtain ⟨L,ho,hc,hm,ha,hn⟩:=finite_echo_counterexamples R cap hR hcap
  refine ⟨nativePotential L,finiteProduct .compact L,⟨L,native_represents L ho,
    fun x hx=>admissible_compact _,rfl⟩,finite_l2_actual _,nativePeak L ho cap hcap hc,?_,ha,hn⟩
  rw [finite_l1_actual,nativePotential_mass L ho]
  exact hm

theorem question2_literal_false :
    ¬∃ C:ℝ,∀ F:Laurent,∀ P:LoopPair,ActualFiniteNLFT .compact F P→
      FiniteOuter P.a→(∑' k:ℤ,‖coef F k‖)≤C*(Wnorm P.a+Wnorm P.b) := by
  rintro ⟨C,hC⟩
  let K:=centralBound+1
  have hK:0<K:=by unfold K;linarith [centralBound_pos]
  obtain ⟨F,P,hP,_,_,hm,ha,hn⟩:=finite_sequence_echo_counterexamples (|C| *K+1) 1 (by positivity) (by norm_num)
  have h:=hC F P hP ha
  change (∑' k:ℤ,‖coef F k‖)≤C*pairNorm P at h
  have hbound:C*pairNorm P≤|C| *K :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pairNorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  linarith

theorem question4_literal_false (cap:ℝ)(hcap:0<cap):
    ¬∃ C:ℝ,∀ F:Laurent,∀ P:LoopPair,ActualFiniteNLFT .compact F P→
      (∀ k:ℤ,‖coef F k‖<cap)→FiniteOuter P.a→(∑' k:ℤ,‖coef F k‖)≤C*Wnorm P.b := by
  rintro ⟨C,hC⟩
  let K:=centralBound+1
  have hK:0<K:=by unfold K;linarith [centralBound_pos]
  obtain ⟨F,P,hP,_,hc,hm,ha,hn⟩:=finite_sequence_echo_counterexamples (|C| *K+1) cap (by positivity) hcap
  have h:=hC F P hP hc ha
  have hb:Wnorm P.b≤K:=by unfold pairNorm at hn;linarith [Wnorm_nonneg P.a]
  have hbound:C*Wnorm P.b≤|C| *K:=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Wnorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  linarith

#print axioms nativePotential_mass
#print axioms finite_sequence_echo_counterexamples
#print axioms question2_literal_false
#print axioms question4_literal_false
end BaxterNLFT
end
