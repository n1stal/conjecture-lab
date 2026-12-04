module
public import UnanimousComplex

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- Literal finite shared-randomness model. For a finite measurement
and output scenario every local law can be expressed in this form,
by grouping the deterministic response functions induced by all
local random tapes. -/
def localMixture {I:Type*}[Fintype I]{n k:ℕ}
    (w:I → ℝ)(hw:∀ i,0 ≤ w i)(hnorm:∑ i,w i=1)
    (f:I → Fin n → Bool → Fin k):Behavior n k where
  prob x z := ∑ i,w i*detProb (f i) x z
  nonneg x z := Finset.sum_nonneg (fun i hi =>
    mul_nonneg (hw i) ((detBehavior (f i)).nonneg x z))
  norm x := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,show ∀ i,(∑ z,detProb (f i) x z)=1 from
      fun i => (detBehavior (f i)).norm x,mul_one]
    exact hnorm
  ns j x z := by
    calc
      (∑ a:Fin k,∑ i,w i*detProb (f i) x (Function.update z j a)) =
          ∑ i,w i*(∑ a:Fin k,detProb (f i) x (Function.update z j a)) := by
        rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
      _ = ∑ i,w i*(∑ a:Fin k,detProb (f i) (flip j x) (Function.update z j a)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show (∑ a:Fin k,detProb (f i) x (Function.update z j a))=
              ∑ a:Fin k,detProb (f i) (flip j x) (Function.update z j a) from
              (detBehavior (f i)).ns j x z]
      _ = _ := by simp_rw [Finset.mul_sum];rw [Finset.sum_comm]

lemma localMixture_score {I:Type*}[Fintype I]{n k:ℕ}
    (w:I → ℝ)(hw:∀ i,0 ≤ w i)(hnorm:∑ i,w i=1)
    (f:I → Fin n → Bool → Fin k):
    score (localMixture w hw hnorm f)=∑ i,w i*score (detBehavior (f i)) := by
  unfold score diag
  change (∑ x:Input n,paritySign x*(∑ a:Fin k,∑ i,w i*detProb (f i) x (constant a)))=
    ∑ i,w i*(∑ x:Input n,paritySign x*(∑ a:Fin k,detProb (f i) x (constant a)))
  simp_rw [Finset.mul_sum]
  have hh(x:Input n):(∑ a:Fin k,∑ i,paritySign x*(w i*detProb (f i) x (constant a)))=
      ∑ i,∑ a:Fin k,w i*(paritySign x*detProb (f i) x (constant a)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro a ha
    ring
  simp_rw [hh]
  rw [Finset.sum_comm]

theorem local_mixture_odd_upper {I:Type*}[Fintype I]{m k:ℕ}
    (w:I → ℝ)(hw:∀ i,0 ≤ w i)(hnorm:∑ i,w i=1)
    (f:I → Fin (2*m+1) → Bool → Fin k):
    score (localMixture w hw hnorm f) ≤ 1 := by
  rw [localMixture_score]
  calc
    _ ≤ ∑ i,w i*1 := Finset.sum_le_sum
      (fun i hi => mul_le_mul_of_nonneg_left (local_odd_upper (f i)) (hw i))
    _ = 1 := by simp [hnorm]

/-- Combined exact odd-party theorem: genuine local maximum 1 (its
deterministic attaining law and all finite convex mixtures), a
literal physical qutrit violation for every reported k >= 3, the exact
full subset-NS maximum, and a strictly smaller universal upper bound
in every complex Hilbert projective model. The latter allows arbitrary
dimension and cross-party commuting projectors, hence in particular
ordinary tensor-local quantum experiments. -/
theorem unanimous_odd_complete {m k:ℕ}(hm:0 < m)(hk:3 ≤ k)
    (H:Type*)[NormedAddCommGroup H][InnerProductSpace ℂ H]:
    (∃ f:Fin (2*m+1) → Bool → Fin k,score (detBehavior f)=1) ∧
    (∀ f:Fin (2*m+1) → Bool → Fin k,score (detBehavior f) ≤ 1) ∧
    (∃ Q:PVMModel (Space (2*m+1) 3) (2*m+1) k,1 < score Q.behavior) ∧
    (∃ P:Behavior (2*m+1) k,score P=ceiling m) ∧
    (∀ P:Behavior (2*m+1) k,score P ≤ ceiling m) ∧
    (∀ Q:ComplexPVM H (2*m+1) k,
      complexScore Q ≤ ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2)) ∧
    (ceiling m*(1-((ceiling m-1)/(ceiling m+coarseK m))^2)<ceiling m) := by
  obtain ⟨hl,ha,hq,hnsa,hns⟩ := full_odd_hierarchy hm hk
  exact ⟨ha,hl,hq,hnsa,hns,complex_quantum_gap hm (by omega),explicit_ceiling_gap hm⟩

/-- Both exact endpoint families of the full NS maximum, and the
odd binary zero identity. -/
theorem unanimous_ns_complete :
    (∀ n k:ℕ,0 < n → n%2=0 → 2 ≤ k →
      (∃ P:Behavior n k,score P=2) ∧ ∀ P:Behavior n k,score P ≤ 2) ∧
    (∀ m k:ℕ,0 < m → 3 ≤ k →
      (∃ P:Behavior (2*m+1) k,score P=ceiling m) ∧
        ∀ P:Behavior (2*m+1) k,score P ≤ ceiling m) ∧
    (∀ m:ℕ,∀ P:Behavior (2*m+1) 2,score P=0) := by
  exact ⟨fun n k => even_ns_exact,fun m k => odd_ns_exact,fun m => odd_binary_zero⟩

#print axioms local_mixture_odd_upper
#print axioms unanimous_odd_complete
#print axioms unanimous_ns_complete
end UnanimousNS
