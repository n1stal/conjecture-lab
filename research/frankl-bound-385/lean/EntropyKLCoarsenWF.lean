import EntropyClassifierWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type} [Fintype Ω] [Fintype U] [Fintype V]

theorem binKL_self (p:ℝ):binKL p p=0:=by
  unfold binKL Real.binEntropy
  simp only [Real.log_inv]
  ring

theorem bitCrossCost_true_prob (P:Law Ω) (x:Ω→Bool) (u:Ω→U):
    ∑ ω,P.mass ω*bitCrossCost (localProb P x u (u ω)) (x ω)=condH P x u:=by
  rw [cond_crosscost_expect,native_conditional_entropy]
  apply Finset.sum_congr rfl
  intro v _
  have h:=binKL_self (localProb P x u v)
  unfold binKL at h
  change _=(push P u).mass v*Real.binEntropy (localProb P x u v)
  congr 1
  linarith

/-- The binary KL gap arising from forgetting part of a finite history. -/
theorem KL_coarsen_entropy_gap (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (f:U→V):
    ∑ a,(push P u).mass a*binKL (localProb P x u a) (localProb P x (f∘u) (f a))=
      condH P x (f∘u)-condH P x u:=by
  have h:=cond_crosscost_expect P x u (fun a=>localProb P x (f∘u) (f a))
  have hg:∑ ω,P.mass ω*bitCrossCost (localProb P x (f∘u) (f (u ω))) (x ω)=condH P x (f∘u):=
    bitCrossCost_true_prob P x (f∘u)
  rw [hg] at h
  rw [h,native_conditional_entropy,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold binKL localProb
  ring

#print axioms KL_coarsen_entropy_gap
end FranklEntropy
