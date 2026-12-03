import EntropyRevealNativeWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U:Type} [Fintype Ω] [Fintype U]

def bitCrossCost (q:ℝ) (x:Bool):ℝ:=if x then -Real.log (1-q) else -Real.log q

theorem cond_crosscost_expect (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (q:U→ℝ):
    (∑ ω,P.mass ω*bitCrossCost (q (u ω)) (x ω))=
      ∑ v,(push P u).mass v*
        (-(localProb P x u v)*Real.log (q v)-(1-localProb P x u v)*Real.log (1-q v)):=by
  have h:(∑ ω,P.mass ω*bitCrossCost (q (u ω)) (x ω))=
      ∑ z,(joint P x u).mass z*bitCrossCost (q z.1) z.2:=by
    unfold joint
    exact (sum_pushMass_mul P.mass (fun ω=>(u ω,x ω)) (fun z=>bitCrossCost (q z.1) z.2)).symm
  rw [h,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  let R:=joint P x u
  have hl:leftMarg R=push P u:=joint_left _ _ _
  by_cases hv:(push P u).mass v=0
  · have hb:∀b:Bool,R.mass (v,b)=0:=by
      intro b
      have hh:=entry_le_left R v b
      rw [hl,hv] at hh
      exact le_antisymm hh (R.nonneg _)
    change (∑ b,R.mass (v,b)*bitCrossCost (q v) b)=_
    rw [hv,zero_mul]
    simp [hb]
  · have hsum:=cond_total R v (by rwa [hl])
    simp only [Fintype.sum_bool] at hsum
    have htrue:condMass R v true=1-condMass R v false:=by linarith
    change (∑ b,R.mass (v,b)*bitCrossCost (q v) b)=_
    rw [Fintype.sum_bool,cond_factor,cond_factor,hl,htrue]
    unfold localProb bitCrossCost
    simp only [ite_true,Bool.false_eq_true,ite_false]
    change ((push P u).mass v*(1-condMass R v false))*(-Real.log (1-q v))+
      ((push P u).mass v*condMass R v false)*(-Real.log (q v))=_
    ring

theorem classifier_support_zero (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (q:U→ℝ) (v:U)
    (hq:q v=0) (hs:∀ω,P.mass ω≠0→q (u ω)=0→x ω=true):
    localProb P x u v=0:=by
  unfold localProb condMass
  have h:(joint P x u).mass (v,false)=0:=by
    unfold joint
    simp only [push_mass,pushMass,Prod.mk.injEq]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω:P.mass ω=0
    · simp [hω]
    · by_cases hu:u ω=v
      · have hx:=hs ω hω (by rwa [hu])
        simp [hx]
      · simp [hu]
  rw [h,zero_div]

theorem classifier_support_one (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (q:U→ℝ) (v:U)
    (hv:(push P u).mass v≠0) (hq:q v=1) (hs:∀ω,P.mass ω≠0→q (u ω)=1→x ω=false):
    localProb P x u v=1:=by
  let R:=joint P x u
  have h:(joint P x u).mass (v,true)=0:=by
    unfold joint
    simp only [push_mass,pushMass,Prod.mk.injEq]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω:P.mass ω=0
    · simp [hω]
    · by_cases hu:u ω=v
      · have hx:=hs ω hω (by rwa [hu])
        simp [hx]
      · simp [hu]
  have ht:=cond_total R v (by change (leftMarg (joint P x u)).mass v≠0; rwa [joint_left])
  simp only [Fintype.sum_bool] at ht
  have hz:condMass R v true=0:=by unfold condMass;change (joint P x u).mass (v,true)/_=0;rw [h,zero_div]
  change condMass R v false=1
  linarith

/-- Conditional entropy is bounded by any valid finite classifier's log loss,
with boundary predictions allowed only when supported by the actual bit. -/
theorem condH_classifier_upper (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (q:U→ℝ)
    (hq:∀v,0≤q v∧q v≤1)
    (hs0:∀ω,P.mass ω≠0→q (u ω)=0→x ω=true)
    (hs1:∀ω,P.mass ω≠0→q (u ω)=1→x ω=false):
    condH P x u≤∑ ω,P.mass ω*bitCrossCost (q (u ω)) (x ω):=by
  rw [native_conditional_entropy,cond_crosscost_expect]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv:(push P u).mass v=0
  · rw [hv,zero_mul,zero_mul]
  · have hp:=localProb_bounds P x u v
    have h:=binKL_nonneg hp.1 hp.2 (hq v).1 (hq v).2
      (fun h=>classifier_support_zero P x u q v h hs0)
      (fun h=>classifier_support_one P x u q v hv h hs1)
    unfold binKL at h
    have h':Real.binEntropy (localProb P x u v)≤
        -(localProb P x u v)*Real.log (q v)-(1-localProb P x u v)*Real.log (1-q v):=by linarith
    exact mul_le_mul_of_nonneg_left h' ((push P u).nonneg v)

#print axioms cond_crosscost_expect
#print axioms condH_classifier_upper
end FranklEntropy
