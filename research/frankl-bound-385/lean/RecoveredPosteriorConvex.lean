import RecoveredPosteriorMoment
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type}[Fintype Ω][Fintype U][Fintype V]

theorem posteriorMoment_refine (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(e:U→V)
    (f:ℝ→ℝ)(hf:ConvexOn ℝ (Set.Icc 0 1) f):
    posteriorMoment P x (e∘u) f≤posteriorMoment P x u f:=by
  let R:=joint P x u
  let W:=coarsen R e
  have hrow(v:V):(leftMarg W).mass v*f (condMass W v false)≤
      ∑a,fiberMass R e v a*f (condMass R a false):=by
    have he:(∑a,fiberMass R e v a*f (condMass R a false))=
        (leftMarg W).mass v*∑a,fiberWeight R e v a*f (condMass R a false):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [←mul_assoc,fiber_factor]
    rw [he]
    by_cases hv:(leftMarg W).mass v=0
    · simp [hv]
    · rw [show condMass W v false=∑a,fiberWeight R e v a*condMass R a false from cond_coarsen_mix R e v false]
      apply mul_le_mul_of_nonneg_left _ ((leftMarg W).nonneg v)
      have H:=hf.map_sum_le (t:=Finset.univ) (w:=fiberWeight R e v)
        (p:=fun a=>condMass R a false)
        (fun a _=>fiber_weight_nonneg R e v a) (fiber_weight_total R e v hv)
        (fun a _=>⟨cond_nonneg R a false,cond_le_one R a false⟩)
      simpa only [smul_eq_mul] using H
  have hsum:(∑v,∑a,fiberMass R e v a*f (condMass R a false))=
      ∑a,(leftMarg R).mass a*f (condMass R a false):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp [fiberMass,←Finset.sum_mul]
  unfold posteriorMoment localProb
  rw [←joint_left P x (e∘u),←joint_left P x u,joint_coarsen]
  change (∑v,(leftMarg W).mass v*f (condMass W v false))≤∑a,(leftMarg R).mass a*f (condMass R a false)
  rw [←hsum]
  exact Finset.sum_le_sum (fun v _=>hrow v)

theorem localProb_forced (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(e:U→Bool)
    (he:∀ω,P.mass ω≠0→x ω=e (u ω))(a:U)(ha:(push P u).mass a≠0):
    localProb P x u a=if e a=false then 1 else 0:=by
  have hz(b:Bool)(hb:b≠e a):(joint P x u).mass (a,b)=0:=by
    unfold joint
    simp only [push_mass,pushMass,Prod.mk.injEq]
    apply Finset.sum_eq_zero
    intro ω _
    by_cases h:P.mass ω=0
    · simp [h]
    · by_cases hu:u ω=a
      · have H:x ω≠b:=by rw [he ω h,hu];exact Ne.symm hb
        simp [H]
      · simp [hu]
  have hc(b:Bool)(hb:b≠e a):condMass (joint P x u) a b=0:=by
    unfold condMass
    rw [hz b hb,zero_div]
  have H:=cond_total (joint P x u) a (by rwa [joint_left])
  rw [Fintype.sum_bool] at H
  unfold localProb
  cases Hbit:e a
  · have h:=hc true (by simp [Hbit])
    simp [Hbit]
    linarith only [H,h]
  · have h:=hc false (by simp [Hbit])
    simp [Hbit,h]

theorem posteriorMoment_forced_zero (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(e:U→Bool)
    (he:∀ω,P.mass ω≠0→x ω=e (u ω))(f:ℝ→ℝ)(h0:f 0=0)(h1:f 1=0):
    posteriorMoment P x u f=0:=by
  unfold posteriorMoment
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha:(push P u).mass a=0
  · rw [ha,zero_mul]
  · rw [localProb_forced P x u e he a ha]
    cases h:e a <;> simp [h,h0,h1]

#print axioms posteriorMoment_refine
#print axioms posteriorMoment_forced_zero
end FranklEntropy
