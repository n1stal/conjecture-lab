import EntropyRevealCouplingWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U D:Type} [Fintype Ω] [Fintype U] [Fintype D]

def localProb (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (a:U):ℝ:=
  condMass (joint P x u) a false

def posteriorLaw (P:Law Ω) (u:Ω→U) (d:Ω→D) (a:U):Law D:=
  push (givenLaw P u a) d

def posteriorProb (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a:U) (v:D):ℝ:=
  condMass (joint (givenLaw P u a) x d) v false

def localInfo (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a:U):ℝ:=
  Real.binEntropy (localProb P x u a)-meanH (posteriorLaw P u d a) (posteriorProb P x u d a)

theorem localProb_bounds (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (a:U):
    0≤localProb P x u a ∧ localProb P x u a≤1:=
  ⟨cond_nonneg _ _ _,cond_le_one _ _ _⟩

theorem posteriorProb_bounds (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a:U) (v:D):
    0≤posteriorProb P x u d a v ∧ posteriorProb P x u d a v≤1:=
  ⟨cond_nonneg _ _ _,cond_le_one _ _ _⟩

theorem posterior_mean (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a:U)
    (ha:(push P u).mass a≠0):
    ∑ v,(posteriorLaw P u d a).mass v*posteriorProb P x u d a v=
      localProb P x u a:=by
  let R:=givenLaw P u a
  change (∑ v,(push R d).mass v*condMass (joint R x d) v false)=_
  rw [←joint_left R x d]
  simp_rw [←cond_factor]
  have h:(∑ v,(joint R x d).mass (v,false))=(push R x).mass false:=by
    change (rightMarg (joint R x d)).mass false=_
    rw [joint_right]
  rw [h]
  exact given_active_condMass P u x a false ha

theorem localInfo_bounds (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a:U)
    (ha:(push P u).mass a≠0):
    0≤localInfo P x u d a ∧ localInfo P x u d a≤Real.binEntropy (localProb P x u a):=by
  let W:=posteriorLaw P u d a
  let s:=posteriorProb P x u d a
  let q:=localProb P x u a
  have hmean:(∑ v,W.mass v*s v)=q:=posterior_mean P x u d a ha
  have hq:=localProb_bounds P x u a
  have hs:=posteriorProb_bounds P x u d a
  constructor
  · unfold localInfo meanH
    change 0≤Real.binEntropy q-∑ v,W.mass v*Real.binEntropy (s v)
    rw [←binKL_mixture W s q hmean]
    apply Finset.sum_nonneg
    intro v _
    by_cases hv:W.mass v=0
    · simp [hv]
    · have hv':0<W.mass v:=lt_of_le_of_ne (W.nonneg v) (Ne.symm hv)
      exact mul_nonneg (W.nonneg v) (binKL_nonneg (hs v).1 (hs v).2 hq.1 hq.2
        (fun hh=>mean_zero_point (fun v=>(hs v).1) (hmean.trans hh) v hv')
        (fun hh=>mean_one_point (fun v=>(hs v).2) (hmean.trans hh) v hv'))
  · unfold localInfo meanH
    apply sub_le_self
    exact Finset.sum_nonneg (fun v _=>mul_nonneg (W.nonneg v) (Real.binEntropy_nonneg (hs v).1 (hs v).2))

theorem localInfo_total (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D):
    ∑ a,(push P u).mass a*localInfo P x u d a=
      condH P x u-condH P x (fun ω=>(u ω,d ω)):=
  (condH_refine_loss P x u d).symm

/-- Pointwise bound on the actual history-conditioned reveal cost, for independent
copies of any original finite law and arbitrary side variable. -/
theorem native_reveal_erasure (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a b:U)
    (ha:(push P u).mass a≠0) (hb:(push P u).mass b≠0):
    Real.binEntropy (localProb P x u a*localProb P x u b)-
      pairH (posteriorLaw P u d a) (posteriorLaw P u d b)
        (posteriorProb P x u d a) (posteriorProb P x u d b)≤
      localProb P x u b*localInfo P x u d a+localProb P x u a*localInfo P x u d b:=by
  have hpa:=localProb_bounds P x u a
  have hpb:=localProb_bounds P x u b
  have hsa:=posteriorProb_bounds P x u d a
  have hsb:=posteriorProb_bounds P x u d b
  exact reveal_erasure_scalar _ _ _ _ _ _
    (fun v=>(hsa v).1) (fun v=>(hsa v).2) (fun v=>(hsb v).1) (fun v=>(hsb v).2)
    hpa.1 hpa.2 hpb.1 hpb.2 (posterior_mean P x u d a ha) (posterior_mean P x u d b hb)

theorem native_reveal_tangent (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→D) (a b:U)
    (ha:(push P u).mass a≠0) (hb:(push P u).mass b≠0) (AA BB:ℝ)
    (hker:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→
      (AA*t+BB)*Real.binEntropy s+(AA*s+BB)*Real.binEntropy t≤Real.binEntropy (s*t)):
    Real.binEntropy (localProb P x u a*localProb P x u b)-
      pairH (posteriorLaw P u d a) (posteriorLaw P u d b)
        (posteriorProb P x u d a) (posteriorProb P x u d b)≤
      (AA*localProb P x u b+BB)*localInfo P x u d a+
      (AA*localProb P x u a+BB)*localInfo P x u d b+
      (Real.binEntropy (localProb P x u a*localProb P x u b)-
       (AA*localProb P x u b+BB)*Real.binEntropy (localProb P x u a)-
       (AA*localProb P x u a+BB)*Real.binEntropy (localProb P x u b)):=by
  have hsa:=posteriorProb_bounds P x u d a
  have hsb:=posteriorProb_bounds P x u d b
  exact reveal_tangent_scalar _ _ _ _ _ _ _ _
    (fun v=>(hsa v).1) (fun v=>(hsa v).2) (fun v=>(hsb v).1) (fun v=>(hsb v).2)
    (posterior_mean P x u d a ha) (posterior_mean P x u d b hb) hker

#print axioms posterior_mean
#print axioms localInfo_bounds
#print axioms native_reveal_erasure
#print axioms native_reveal_tangent
end FranklEntropy
