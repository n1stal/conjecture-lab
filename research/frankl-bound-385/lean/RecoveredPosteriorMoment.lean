import RecoveredPhysicalCut
import EntropyRefinedGivenWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V A B:Type}[Fintype Ω][Fintype U][Fintype V][Fintype A][Fintype B]

def posteriorMoment(P:Law Ω)(x:Ω→Bool)(u:Ω→U)(f:ℝ→ℝ):ℝ:=
  ∑a,(push P u).mass a*f (localProb P x u a)

theorem localProb_injective_signal (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(e:U→V)
    (he:Function.Injective e)(a:U):
    localProb P x (e∘u) (e a)=localProb P x u a:=by
  have J:joint P x (e∘u)=push (joint P x u) (fun ab=>(e ab.1,ab.2)):=by
    unfold joint
    rw [push_comp]
    rfl
  have hi:Function.Injective (fun ab:U×Bool=>(e ab.1,ab.2)):=by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (he (congrArg (fun z:V×Bool=>z.1) h)) (congrArg (fun z:V×Bool=>z.2) h)
  unfold localProb condMass
  rw [joint_left,joint_left,J]
  have h1:(push (joint P x u) (fun ab=>(e ab.1,ab.2))).mass (e a,false)=(joint P x u).mass (a,false):=
    pushMass_at_inj _ hi (a,false)
  have h2:(push P (e∘u)).mass (e a)=(push P u).mass a:=by
    rw [←push_comp]
    exact pushMass_at_inj _ he a
  rw [h1,h2]

theorem posteriorMoment_injective_signal (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(e:U→V)
    (he:Function.Injective e)(f:ℝ→ℝ):
    posteriorMoment P x (e∘u) f=posteriorMoment P x u f:=by
  unfold posteriorMoment
  rw [←push_comp]
  simp only [push_mass]
  rw [sum_pushMass_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [localProb_injective_signal P x u e he]
  rfl

theorem posteriorMoment_push (P:Law Ω)(g:Ω→A)(x:A→Bool)(u:A→U)(f:ℝ→ℝ):
    posteriorMoment (push P g) x u f=posteriorMoment P (x∘g) (u∘g) f:=by
  unfold posteriorMoment
  rw [push_comp]
  have J:joint (push P g) x u=joint P (x∘g) (u∘g):=by
    unfold joint
    rw [push_comp]
    rfl
  simp only [localProb,J]

theorem posteriorMoment_disintegrate (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(f:ℝ→ℝ):
    (∑v,(push P d).mass v*posteriorMoment (givenLaw P d v) x u f)=
      posteriorMoment P x (fun ω=>(u ω,d ω)) f:=by
  unfold posteriorMoment
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv:(push P d).mass v=0
  · rw [←given_refine_marg_mass P d u v a,hv,zero_mul,zero_mul,zero_mul]
  · rw [given_refine_localProb P d u x v a hv,given_refine_marg_mass]

theorem posteriorMoment_disintegrate_coarse (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)
    (e:U→V)(he:d=e∘u)(f:ℝ→ℝ):
    (∑v,(push P d).mass v*posteriorMoment (givenLaw P d v) x u f)=
      posteriorMoment P x u f:=by
  rw [posteriorMoment_disintegrate]
  rw [he,show (fun ω=>(u ω,(e∘u) ω))=(fun a=>(a,e a))∘u from rfl]
  apply posteriorMoment_injective_signal
  exact fun a b h=>congrArg Prod.fst h

theorem posteriorMoment_square_fibre (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)
    (e:U→V)(he:d=e∘u)(f:ℝ→ℝ):
    (posteriorMoment P x u f)^2≤
      ∑v,(push P d).mass v*(posteriorMoment (givenLaw P d v) x u f)^2:=by
  rw [←posteriorMoment_disintegrate_coarse P x u d e he]
  exact square_mean_le_mean_square _ _

theorem nativeFeatureMean_as_moment {r:ℕ}(P:Law Ω)(g:Ω→Fin r→Bool)(i:Fin r)(f:ℝ→ℝ):
    nativeFeatureMean (push P g) i f=posteriorMoment P (bit g i) (history g i) f:=by
  change posteriorMoment (push P g) (bit id i) (history id i) f=_
  rw [posteriorMoment_push]
  rfl

theorem posteriorMoment_entropy (P:Law Ω)(x:Ω→Bool)(u:Ω→U):
    posteriorMoment P x u binEntropy=condH P x u:=by
  rw [native_conditional_entropy]
  rfl

theorem posteriorMoment_mean (P:Law Ω)(x:Ω→Bool)(u:Ω→U):
    posteriorMoment P x u id=(push P x).mass false:=by
  unfold posteriorMoment localProb
  have hJ:=joint_right P x u
  rw [←hJ]
  change (∑a,(push P u).mass a*condMass (joint P x u) a false)=∑a,(joint P x u).mass (a,false)
  rw [←joint_left P x u]
  simp_rw [←cond_factor]

theorem traceMean_eq_local (P:Law Ω)(x:Ω→Bool)(d:Ω→V)(v:V)(hv:(push P d).mass v≠0):
    (push (givenLaw P d v) x).mass false=localProb P x d v:=
  given_active_condMass _ _ _ _ _ hv

#print axioms posteriorMoment_injective_signal
#print axioms posteriorMoment_disintegrate_coarse
#print axioms posteriorMoment_square_fibre
#print axioms nativeFeatureMean_as_moment
#print axioms posteriorMoment_mean
end FranklEntropy
