import EntropyDisintWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω Ξ U V A B:Type} [Fintype Ω] [Fintype Ξ] [Fintype U] [Fintype V] [Fintype A] [Fintype B]

theorem given_independent_active (P:Law Ω) (Q:Law Ξ) (u:Ω→U) (v:Ξ→V) (a:U) (b:V)
    (ha:(push P u).mass a≠0) (hb:(push Q v).mass b≠0):
    givenLaw (independent P Q) (fun xy=>(u xy.1,v xy.2)) (a,b)=
      independent (givenLaw P u a) (givenLaw Q v b):=by
  apply Law.ext_mass
  funext xy
  obtain ⟨x,y⟩:=xy
  have h:=given_weighted_mass (independent P Q) (fun xy=>(u xy.1,v xy.2)) (a,b) (x,y)
  rw [push_independent] at h
  change ((push P u).mass a*(push Q v).mass b)*
      (givenLaw (independent P Q) (fun xy=>(u xy.1,v xy.2)) (a,b)).mass (x,y)=_ at h
  have hR:((push P u).mass a*(push Q v).mass b)*
      (independent (givenLaw P u a) (givenLaw Q v b)).mass (x,y)=
        if (u x,v y)=(a,b) then (independent P Q).mass (x,y) else 0:=by
    change ((push P u).mass a*(push Q v).mass b)*
      ((givenLaw P u a).mass x*(givenLaw Q v b).mass y)=_
    rw [show ((push P u).mass a*(push Q v).mass b)*
      ((givenLaw P u a).mass x*(givenLaw Q v b).mass y)=
      ((push P u).mass a*(givenLaw P u a).mass x)*((push Q v).mass b*(givenLaw Q v b).mass y) by ring]
    rw [given_weighted_mass,given_weighted_mass]
    by_cases hx:u x=a <;> by_cases hy:v y=b <;> simp [Prod.mk.injEq,hx,hy,independent]
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  by_cases hxy:(u x,v y)=(a,b)
  · rw [ite_eq_left hxy] at h hR
    exact h.trans hR.symm
  · rw [ite_eq_right hxy] at h hR
    exact h.trans hR.symm
/-- The native OR entropy under independent inputs and independent side labels. -/
theorem condH_indep_or (P:Law Ω) (Q:Law Ξ) (x:Ω→Bool) (y:Ξ→Bool) (u:Ω→U) (v:Ξ→V):
    condH (independent P Q) (fun xy=>x xy.1||y xy.2) (fun xy=>(u xy.1,v xy.2))=
      pairH (push P u) (push Q v)
        (fun a=>condMass (joint P x u) a false) (fun b=>condMass (joint Q y v) b false):=by
  have hJ:joint (independent P Q) (fun xy=>x xy.1||y xy.2) (fun xy=>(u xy.1,v xy.2))=
      orJoint (joint P x u) (joint Q y v):=by
    unfold orJoint joint
    rw [←push_independent]
    rw [push_comp]
    rfl
  rw [condH,hJ,CE_orJoint,joint_left,joint_left,pairH]
  simp_rw [Finset.mul_sum,mul_assoc]

/-- Reveal-side entropy exactly written as a double native-history mixture. -/
theorem condH_indep_or_refined (P:Law Ω) (Q:Law Ξ) (x:Ω→Bool) (y:Ξ→Bool)
    (u:Ω→U) (v:Ξ→V) (d:Ω→A) (e:Ξ→B):
    condH (independent P Q) (fun xy=>x xy.1||y xy.2)
      (fun xy=>((u xy.1,v xy.2),(d xy.1,e xy.2)))=
      ∑ a,∑ b,(push P u).mass a*(push Q v).mass b*
        pairH (push (givenLaw P u a) d) (push (givenLaw Q v b) e)
          (fun da=>condMass (joint (givenLaw P u a) x d) da false)
          (fun eb=>condMass (joint (givenLaw Q v b) y e) eb false):=by
  rw [condH_disintegrate,push_independent,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (push P u).mass a*(push Q v).mass b*_=_
  by_cases ha:(push P u).mass a=0
  · rw [ha,zero_mul,zero_mul,zero_mul]
  by_cases hb:(push Q v).mass b=0
  · rw [hb,mul_zero,zero_mul,zero_mul]
  rw [given_independent_active _ _ _ _ _ _ ha hb,condH_indep_or]

/-- A finer native conditional entropy difference is the expected local
posterior entropy loss under the true history law. -/
theorem condH_refine_loss (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (d:Ω→A):
    condH P x u-condH P x (fun ω=>(u ω,d ω)) =
      ∑ a,(push P u).mass a*
        (Real.binEntropy (condMass (joint P x u) a false)-
        meanH (push (givenLaw P u a) d)
          (fun da=>condMass (joint (givenLaw P u a) x d) da false)):=by
  rw [native_conditional_entropy,condH_disintegrate]
  simp_rw [native_conditional_entropy,meanH,mul_sub,Finset.sum_sub_distrib]

#print axioms given_independent_active
#print axioms condH_indep_or
#print axioms condH_indep_or_refined
#print axioms condH_refine_loss
end FranklEntropy
