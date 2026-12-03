import EntropyRevealScalarWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V A B:Type} [Fintype Ω] [Fintype U] [Fintype V] [Fintype A] [Fintype B]

/-- Exact finite disintegration of any joint push along the first coordinate. -/
theorem joint_given_attach (P:Law Ω) (u:Ω→U) (x:Ω→A):
    joint P x u=attachLaw (push P u) (fun v=>push (givenLaw P u v) x):=by
  apply Law.ext_mass
  funext va
  obtain ⟨v,a⟩:=va
  unfold joint
  simp only [push_mass,pushMass,Prod.mk.injEq,attachLaw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hx:x ω=a
  · simp [hx]
    exact (given_weighted_mass P u v ω).symm
  · simp [hx]

theorem H_attach (P:Law A) (K:A→Law B):
    H (attachLaw P K)=H P+∑ a,P.mass a*H (K a):=by
  have h:=H_chain (attachLaw P K)
  rw [attach_left] at h
  have hh:=CE_attach P K
  unfold CE at hh
  rw [attach_left] at hh
  linarith

/-- Conditional entropy disintegrates exactly on an additional finite variable. -/
theorem condH_disintegrate (P:Law Ω) (x:Ω→A) (d:Ω→V) (u:Ω→U):
    condH P x (fun ω=>(u ω,d ω))=
      ∑ v,(push P u).mass v*condH (givenLaw P u v) x d:=by
  have hJ:joint P x (fun ω=>(u ω,d ω))=
      push (joint P (fun ω=>(d ω,x ω)) u) (fun z=>((z.1,z.2.1),z.2.2)):=by
    unfold joint;rw [push_comp];rfl
  have hi:Function.Injective (fun z:U×(V×A)=>((z.1,z.2.1),z.2.2)):=by
    rintro ⟨u,d,a⟩ ⟨u',d',a'⟩ hh
    simp only [Prod.mk.injEq] at hh
    rcases hh with ⟨⟨hu,hd⟩,ha⟩
    subst u';subst d';subst a';rfl
  have hp:push P (fun ω=>(u ω,d ω))=joint P d u:=rfl
  rw [condH_eq_sub,hJ,H_push_inj _ hi,hp,joint_given_attach P u (fun ω=>(d ω,x ω)),
    joint_given_attach P u d,H_attach,H_attach]
  simp_rw [condH_eq_sub,joint]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

theorem given_active_condMass (P:Law Ω) (u:Ω→U) (x:Ω→A) (v:U) (a:A)
    (hv:(push P u).mass v≠0):
    (push (givenLaw P u v) x).mass a=condMass (joint P x u) v a:=by
  have h:=congrArg (fun W:Law (U×A)=>W.mass (v,a)) (joint_given_attach P u x)
  change (joint P x u).mass (v,a)=(push P u).mass v*(push (givenLaw P u v) x).mass a at h
  have hh:=cond_factor (joint P x u) v a
  rw [joint_left] at hh
  rw [h] at hh
  exact mul_left_cancel₀ hv hh

theorem given_native_mean (P:Law Ω) (u:Ω→U) (x:Ω→Bool) (v:U)
    (hv:(push P u).mass v≠0):
    (push (givenLaw P u v) x).mass false=condMass (joint P x u) v false:=
  given_active_condMass P u x v false hv

theorem given_law_refine (P:Law Ω) (u:Ω→U) (d:Ω→V) (v:U) (z:V)
    (_hv:(push P u).mass v≠0):
    (push P (fun ω=>(u ω,d ω))).mass (v,z) =
      (push P u).mass v*(push (givenLaw P u v) d).mass z:=by
  exact congrArg (fun W:Law (U×V)=>W.mass (v,z)) (joint_given_attach P u d)

theorem given_push_mean (P:Law Ω) (u:Ω→U) (x:Ω→A) (a:A):
    ∑ v,(push P u).mass v*(push (givenLaw P u v) x).mass a=(push P x).mass a:=by
  have h:=joint_given_attach P u x
  have hh:=congrArg (fun W:Law (U×A)=>(rightMarg W).mass a) h
  rw [joint_right] at hh
  exact hh.symm

#print axioms joint_given_attach
#print axioms condH_disintegrate
#print axioms given_active_condMass
end FranklEntropy
