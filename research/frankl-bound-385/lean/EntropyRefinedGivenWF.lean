import EntropyKLCoarsenFixedWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V A B:Type} [Fintype Ω] [Fintype U] [Fintype V] [Fintype A] [Fintype B]

theorem given_refine_joint_mass (P:Law Ω) (d:Ω→V) (u:Ω→U) (x:Ω→A)
    (v:V) (a:U) (b:A):
    (push P d).mass v*(joint (givenLaw P d v) x u).mass (a,b)=
      (joint P x (fun ω=>(u ω,d ω))).mass ((a,v),b):=by
  unfold joint
  simp only [push_mass,pushMass,Prod.mk.injEq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hu:u ω=a <;> by_cases hx:x ω=b
  · simp only [hu,hx,true_and,and_true,ite_true]
    exact given_weighted_mass P d v ω
  · simp [hx]
  · simp [hu]
  · simp [hu,hx]

theorem given_refine_marg_mass (P:Law Ω) (d:Ω→V) (u:Ω→U) (v:V) (a:U):
    (push P d).mass v*(push (givenLaw P d v) u).mass a=
      (push P (fun ω=>(u ω,d ω))).mass (a,v):=by
  simp only [push_mass,pushMass,Prod.mk.injEq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hu:u ω=a
  · simp only [hu,true_and,ite_true]
    exact given_weighted_mass P d v ω
  · simp [hu]

theorem given_refine_localProb (P:Law Ω) (d:Ω→V) (u:Ω→U) (x:Ω→Bool)
    (v:V) (a:U) (hv:(push P d).mass v≠0):
    localProb (givenLaw P d v) x u a=localProb P x (fun ω=>(u ω,d ω)) (a,v):=by
  unfold localProb condMass
  rw [joint_left,joint_left,←given_refine_joint_mass P d u x v a false,←given_refine_marg_mass P d u v a]
  rw [mul_div_mul_left _ _ hv]

theorem given_refine_expect (P:Law Ω) (d:Ω→V) (u:Ω→U) (x:Ω→Bool) (q:V→ℝ):
    (∑ v,(push P d).mass v*(∑ a,(push (givenLaw P d v) u).mass a*
        binKL (localProb (givenLaw P d v) x u a) (q v)))=
    ∑ a,∑ v,(push P (fun ω=>(u ω,d ω))).mass (a,v)*
        binKL (localProb P x (fun ω=>(u ω,d ω)) (a,v)) (q v):=by
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro v _
  by_cases hv:(push P d).mass v=0
  · rw [←given_refine_marg_mass P d u v a,hv,zero_mul,zero_mul,zero_mul]
  · rw [given_refine_localProb P d u x v a hv,given_refine_marg_mass]

theorem given_attach_push_right (P:Law A) (K:A→Law B) (a:A) (ha:P.mass a≠0):
    push (givenLaw (attachLaw P K) Prod.fst a) Prod.snd=K a:=by
  apply Law.ext_mass
  funext b
  have h:=given_active_condMass (attachLaw P K) Prod.fst Prod.snd a b (by rwa [←leftMarg_eq_push,attach_left])
  have hJ:joint (attachLaw P K) Prod.snd Prod.fst=attachLaw P K:=by
    unfold joint
    rw [show (fun ab:A×B=>(ab.1,ab.2))=id by funext ab;cases ab;rfl,push_id]
  rw [hJ,condMass,attach_left] at h
  change (push (givenLaw (attachLaw P K) Prod.fst a) Prod.snd).mass b=P.mass a*(K a).mass b/P.mass a at h
  rw [mul_div_cancel_left₀ _ ha] at h
  exact h

#print axioms given_refine_localProb
#print axioms given_refine_expect
#print axioms given_attach_push_right
end FranklEntropy
