import EntropyRecoveryBoundWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type} [Fintype Ω] [Fintype U] [Fintype V]

/-- Exact chain for a baseline depending only on the coarser variable. -/
theorem KL_coarsen_fixed_gap (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (f:U→V) (q:V→ℝ):
    (∑ a,(push P u).mass a*binKL (localProb P x u a) (q (f a)))=
    (∑ b,(push P (f∘u)).mass b*binKL (localProb P x (f∘u) b) (q b))+
      condH P x (f∘u)-condH P x u:=by
  have h1:=cond_crosscost_expect P x u (q∘f)
  have h2:=cond_crosscost_expect P x (f∘u) q
  have he:(∑ a,(push P u).mass a*binKL (localProb P x u a) (q (f a)))=
        (∑ ω,P.mass ω*bitCrossCost (q (f (u ω))) (x ω))-condH P x u:=by
    change _=(∑ ω,P.mass ω*bitCrossCost ((q∘f) (u ω)) (x ω))-_
    rw [h1,native_conditional_entropy,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold binKL localProb Function.comp
    ring
  have hf:(∑ b,(push P (f∘u)).mass b*binKL (localProb P x (f∘u) b) (q b))=
        (∑ ω,P.mass ω*bitCrossCost (q ((f∘u) ω)) (x ω))-condH P x (f∘u):=by
    rw [h2,native_conditional_entropy,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold binKL localProb
    ring
  rw [he,hf]
  simp only [Function.comp_apply]
  ring

/-- Exact current original-bit/history/status law disintegrated on the
local latent status. -/
theorem latent_reverse_joint {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    joint (latentJoint P M) (fun xd=>xd.1 i) (fun xd=>(history id i xd.1,xd.2 i))=
      attachLaw (attachLaw (histLaw P id i) (fun u=>bern ((M i).pi (native P id i u))
        (status_prob_nonneg (M i) (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
        ((M i).le_one _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _))))
        (fun ud=>statusGivenBit (M i) (native P id i ud.1)
          (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ud.2):=by
  let W:=histLaw P id i
  let s:=native P id i
  let Bn: (Fin i.val→Bool)→Law Bool :=fun u=>bern ((M i).pi (s u))
    (status_prob_nonneg (M i) (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
    ((M i).le_one _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
  let LL: ((Fin i.val→Bool)×Bool)→Law Bool :=fun ud=>
    statusGivenBit (M i) (s ud.1) (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ud.2
  change _=attachLaw (attachLaw W Bn) LL
  have he:joint (latentJoint P M) (fun xd=>xd.1 i) (fun xd=>(history id i xd.1,xd.2 i))=
      push (push (latentJoint P M) (fun xd=>(history id i xd.1,(xd.1 i,xd.2 i))))
        (fun ud=>((ud.1,ud.2.2),ud.2.1)) := by rw [push_comp];rfl
  rw [he,latent_local_joint]
  let f:(Fin i.val→Bool)×(Bool×Bool)→(Fin i.val→Bool)×(Bool×Bool):=fun ud=>(ud.1,Prod.swap ud.2)
  let g:(Fin i.val→Bool)×(Bool×Bool)→((Fin i.val→Bool)×Bool)×Bool:=fun ud=>((ud.1,ud.2.1),ud.2.2)
  have hg:(fun ud:(Fin i.val→Bool)×(Bool×Bool)=>((ud.1,ud.2.2),ud.2.1))=g∘f:=rfl
  rw [hg,←push_comp]
  unfold f
  rw [attach_map_right _ _ Prod.swap]
  simp_rw [localLatent_swap]
  have hh:attachLaw (histLaw P id i) (fun u=>
      attachLaw (bern ((M i).pi (native P id i u)) (status_prob_nonneg (M i) (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
        ((M i).le_one _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _))) (statusGivenBit (M i) (native P id i u) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)))=
      push (attachLaw (attachLaw W Bn) LL) (fun uv=>(uv.1.1,(uv.1.2,uv.2))) := by
    rw [attach_assoc]
  rw [hh,push_comp]
  have hid:g∘(fun uv:((Fin i.val→Bool)×Bool)×Bool=>(uv.1.1,(uv.1.2,uv.2)))=id:=by
    funext uv;cases uv; rfl
  rw [hid,push_id]

#print axioms KL_coarsen_fixed_gap
#print axioms latent_reverse_joint
end FranklEntropy
