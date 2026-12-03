import EntropyLatentProductWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B C Ω:Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype Ω]

/-- A kernel that factors through a pushed first variable commutes with
pushing that first variable. -/
theorem attach_map_left_factors (P:Law A) (f:A→B) (K:B→Law C):
    push (attachLaw P (K∘f)) (fun ac=>(f ac.1,ac.2))=attachLaw (push P f) K := by
  classical
  apply Law.ext_mass
  funext bc
  obtain ⟨b,c⟩:=bc
  simp only [push_mass,pushMass,attachLaw,Fintype.sum_prod_type,Function.comp_apply]
  calc
    (∑ a,∑ c',if (f a,c')=(b,c) then P.mass a*(K (f a)).mass c' else 0)=
        ∑ a,if f a=b then P.mass a*(K b).mass c else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha:f a=b
      · simp [Prod.mk.injEq,ha]
      · simp [Prod.mk.injEq,ha]
    _=(∑ a,if f a=b then P.mass a else 0)*(K b).mass c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all

theorem attach_assoc (P:Law A) (K:A→Law B) (L:A×B→Law C):
    push (attachLaw (attachLaw P K) L) (fun abc=>(abc.1.1,(abc.1.2,abc.2)))=
      attachLaw P (fun a=>attachLaw (K a) (fun b=>L (a,b))) := by
  let f:((A×B)×C)→A×(B×C):=fun abc=>(abc.1.1,(abc.1.2,abc.2))
  have hf:Function.Injective f := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
    simp [f,Prod.mk.injEq] at h
    rcases h with ⟨ha,hb,hc⟩
    subst a';subst b';subst c';rfl
  apply Law.ext_mass
  funext abc
  obtain ⟨a,b,c⟩:=abc
  change pushMass (attachLaw (attachLaw P K) L).mass f (f ((a,b),c))=_
  rw [pushMass_at_inj _ hf]
  simp [attachLaw]
  ring

def localLatentKernel (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):Law (Bool×Bool) :=
  attachLaw (bern s hs ht) (latentBitLaw M s hs ht)

theorem localLatent_mass_ff (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (localLatentKernel M s hs ht).mass (false,false)=s := by
  simp [localLatentKernel,attachLaw,latentBitLaw,latentPosterior]

theorem localLatent_mass_ft (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (localLatentKernel M s hs ht).mass (false,true)=0 := by
  simp [localLatentKernel,attachLaw,latentBitLaw,latentPosterior]

theorem localLatent_mass_tf (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (localLatentKernel M s hs ht).mass (true,false)=M.pi s-s := by
  have h:=latentPosterior_mean M s hs ht
  rw [show latentPosterior M s false=1 by simp [latentPosterior]] at h
  change (1-s)*latentPosterior M s true=M.pi s-s
  linarith

theorem localLatent_mass_tt (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (localLatentKernel M s hs ht).mass (true,true)=1-M.pi s := by
  have h:=localLatent_mass_tf M s hs ht
  change (1-s)*latentPosterior M s true=M.pi s-s at h
  change (1-s)*(1-latentPosterior M s true)=1-M.pi s
  nlinarith

theorem localLatent_right (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    rightMarg (localLatentKernel M s hs ht)=bern (M.pi s)
      (hs.trans (M.ge_self s hs ht)) (M.le_one s hs ht) := by
  apply Law.ext_mass
  funext b
  cases b <;> simp only [rightMarg,Fintype.sum_bool,bern_false,bern_true,
    localLatent_mass_ff,localLatent_mass_ft,localLatent_mass_tf,localLatent_mass_tt] <;> ring

/-- Actual joint distribution of history, current true bit, and current
latent bit agrees exactly with the native three-cell law. -/
theorem latent_local_joint {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    push (latentJoint P M) (fun xd=>(history id i xd.1,(xd.1 i,xd.2 i)))=
      attachLaw (histLaw P id i) (fun u=>localLatentKernel (M i) (native P id i u)
        (native_nonneg _ _ _ _) (native_le_one _ _ _ _)) := by
  let f:(Fin n→Bool)×(Fin n→Bool)→(Fin n→Bool)×Bool:=fun xd=>(xd.1,xd.2 i)
  let g:(Fin n→Bool)×Bool→(Fin i.val→Bool)×(Bool×Bool):=fun xb=>(history id i xb.1,(xb.1 i,xb.2))
  have he:(fun xd:(Fin n→Bool)×(Fin n→Bool)=>(history id i xd.1,(xd.1 i,xd.2 i)))=g∘f:=rfl
  rw [he,←push_comp]
  unfold f latentJoint
  rw [attach_map_right P (latentLabelLaw P M) (fun d:Fin n→Bool=>d i)]
  simp_rw [latentLabel_coordinate]
  let l:(Fin i.val→Bool)×Bool→Law Bool:=fun ub=>latentBitLaw (M i) (native P id i ub.1)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ub.2
  let k:(Fin n→Bool)→(Fin i.val→Bool)×Bool:=fun x=>(history id i x,x i)
  change push (attachLaw P (l∘k)) g=_
  let a:(Fin n→Bool)×Bool→((Fin i.val→Bool)×Bool)×Bool:=fun xb=>(k xb.1,xb.2)
  let b:((Fin i.val→Bool)×Bool)×Bool→(Fin i.val→Bool)×(Bool×Bool):=fun ub=>(ub.1.1,(ub.1.2,ub.2))
  have hg:g=b∘a:=rfl
  rw [hg,←push_comp]
  unfold a
  rw [attach_map_left_factors]
  have hJ:push P k=joint P (bit id i) (history id i):=rfl
  rw [hJ,←attach_native_joint]
  unfold b
  rw [attach_assoc]
  rfl

/-- Exact native conditional status entropy, averaged over original native histories. -/
theorem latent_label_cond_entropy {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    condH (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>history id i xd.1)=
      ∑ u,(histLaw P id i).mass u*Real.binEntropy ((M i).pi (native P id i u)) := by
  have hj:joint (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>history id i xd.1)=
      push (push (latentJoint P M) (fun xd=>(history id i xd.1,(xd.1 i,xd.2 i))))
        (fun ub=>(ub.1,ub.2.2)) := by
    rw [push_comp]
    rfl
  rw [condH,hj,latent_local_joint,attach_map_right,CE_attach_bool]
  apply Finset.sum_congr rfl
  intro u _
  rw [←rightMarg_eq_push,localLatent_right,bern_false]

#print axioms latent_local_joint
#print axioms latent_label_cond_entropy
end FranklEntropy
