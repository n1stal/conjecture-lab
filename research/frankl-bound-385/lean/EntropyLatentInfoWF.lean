import EntropyLatentLocalWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω A B C:Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

theorem condH_two_chain (P:Law Ω) (x:Ω→A) (d:Ω→B) (u:Ω→C):
    condH P (fun ω=>(d ω,x ω)) u =
      condH P d u+condH P x (fun ω=>(u ω,d ω)) := by
  have hJ:joint P x (fun ω=>(u ω,d ω))=
      push (joint P (fun ω=>(d ω,x ω)) u) (fun z=>((z.1,z.2.1),z.2.2)) := by
    unfold joint
    rw [push_comp]
    rfl
  have hi:Function.Injective (fun z:C×(B×A)=>((z.1,z.2.1),z.2.2)):=by
    rintro ⟨c,b,a⟩ ⟨c',b',a'⟩ hh
    simp [Prod.mk.injEq] at hh
    rcases hh with ⟨⟨hc,hb⟩,ha⟩
    subst c';subst b';subst a';rfl
  have hu:push P (fun ω=>(u ω,d ω))=joint P d u:=rfl
  rw [condH_eq_sub,condH_eq_sub,condH_eq_sub,hJ,H_push_inj _ hi,hu]
  ring

theorem condH_pair_swap (P:Law Ω) (x:Ω→A) (d:Ω→B) (u:Ω→C):
    condH P (fun ω=>(d ω,x ω)) u=condH P (fun ω=>(x ω,d ω)) u := by
  have hJ:joint P (fun ω=>(x ω,d ω)) u=
    push (joint P (fun ω=>(d ω,x ω)) u) (fun z=>(z.1,(z.2.2,z.2.1))) := by
    unfold joint
    rw [push_comp]
    rfl
  have hi:Function.Injective (fun z:C×(B×A)=>(z.1,(z.2.2,z.2.1))):=by
    rintro ⟨c,b,a⟩ ⟨c',b',a'⟩ hh
    simp [Prod.mk.injEq] at hh
    rcases hh with ⟨hc,ha,hb⟩
    subst c';subst b';subst a';rfl
  rw [condH_eq_sub,condH_eq_sub,hJ,H_push_inj _ hi]

theorem conditional_info_sym (P:Law Ω) (x:Ω→A) (d:Ω→B) (u:Ω→C):
    condH P x u-condH P x (fun ω=>(u ω,d ω))=
      condH P d u-condH P d (fun ω=>(u ω,x ω)) := by
  have h1:=condH_two_chain P x d u
  have h2:=condH_two_chain P d x u
  have h3:=condH_pair_swap P x d u
  linarith

theorem status_prob_nonneg (M:StatusMap) {s:ℝ} (hs:0≤s) (ht:s≤1):0≤M.pi s :=
  hs.trans (M.ge_self s hs ht)

theorem status_ratio_bounds (M:StatusMap) {s:ℝ} (hs:0≤s) (ht:s≤1):
    0≤s/M.pi s ∧ s/M.pi s≤1 := by
  have hp:=status_prob_nonneg M hs ht
  constructor
  · exact div_nonneg hs hp
  · by_cases hp0:M.pi s=0
    · simp [hp0]
    · apply (div_le_iff₀ (lt_of_le_of_ne hp (Ne.symm hp0))).mpr
      simpa using M.ge_self s hs ht

def statusGivenBit (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1) (d:Bool):Law Bool :=
  if d then bern 0 (by norm_num) (by norm_num)
  else bern (s/M.pi s) (status_ratio_bounds M hs ht).1 (status_ratio_bounds M hs ht).2

theorem statusGivenBit_false (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (statusGivenBit M s hs ht false).mass false=s/M.pi s := by simp [statusGivenBit]

theorem statusGivenBit_true (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    (statusGivenBit M s hs ht true).mass false=0 := by simp [statusGivenBit]

/-- The same exact local joint law disintegrated on the latent status. -/
theorem localLatent_swap (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    push (localLatentKernel M s hs ht) Prod.swap=
      attachLaw (bern (M.pi s) (status_prob_nonneg M hs ht) (M.le_one s hs ht))
        (statusGivenBit M s hs ht) := by
  apply Law.ext_mass
  funext db
  obtain ⟨d,b⟩:=db
  have hj:Function.Injective (Prod.swap:Bool×Bool→Bool×Bool):=by
    intro a b h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  change pushMass (localLatentKernel M s hs ht).mass Prod.swap (Prod.swap (b,d))=_
  rw [pushMass_at_inj _ hj]
  by_cases hz:M.pi s=0
  · have hs0:s=0:=le_antisymm (by simpa [hz] using M.ge_self s hs ht) hs
    subst s
    cases b <;> cases d <;> simp [localLatent_mass_ff,localLatent_mass_ft,
      localLatent_mass_tf,localLatent_mass_tt,attachLaw,statusGivenBit,hz]
  · cases b <;> cases d <;> simp [localLatent_mass_ff,localLatent_mass_ft,
      localLatent_mass_tf,localLatent_mass_tt,attachLaw,statusGivenBit] <;> field_simp

/-- Exact conditional true-bit entropy after adding its own latent label. -/
theorem latent_bit_given_label_entropy {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    condH (latentJoint P M) (fun xd=>xd.1 i) (fun xd=>(history id i xd.1,xd.2 i)) =
      ∑ u,(histLaw P id i).mass u*(M i).pi (native P id i u)*
        Real.binEntropy (native P id i u / (M i).pi (native P id i u)) := by
  let W:=histLaw P id i
  let s:=native P id i
  let Bn: (Fin i.val→Bool)→Law Bool :=fun u=>bern ((M i).pi (s u))
    (status_prob_nonneg (M i) (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
    ((M i).le_one _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _))
  let LL: ((Fin i.val→Bool)×Bool)→Law Bool :=fun ud=>
    statusGivenBit (M i) (s ud.1) (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ud.2
  have hJ:joint (latentJoint P M) (fun xd=>xd.1 i) (fun xd=>(history id i xd.1,xd.2 i))=
       attachLaw (attachLaw W Bn) LL := by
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
        attachLaw (bern ((M i).pi (native P id i u)) (status_prob_nonneg (M i) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)) ((M i).le_one _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _))) (statusGivenBit (M i) (native P id i u) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)))=
        push (attachLaw (attachLaw W Bn) LL) (fun uv=>(uv.1.1,(uv.1.2,uv.2))) := by
      rw [attach_assoc]
    rw [hh,push_comp]
    have hid:g∘(fun uv:((Fin i.val→Bool)×Bool)×Bool=>(uv.1.1,(uv.1.2,uv.2)))=id:=by
      funext uv;cases uv; rfl
    rw [hid,push_id]
  rw [condH,hJ,CE_attach_bool,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.sum_bool,attachLaw,LL,statusGivenBit_false,statusGivenBit_true,
    Real.binEntropy_zero,mul_zero,zero_add,Bn,bern_false]
  rfl

/-- Conditional entropy of its local label after the actual bit/history
equals the original latent posterior entropy expectation. -/
theorem latent_label_given_bit_history {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    condH (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>(history id i xd.1,xd.1 i)) =
      ∑ x,P.mass x*Real.binEntropy (latentPosterior (M i) (native P id i (history id i x)) (x i)) := by
  let k:(Fin n→Bool) → (Fin i.val→Bool)×Bool:=fun x=>(history id i x,x i)
  let L: (Fin i.val→Bool)×Bool→Law Bool:=fun ub=>latentBitLaw (M i) (native P id i ub.1)
      (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ub.2
  have he:joint (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>(history id i xd.1,xd.1 i))=
      attachLaw (push P k) L := by
    have hh:joint (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>(history id i xd.1,xd.1 i))=
        push (push (latentJoint P M) (fun xd=>(xd.1,xd.2 i))) (fun xb=>(k xb.1,xb.2)) := by
      rw [push_comp];rfl
    rw [hh,latentJoint,attach_map_right P (latentLabelLaw P M) (fun d:Fin n→Bool=>d i)]
    simp_rw [latentLabel_coordinate]
    change push (attachLaw P (L∘k)) (fun xb=>(k xb.1,xb.2))=_
    exact attach_map_left_factors _ _ _
  rw [condH,he,CE_attach_bool]
  change (∑ ub,pushMass P.mass k ub*Real.binEntropy ((L ub).mass false))=_
  rw [sum_pushMass_mul]
  rfl

#print axioms conditional_info_sym
#print axioms latent_bit_given_label_entropy
#print axioms latent_label_given_bit_history
end FranklEntropy
