import EntropyKLCoarsenWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {U V A B:Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]

theorem attach_independent_shuffle (W:Law U) (V0:Law V) (K:U→Law A) (L:V→Law B):
    push (independent (attachLaw W K) (attachLaw V0 L))
      (fun z=>((z.1.1,z.2.1),(z.1.2,z.2.2)))=
      attachLaw (independent W V0) (fun uv=>independent (K uv.1) (L uv.2)):=by
  let f:((U×A)×(V×B))→((U×V)×(A×B)):=fun z=>((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hf:Function.Injective f:=by
    rintro ⟨⟨u,a⟩,⟨v,b⟩⟩ ⟨⟨u',a'⟩,⟨v',b'⟩⟩ hh
    simp [f,Prod.mk.injEq] at hh
    rcases hh with ⟨⟨hu,hv⟩,ha,hb⟩
    subst u';subst a';subst v';subst b';rfl
  apply Law.ext_mass
  funext z
  obtain ⟨⟨u,v⟩,⟨a,b⟩⟩:=z
  change pushMass (independent (attachLaw W K) (attachLaw V0 L)).mass f (f ((u,a),(v,b)))=_
  rw [pushMass_at_inj _ hf]
  change (W.mass u*(K u).mass a)*(V0.mass v*(L v).mass b)=
    (W.mass u*V0.mass v)*((K u).mass a*(L v).mass b)
  ring

def localORPair (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):Law (Bool×Bool):=
  push (independent (localLatentKernel M s hs hs') (localLatentKernel M t ht ht'))
    (fun z=>(z.1.1||z.2.1,z.1.2||z.2.2))

theorem localORPair_mass_ff (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (localORPair M s t hs hs' ht ht').mass (false,false)=s*t:=by
  simp [localORPair,pushMass,independent,Fintype.sum_prod_type,
    localLatent_mass_ff]

theorem localORPair_mass_ft (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (localORPair M s t hs hs' ht ht').mass (false,true)=0:=by
  simp [localORPair,pushMass,independent,Fintype.sum_prod_type,
    localLatent_mass_ff,localLatent_mass_ft]

theorem localORPair_mass_tf (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (localORPair M s t hs hs' ht ht').mass (true,false)=M.pi s*M.pi t-s*t:=by
  simp [localORPair,pushMass,independent,Fintype.sum_prod_type,
    localLatent_mass_ff,localLatent_mass_tf]
  ring

theorem localORPair_mass_tt (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (localORPair M s t hs hs' ht ht').mass (true,true)=1-(M.pi s*M.pi t):=by
  simp [localORPair,pushMass,independent,Fintype.sum_prod_type,
    localLatent_mass_ff,localLatent_mass_ft,localLatent_mass_tf,localLatent_mass_tt]
  ring

/-- Exact joint law of the two original histories and current true/status union bits. -/
theorem latentORPair_joint {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    push (independent (latentJoint P M) (latentJoint P M))
      (fun z=>((history id i z.1.1,history id i z.2.1),(z.1.1 i||z.2.1 i,z.1.2 i||z.2.2 i)))=
      attachLaw (independent (histLaw P id i) (histLaw P id i))
        (fun uv=>localORPair (M i) (native P id i uv.1) (native P id i uv.2)
          (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)):=by
  let f:((Fin n→Bool)×(Fin n→Bool))→(Fin i.val→Bool)×(Bool×Bool):=
    fun xd=>(history id i xd.1,(xd.1 i,xd.2 i))
  let g:((Fin i.val→Bool)×(Bool×Bool))×((Fin i.val→Bool)×(Bool×Bool))→
    ((Fin i.val→Bool)×(Fin i.val→Bool))×(Bool×Bool):=
    fun z=>((z.1.1,z.2.1),(z.1.2.1||z.2.2.1,z.1.2.2||z.2.2.2))
  have he:push (independent (latentJoint P M) (latentJoint P M))
      (fun z=>((history id i z.1.1,history id i z.2.1),(z.1.1 i||z.2.1 i,z.1.2 i||z.2.2 i)))=
      push (push (independent (latentJoint P M) (latentJoint P M)) (fun z=>(f z.1,f z.2))) g:=by
    rw [push_comp];rfl
  rw [he,push_independent]
  unfold f
  rw [latent_local_joint]
  let j:((Fin i.val→Bool)×(Bool×Bool))×((Fin i.val→Bool)×(Bool×Bool))→
    ((Fin i.val→Bool)×(Fin i.val→Bool))×((Bool×Bool)×(Bool×Bool)):=
    fun z=>((z.1.1,z.2.1),(z.1.2,z.2.2))
  let h:((Fin i.val→Bool)×(Fin i.val→Bool))×((Bool×Bool)×(Bool×Bool))→
    ((Fin i.val→Bool)×(Fin i.val→Bool))×(Bool×Bool):=
    fun z=>(z.1,(z.2.1.1||z.2.2.1,z.2.1.2||z.2.2.2))
  have hg:g=h∘j:=rfl
  rw [hg,←push_comp]
  unfold j h
  rw [attach_independent_shuffle]
  exact attach_map_right _ _ (fun z:(Bool×Bool)×(Bool×Bool)=>(z.1.1||z.2.1,z.1.2||z.2.2))

#print axioms localORPair_mass_ff
#print axioms localORPair_mass_ft
#print axioms localORPair_mass_tf
#print axioms localORPair_mass_tt
#print axioms latentORPair_joint
end FranklEntropy
