import EntropyRecoveryGapWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type} [Fintype Ω] [Fintype U] [Fintype V]

theorem localProb_zero_mass (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (a:U)
    (hp:localProb P x u a=0):(joint P x u).mass (a,false)=0:=by
  have h:=cond_factor (joint P x u) a false
  change (joint P x u).mass (a,false)=(leftMarg (joint P x u)).mass a*localProb P x u a at h
  rw [hp,mul_zero] at h
  exact h

theorem localProb_one_mass (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (a:U)
    (hp:localProb P x u a=1):(joint P x u).mass (a,true)=0:=by
  have ht:=cond_factor (joint P x u) a false
  change (joint P x u).mass (a,false)=(leftMarg (joint P x u)).mass a*localProb P x u a at ht
  rw [hp,mul_one] at ht
  change (joint P x u).mass (a,false)=∑ b:Bool,(joint P x u).mass (a,b) at ht
  rw [Fintype.sum_bool] at ht
  linarith

theorem localProb_boundary_zero (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (ω:Ω)
    (hω:P.mass ω≠0) (hp:localProb P x u (u ω)=0):x ω=true:=by
  cases hx:x ω
  · have h:=mass_le_push P (fun w=>(u w,x w)) ω
    change P.mass ω≤(joint P x u).mass (u ω,x ω) at h
    rw [hx,localProb_zero_mass P x u (u ω) hp] at h
    exact False.elim (hω (le_antisymm h (P.nonneg ω)))
  · rfl

theorem localProb_boundary_one (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (ω:Ω)
    (hω:P.mass ω≠0) (hp:localProb P x u (u ω)=1):x ω=false:=by
  cases hx:x ω
  · rfl
  · have h:=mass_le_push P (fun w=>(u w,x w)) ω
    change P.mass ω≤(joint P x u).mass (u ω,x ω) at h
    rw [hx,localProb_one_mass P x u (u ω) hp] at h
    exact False.elim (hω (le_antisymm h (P.nonneg ω)))

theorem localProb_coarsen_zero (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (f:U→V) (a:U)
    (hp:localProb P x (f∘u) (f a)=0):
    localProb P x u a=0:=by
  have h:=mass_le_push (joint P x u) (fun ab=>(f ab.1,ab.2)) (a,false)
  have hj:push (joint P x u) (fun ab=>(f ab.1,ab.2))=joint P x (f∘u):=by
    unfold joint;rw [push_comp];rfl
  rw [hj,localProb_zero_mass P x (f∘u) (f a) hp] at h
  have h0:(joint P x u).mass (a,false)=0:=le_antisymm h ((joint P x u).nonneg _)
  unfold localProb condMass
  rw [h0,zero_div]

theorem latent_pair_sample_mass {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (z:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool)))
    (hz:(independent (latentJoint P M) (latentJoint P M)).mass z≠0):
    (histLaw P id i).mass (latentPairHist i z).1*(histLaw P id i).mass (latentPairHist i z).2≠0:=by
  have h:=mass_le_push (independent (latentJoint P M) (latentJoint P M)) (latentPairHist i) z
  rw [latent_pairHist_law] at h
  intro h0
  change (independent (latentJoint P M) (latentJoint P M)).mass z≤
    (histLaw P id i).mass (latentPairHist i z).1*(histLaw P id i).mass (latentPairHist i z).2 at h
  rw [h0] at h
  exact hz (le_antisymm h ((independent (latentJoint P M) (latentJoint P M)).nonneg _))

theorem latent_pair_zero_bit_zero_status {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (z:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool)))
    (hz:(independent (latentJoint P M) (latentJoint P M)).mass z≠0)
    (hx:latentOrigUnion z i=false):latentStatusUnion z i=false:=by
  have hp0:(latentJoint P M).mass z.1≠0:=(fun h=>hz (by change (latentJoint P M).mass z.1*(latentJoint P M).mass z.2=0;rw [h,zero_mul]))
  have hp1:(latentJoint P M).mass z.2≠0:=(fun h=>hz (by change (latentJoint P M).mass z.1*(latentJoint P M).mass z.2=0;rw [h,mul_zero]))
  unfold latentOrigUnion at hx
  have hxx: z.1.1 i=false ∧ z.2.1 i=false:=by
    cases ha:z.1.1 i <;> cases hb:z.2.1 i <;> simp_all
  have h1:=latent_zero_label_support P M z.1.1 z.1.2 i
  have h2:=latent_zero_label_support P M z.2.1 z.2.2 i
  have hd0:z.1.2 i=false:=h1 hxx.1 (lt_of_le_of_ne ((latentJoint P M).nonneg _) (Ne.symm hp0))
  have hd1:z.2.2 i=false:=h2 hxx.2 (lt_of_le_of_ne ((latentJoint P M).nonneg _) (Ne.symm hp1))
  unfold latentStatusUnion
  rw [hd0,hd1]
  rfl

/-- Classifier endpoints are sound for all positive-mass actual samples. -/
theorem latent_classifier_support {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)(ρ:ℝ→ℝ)
    (hρ:∀p,0≤p→p≤1→0≤ρ p∧ρ p≤1)
    (hρ0:∀p,0≤p→p≤1→ρ p=0→p=0∧(M i).pi 0=0)
    (hρ1:∀p,0≤p→p≤1→ρ p=1→p=1):
    let R:=independent (latentJoint P M) (latentJoint P M)
    let p:=native R latentOrigUnion i
    let pred:=fun y:Fin n→Bool=>statusClassifier ρ (p (history id i y)) (y i)
    (∀y,0≤pred y∧pred y≤1) ∧
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=0→latentStatusUnion z i=true) ∧
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=1→latentStatusUnion z i=false):=by
  dsimp only
  let R:=independent (latentJoint P M) (latentJoint P M)
  let p:=native R latentOrigUnion i
  let pred:=fun y:Fin n→Bool=>statusClassifier ρ (p (history id i y)) (y i)
  change (∀y,0≤pred y∧pred y≤1) ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · intro y
    unfold pred statusClassifier
    cases hx:y i
    · norm_num
    · exact hρ _ (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
  · intro z hz hq
    change pred (latentOrigUnion z)=0 at hq
    have hp:=native_nonneg R latentOrigUnion i (history latentOrigUnion i z)
    have hp':=native_le_one R latentOrigUnion i (history latentOrigUnion i z)
    have hx:latentOrigUnion z i=true:=by
      unfold pred statusClassifier at hq
      cases hx:latentOrigUnion z i <;> simp [hx] at hq ⊢
    have hzero:=hρ0 (p (history latentOrigUnion i z)) hp hp' (by
      have hh:ρ (p (history id i (latentOrigUnion z)))=0:=by simpa [pred,statusClassifier,hx] using hq
      exact hh)
    have hr:localProb R (bit latentOrigUnion i) (latentPairHist i) (latentPairHist i z)=0:=by
      apply localProb_coarsen_zero _ _ _ orHist
      rw [←latent_union_history]
      exact hzero.1
    have hmass:=latent_pair_sample_mass P M i z hz
    rw [latent_pair_original_prob P M i _ hmass] at hr
    have hw:(M i).pi (native P id i (latentPairHist i z).1)*
        (M i).pi (native P id i (latentPairHist i z).2)=0:=by
      rcases mul_eq_zero.mp hr with h|h
      · rw [h,hzero.2,zero_mul]
      · rw [h,hzero.2,mul_zero]
    cases hd:latentStatusUnion z i
    · have hh:=mass_le_push R (fun z=>(latentPairHist i z,(latentOrigUnion z i,latentStatusUnion z i))) z
      have he:=latentORPair_joint P M i
      change push R (fun z=>(latentPairHist i z,(latentOrigUnion z i,latentStatusUnion z i)))=_ at he
      rw [he,hx,hd] at hh
      change R.mass z≤((histLaw P id i).mass (latentPairHist i z).1*(histLaw P id i).mass (latentPairHist i z).2)*
        (localORPair (M i) (native P id i (latentPairHist i z).1) (native P id i (latentPairHist i z).2) _ _ _ _).mass (true,false) at hh
      rw [localORPair_mass_tf,hw,hr,sub_self,mul_zero] at hh
      exact False.elim (hz (le_antisymm hh (R.nonneg _)))
    · rfl
  · intro z hz hq
    change pred (latentOrigUnion z)=1 at hq
    by_cases hx:latentOrigUnion z i=false
    · exact latent_pair_zero_bit_zero_status P M i z hz hx
    · have ht:latentOrigUnion z i=true:=by cases h:latentOrigUnion z i <;> simp_all
      have hp:=native_nonneg R latentOrigUnion i (history latentOrigUnion i z)
      have hp':=native_le_one R latentOrigUnion i (history latentOrigUnion i z)
      have h1:=hρ1 (p (history latentOrigUnion i z)) hp hp' (by
        have hh:ρ (p (history id i (latentOrigUnion z)))=1:=by simpa [pred,statusClassifier,ht] using hq
        exact hh)
      have h:=localProb_boundary_one R (bit latentOrigUnion i) (history latentOrigUnion i) z hz h1
      exact False.elim (hx h)

#print axioms latent_classifier_support
end FranklEntropy
