import EntropyRecoveryCostWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

theorem localORPair_original_marg (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    push (localORPair M s t hs hs' ht ht') Prod.fst=
      bern (s*t) (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hs') ht]):=by
  rw [←leftMarg_eq_push]
  apply Law.ext_mass
  funext b
  cases b
  · simp [leftMarg,localORPair_mass_ff,localORPair_mass_ft]
  · simp [leftMarg,localORPair_mass_tf,localORPair_mass_tt]

theorem latent_pair_original_joint {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n):
    let R:=independent (latentJoint P M) (latentJoint P M)
    joint R (bit latentOrigUnion i) (latentPairHist i)=
      attachLaw (independent (histLaw P id i) (histLaw P id i))
        (fun uv=>bern (native P id i uv.1*native P id i uv.2)
          (mul_nonneg (native_nonneg _ _ _ _) (native_nonneg _ _ _ _))
          (by nlinarith [mul_nonneg (sub_nonneg.mpr (native_le_one P id i uv.1)) (native_nonneg P id i uv.2),
            native_le_one P id i uv.2])):=by
  dsimp only
  let R:=independent (latentJoint P M) (latentJoint P M)
  let f:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool))→
    ((Fin i.val→Bool)×(Fin i.val→Bool))×(Bool×Bool):=
      fun z=>(latentPairHist i z,(latentOrigUnion z i,latentStatusUnion z i))
  have h:joint R (bit latentOrigUnion i) (latentPairHist i)=
      push (push R f) (fun z=>(z.1,z.2.1)):=by unfold joint;rw [push_comp];rfl
  rw [h]
  have hh:push R f=attachLaw (independent (histLaw P id i) (histLaw P id i))
        (fun uv=>localORPair (M i) (native P id i uv.1) (native P id i uv.2)
          (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)):=latentORPair_joint P M i
  rw [hh,attach_map_right _ _ (Prod.fst:Bool×Bool→Bool)]
  simp_rw [localORPair_original_marg]

theorem latent_pairHist_law {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n):
    push (independent (latentJoint P M) (latentJoint P M)) (latentPairHist i)=
      independent (histLaw P id i) (histLaw P id i):=by
  rw [←joint_left _ (bit latentOrigUnion i),latent_pair_original_joint,attach_left]

theorem latent_pair_original_prob {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (uv:(Fin i.val→Bool)×(Fin i.val→Bool))
    (h:(histLaw P id i).mass uv.1*(histLaw P id i).mass uv.2≠0):
    localProb (independent (latentJoint P M) (latentJoint P M)) (bit latentOrigUnion i) (latentPairHist i) uv=
      native P id i uv.1*native P id i uv.2:=by
  unfold localProb condMass
  rw [latent_pair_original_joint,attach_left]
  change ((histLaw P id i).mass uv.1*(histLaw P id i).mass uv.2)*
    (native P id i uv.1*native P id i uv.2)/
    ((histLaw P id i).mass uv.1*(histLaw P id i).mass uv.2)=_
  exact mul_div_cancel_left₀ _ h

theorem latent_pair_original_condH {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n):
    condH (independent (latentJoint P M) (latentJoint P M)) (bit latentOrigUnion i) (latentPairHist i)=
      independentBase P id i:=by
  rw [condH,latent_pair_original_joint,CE_attach_bool,Fintype.sum_prod_type]
  simp only [independent,bern_false,independentBase]

/-- Exact native conditional KL gap of the independent original union,
unchanged by the auxiliary label extension. -/
theorem latent_recovery_KL_gap {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n):
    let R:=independent (latentJoint P M) (latentJoint P M)
    let p:=native R latentOrigUnion i
    (∑ u,∑ v,(histLaw P id i).mass u*(histLaw P id i).mass v*
      binKL (native P id i u*native P id i v) (p (orHist (u,v))))=
      condH R (bit latentOrigUnion i) (history latentOrigUnion i)-independentBase P id i:=by
  dsimp only
  let R:=independent (latentJoint P M) (latentJoint P M)
  have h:=KL_coarsen_entropy_gap R (bit latentOrigUnion i) (latentPairHist i) orHist
  rw [←latent_union_history,latent_pairHist_law,Fintype.sum_prod_type,latent_pair_original_condH] at h
  rw [←h]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  by_cases hz:(histLaw P id i).mass u*(histLaw P id i).mass v=0
  · change (histLaw P id i).mass u*(histLaw P id i).mass v*_= (histLaw P id i).mass u*(histLaw P id i).mass v*_
    rw [hz,zero_mul,zero_mul]
  · rw [latent_pair_original_prob P M i (u,v) hz]
    rfl

#print axioms latent_pair_original_prob
#print axioms latent_pair_original_condH
#print axioms latent_recovery_KL_gap
end FranklEntropy
