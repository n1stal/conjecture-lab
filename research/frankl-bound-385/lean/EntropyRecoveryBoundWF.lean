import EntropyRecoveryModelWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω U V:Type} [Fintype Ω] [Fintype U] [Fintype V]

theorem localProb_coarsen_one (P:Law Ω) (x:Ω→Bool) (u:Ω→U) (f:U→V) (a:U)
    (ha:(push P u).mass a≠0) (hp:localProb P x (f∘u) (f a)=1):
    localProb P x u a=1:=by
  have h:=mass_le_push (joint P x u) (fun ab=>(f ab.1,ab.2)) (a,true)
  have hj:push (joint P x u) (fun ab=>(f ab.1,ab.2))=joint P x (f∘u):=by
    unfold joint;rw [push_comp];rfl
  rw [hj,localProb_one_mass P x (f∘u) (f a) hp] at h
  have h0:(joint P x u).mass (a,true)=0:=le_antisymm h ((joint P x u).nonneg _)
  have he:condMass (joint P x u) a true=0:=by unfold condMass;rw [h0,zero_div]
  have hh:=cond_total (joint P x u) a (by rwa [joint_left])
  rw [Fintype.sum_bool,he,zero_add] at hh
  exact hh

/-- Exact current-bit latent status recovery inequality with a transparent
scalar log-loss upper kernel. Allows the continuous endpoints only on support. -/
theorem latent_recovery_floor_bound {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (f:ℝ) (hf:0≤f) (hf':f<1) (k:ℕ) (hk:0<k) (hm:M i=floorStatus f hf hf'.le)
    (lam0:ℝ) (T:ℝ→ℝ→ℝ)
    (hT:∀s t p:ℝ,0≤s→s≤1→0≤t→t≤1→0≤p→p≤1→
      (p=0→s*t=0)→(p=1→s*t=1)→
      recoverCost (powerClassifier f k) p (s*t) ((M i).pi s*(M i).pi t)≤
      lam0*binKL (s*t) p+T (s*t) ((M i).pi s*(M i).pi t)):
    let R:=independent (latentJoint P M) (latentJoint P M)
    condH R (bit latentStatusUnion i) latentOrigUnion≤
      lam0*(condH R (bit latentOrigUnion i) (history latentOrigUnion i)-independentBase P id i)+
        ∑ u,∑ v,(histLaw P id i).mass u*(histLaw P id i).mass v*
          T (native P id i u*native P id i v) ((M i).pi (native P id i u)*(M i).pi (native P id i v)):=by
  dsimp only
  let R:=independent (latentJoint P M) (latentJoint P M)
  let p:=native R latentOrigUnion i
  let W:=histLaw P id i
  let s:=native P id i
  have hsupp:=latent_floor_classifier_support P M i f hf hf' k hk hm
  have hrec:=latent_recovery_coord P M i (powerClassifier f k) hsupp.1 hsupp.2.1 hsupp.2.2
  let g:(Fin i.val→Bool)×(Fin i.val→Bool)→ℝ:=fun uv=> p (orHist uv)
  have hbound:∀u v,W.mass u*W.mass v*
      recoverCost (powerClassifier f k) (g (u,v)) (s u*s v) ((M i).pi (s u)*(M i).pi (s v))≤
    W.mass u*W.mass v*(lam0*binKL (s u*s v) (g (u,v))+T (s u*s v) ((M i).pi (s u)*(M i).pi (s v))):=by
    intro u v
    by_cases hz:W.mass u*W.mass v=0
    · rw [hz,zero_mul,zero_mul]
    · have hr0:g (u,v)=0→s u*s v=0:=by
        intro hp
        have h:=localProb_coarsen_zero R (bit latentOrigUnion i) (latentPairHist i) orHist (u,v)
        rw [←latent_union_history] at h
        have h0:=h hp
        rw [latent_pair_original_prob P M i (u,v) hz] at h0
        exact h0
      have hr1:g (u,v)=1→s u*s v=1:=by
        intro hp
        have hmass:(push R (latentPairHist i)).mass (u,v)≠0:=by
          rw [latent_pairHist_law];exact hz
        have h:=localProb_coarsen_one R (bit latentOrigUnion i) (latentPairHist i) orHist (u,v) hmass
        rw [←latent_union_history] at h
        have h1:=h hp
        rw [latent_pair_original_prob P M i (u,v) hz] at h1
        exact h1
      have hh:=hT (s u) (s v) (g (u,v)) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)
        (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _) hr0 hr1
      exact mul_le_mul_of_nonneg_left hh (mul_nonneg (W.nonneg _) (W.nonneg _))
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun u _=>Finset.sum_le_sum (s:=Finset.univ) (fun v _=>hbound u v))
  simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (W.mass _*W.mass _) lam0,←Finset.mul_sum] at hsum
  have hgap:=latent_recovery_KL_gap P M i
  dsimp only at hgap
  change (∑ u,∑ v,W.mass u*W.mass v*binKL (s u*s v) (g (u,v)))=_ at hgap
  rw [hgap] at hsum
  exact hrec.trans hsum

#print axioms latent_recovery_floor_bound
end FranklEntropy
