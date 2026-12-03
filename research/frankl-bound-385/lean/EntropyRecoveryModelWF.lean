import EntropyRecoverySupportWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def constantStatus:StatusMap where
  pi:=fun _=>1
  ge_self:=fun _ _ h=>h
  le_one:=fun _ _ _=>le_refl _

def floorStatus (f:ℝ) (hf:0≤f) (hf':f≤1):StatusMap where
  pi:=fun s=>f+(1-f)*min 1 ((10/3:ℝ)*s)
  ge_self:=by
    intro s hs hs'
    have hmin:s≤min 1 ((10/3:ℝ)*s):=le_min hs' (by linarith)
    have hmul:=mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hf')
    nlinarith [mul_nonneg hf (sub_nonneg.mpr hs')]
  le_one:=by
    intro s _ _
    have h:=mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((10/3:ℝ)*s)) (sub_nonneg.mpr hf')
    linarith

theorem floorStatus_zero (f:ℝ) (hf:0≤f) (hf':f≤1):(floorStatus f hf hf').pi 0=f:=by
  simp [floorStatus]

def powerClassifier (f:ℝ) (k:ℕ) (p:ℝ):ℝ:=1-(1-f)*(1-p)^k

theorem powerClassifier_bounds {f p:ℝ} (hf:0≤f) (hf':f≤1) (hp:0≤p) (hp':p≤1) (k:ℕ):
    0≤powerClassifier f k p ∧ powerClassifier f k p≤1:=by
  have hr:0≤1-p:=sub_nonneg.mpr hp'
  have hr':1-p≤1:=by linarith
  have hpow:=pow_le_one₀ hr hr' (n:=k)
  have hm:=mul_nonneg (sub_nonneg.mpr hf') (pow_nonneg hr k)
  have hm': (1-f)*(1-p)^k≤1:=by
    have h:=mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hf')
    linarith
  unfold powerClassifier
  constructor <;> linarith

theorem powerClassifier_zero {f p:ℝ} (hf:0≤f) (hf':f≤1) (hp:0≤p) (hp':p≤1)
    {k:ℕ} (hk:0<k) (hz:powerClassifier f k p=0):p=0 ∧ f=0:=by
  have hpow:=pow_le_one₀ (sub_nonneg.mpr hp') (show 1-p≤1 by linarith) (n:=k)
  have h:=mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hf')
  unfold powerClassifier at hz
  have hf0:f=0:=by linarith
  refine ⟨?_,hf0⟩
  by_contra hp0
  have hpos:0<p:=lt_of_le_of_ne hp (Ne.symm hp0)
  have hlt:(1-p)^k<1:=pow_lt_one₀ (sub_nonneg.mpr hp') (show 1-p<1 by linarith) (Nat.ne_of_gt hk)
  rw [hf0,sub_zero,one_mul] at hz
  linarith

theorem powerClassifier_one {f p:ℝ} (hf:f<1) {k:ℕ} (_hk:0<k)
    (hz:powerClassifier f k p=1):p=1:=by
  unfold powerClassifier at hz
  have hh:(1-f)*(1-p)^k=0:=by linarith
  have hp:(1-p)^k=0:=(mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hf.ne')
  by_contra hn
  have h:1-p≠0:=by intro he;apply hn;linarith
  exact (pow_ne_zero k h) hp

theorem latent_floor_classifier_support {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (f:ℝ) (hf:0≤f) (hf':f<1) (k:ℕ) (hk:0<k)
    (hm:M i=floorStatus f hf hf'.le):
    let R:=independent (latentJoint P M) (latentJoint P M)
    let p:=native R latentOrigUnion i
    let pred:=fun y:Fin n→Bool=>statusClassifier (powerClassifier f k) (p (history id i y)) (y i)
    (∀y,0≤pred y∧pred y≤1) ∧
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=0→latentStatusUnion z i=true) ∧
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=1→latentStatusUnion z i=false):=by
  apply latent_classifier_support P M i
  · intro p hp hp'
    exact powerClassifier_bounds hf hf'.le hp hp' k
  · intro p hp hp' hz
    have hh:=powerClassifier_zero hf hf'.le hp hp' hk hz
    refine ⟨hh.1,?_⟩
    rw [hm,floorStatus_zero,hh.2]
  · intro p _ _ ho
    exact powerClassifier_one hf' hk ho

theorem latent_constant_label_support {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (hm:M i=constantStatus)(x d:Fin n→Bool)(hp:(latentJoint P M).mass (x,d)≠0):
    d i=false:=by
  have hpost:latentPosterior (M i) (native P id i (history id i x)) (x i)=1:=by
    rw [hm]
    unfold latentPosterior constantStatus
    split
    · rfl
    · split
      · rfl
      · field_simp
  by_contra hd
  have hdt:d i=true:=Bool.eq_true_of_ne_false hd
  have h:=mass_le_push (latentLabelLaw P M x) (fun d=>d i) d
  rw [latentLabel_coordinate,hdt] at h
  simp [latentBitLaw,hpost] at h
  have hz:(latentLabelLaw P M x).mass d=0:=le_antisymm h ((latentLabelLaw P M x).nonneg _)
  apply hp
  change P.mass x*(latentLabelLaw P M x).mass d=0
  rw [hz,mul_zero]

theorem latent_constant_recovery {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (hm:M i=constantStatus):
    condH (independent (latentJoint P M) (latentJoint P M)) (bit latentStatusUnion i) latentOrigUnion=0:=by
  let R:=independent (latentJoint P M) (latentJoint P M)
  let pred:(Fin n→Bool)→ℝ:=fun _=>1
  have hSupp:∀z,R.mass z≠0→bit latentStatusUnion i z=false:=by
    intro z hz
    have h0:(latentJoint P M).mass z.1≠0:=by
      intro h;apply hz;change (latentJoint P M).mass z.1*(latentJoint P M).mass z.2=0;rw [h,zero_mul]
    have h1:(latentJoint P M).mass z.2≠0:=by
      intro h;apply hz;change (latentJoint P M).mass z.1*(latentJoint P M).mass z.2=0;rw [h,mul_zero]
    have hd0:=latent_constant_label_support P M i hm z.1.1 z.1.2 h0
    have hd1:=latent_constant_label_support P M i hm z.2.1 z.2.2 h1
    unfold bit latentStatusUnion
    rw [hd0,hd1];rfl
  have h:=condH_classifier_upper R (bit latentStatusUnion i) latentOrigUnion pred (by intro;norm_num [pred])
    (by intro z hz h;norm_num [pred] at h) (by intro z hz _;exact hSupp z hz)
  have hz:(∑ z,R.mass z*bitCrossCost (pred (latentOrigUnion z)) (bit latentStatusUnion i z))=0:=by
    apply Finset.sum_eq_zero;intro z _
    by_cases hm:R.mass z=0
    · simp [hm]
    · simp [hSupp z hm,bitCrossCost,pred]
  rw [hz] at h
  exact le_antisymm h (CE_nonneg _)

#print axioms latent_floor_classifier_support
#print axioms latent_constant_recovery
end FranklEntropy
