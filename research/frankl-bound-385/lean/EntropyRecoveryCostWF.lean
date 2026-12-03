import EntropyLatentPairWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def latentOrigUnion {n:ℕ}(z:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool))):Fin n→Bool:=
  fun i=>z.1.1 i||z.2.1 i
def latentStatusUnion {n:ℕ}(z:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool))):Fin n→Bool:=
  fun i=>z.1.2 i||z.2.2 i
def latentPairHist {n:ℕ}(i:Fin n)(z:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool))):
    (Fin i.val→Bool)×(Fin i.val→Bool):=(history id i z.1.1,history id i z.2.1)
def orHist {n:ℕ}(uv:(Fin n→Bool)×(Fin n→Bool)):Fin n→Bool:=fun j=>uv.1 j||uv.2 j

theorem latent_union_history {n:ℕ}(i:Fin n):
    history latentOrigUnion i=orHist∘latentPairHist i:=rfl

def statusClassifier (ρ:ℝ→ℝ) (p:ℝ) (z:Bool):ℝ:=if z then ρ p else 1

def recoverCost (ρ:ℝ→ℝ) (p r w:ℝ):ℝ:=
    - (w-r)*Real.log (ρ p) -(1-w)*Real.log (1-ρ p)

theorem localORPair_crossCost (M:StatusMap) (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1)
    (ρ:ℝ→ℝ) (p:ℝ):
    ∑ zk,(localORPair M s t hs hs' ht ht').mass zk*
      bitCrossCost (statusClassifier ρ p zk.1) zk.2=
    recoverCost ρ p (s*t) (M.pi s*M.pi t):=by
  rw [Fintype.sum_prod_type]
  simp [localORPair_mass_ff,localORPair_mass_ft,localORPair_mass_tf,localORPair_mass_tt,
    statusClassifier,bitCrossCost,recoverCost]
  ring

/-- Expected recovery classifier cost is exactly the three-cell native pair formula. -/
theorem latent_recovery_crossCost {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (ρ:ℝ→ℝ):
    let R:=independent (latentJoint P M) (latentJoint P M)
    let p:=native R latentOrigUnion i
    (∑ z,R.mass z*bitCrossCost (statusClassifier ρ (p (history latentOrigUnion i z)) (latentOrigUnion z i))
        (latentStatusUnion z i))=
    ∑ u,∑ v,(histLaw P id i).mass u*(histLaw P id i).mass v*
      recoverCost ρ (p (orHist (u,v))) (native P id i u*native P id i v)
        ((M i).pi (native P id i u)*(M i).pi (native P id i v)):=by
  dsimp only
  let R:=independent (latentJoint P M) (latentJoint P M)
  let p:=native R latentOrigUnion i
  let g:((Fin i.val→Bool)×(Fin i.val→Bool))×(Bool×Bool)→ℝ:=
    fun uv=>bitCrossCost (statusClassifier ρ (p (orHist uv.1)) uv.2.1) uv.2.2
  let f:((Fin n→Bool)×(Fin n→Bool))×((Fin n→Bool)×(Fin n→Bool))→
    ((Fin i.val→Bool)×(Fin i.val→Bool))×(Bool×Bool):=
      fun z=>(latentPairHist i z,(latentOrigUnion z i,latentStatusUnion z i))
  have h:(∑ z,R.mass z*bitCrossCost (statusClassifier ρ (p (history latentOrigUnion i z)) (latentOrigUnion z i))
      (latentStatusUnion z i))=∑ a,(push R f).mass a*g a:=by
    change (∑ z,R.mass z*g (f z))=(∑ a,(push R f).mass a*g a)
    exact (sum_pushMass_mul R.mass f g).symm
  change (∑ z,R.mass z*bitCrossCost (statusClassifier ρ (p (history latentOrigUnion i z)) (latentOrigUnion z i))
      (latentStatusUnion z i))=_
  rw [h]
  have hh:push R f=attachLaw (independent (histLaw P id i) (histLaw P id i))
        (fun uv=>localORPair (M i) (native P id i uv.1) (native P id i uv.2)
          (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _)):=latentORPair_joint P M i
  rw [hh,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  change (∑ zk,((histLaw P id i).mass u*(histLaw P id i).mass v)*
    (localORPair (M i) (native P id i u) (native P id i v) _ _ _ _).mass zk*g ((u,v),zk))=_
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  rw [←Finset.mul_sum]
  congr 1
  exact localORPair_crossCost (M i) (native P id i u) (native P id i v)
     (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (native_nonneg _ _ _ _) (native_le_one _ _ _ _) ρ
     (p (orHist (u,v)))

/-- Per-coordinate status entropy recovery via a supported classifier. -/
theorem latent_recovery_coord {n:ℕ}(P:Law (Fin n→Bool))(M:Fin n→StatusMap)(i:Fin n)
    (ρ:ℝ→ℝ):
    let R:=independent (latentJoint P M) (latentJoint P M)
    let p:=native R latentOrigUnion i
    let pred:=fun y:Fin n→Bool=>statusClassifier ρ (p (history id i y)) (y i)
    (∀y,0≤pred y∧pred y≤1)→
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=0→latentStatusUnion z i=true)→
    (∀z,R.mass z≠0→pred (latentOrigUnion z)=1→latentStatusUnion z i=false)→
    condH R (bit latentStatusUnion i) latentOrigUnion≤
    ∑ u,∑ v,(histLaw P id i).mass u*(histLaw P id i).mass v*
      recoverCost ρ (p (orHist (u,v))) (native P id i u*native P id i v)
        ((M i).pi (native P id i u)*(M i).pi (native P id i v)):=by
  dsimp only
  intro hq h0 h1
  let R:=independent (latentJoint P M) (latentJoint P M)
  let p:=native R latentOrigUnion i
  let pred:=fun y:Fin n→Bool=>statusClassifier ρ (p (history id i y)) (y i)
  have h:=condH_classifier_upper R (bit latentStatusUnion i) latentOrigUnion pred hq h0 h1
  have he:=latent_recovery_crossCost P M i ρ
  change condH R (bit latentStatusUnion i) latentOrigUnion≤_ at h
  change (∑ z,R.mass z*bitCrossCost (pred (latentOrigUnion z)) (bit latentStatusUnion i z))=_ at he
  rw [he] at h
  exact h

#print axioms localORPair_crossCost
#print axioms latent_recovery_crossCost
#print axioms latent_recovery_coord
end FranklEntropy
