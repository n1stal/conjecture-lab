import EntropyConditionalChainWF
import EntropyAdaptiveLowerWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω D:Type} [Fintype Ω] [Fintype D]

def givenLaw (P:Law Ω) (d:Ω→D) (v:D):Law Ω :=
  if h:(push P d).mass v=0 then P
  else ⟨condMass (joint P id d) v, cond_nonneg _ _, cond_total _ _ (by rwa [joint_left])⟩

theorem joint_id_mass (P:Law Ω) (d:Ω→D) (v:D) (ω:Ω):
    (joint P id d).mass (v,ω)=if d ω=v then P.mass ω else 0 := by
  classical
  unfold joint
  simp only [push_mass,pushMass,Prod.mk.injEq,id_eq]
  rw [Finset.sum_eq_single ω]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem given_weighted_mass (P:Law Ω) (d:Ω→D) (v:D) (ω:Ω):
    (push P d).mass v*(givenLaw P d v).mass ω =
      if d ω=v then P.mass ω else 0 := by
  unfold givenLaw
  split
  · rename_i hv
    have h0:(joint P id d).mass (v,ω)=0:=by
      have h:=entry_le_left (joint P id d) v ω
      rw [joint_left,hv] at h
      exact le_antisymm h ((joint P id d).nonneg _)
    rw [joint_id_mass] at h0
    rw [hv,zero_mul]
    exact h0.symm
  · change (push P d).mass v*condMass (joint P id d) v ω = _
    rw [←joint_left P id d,←cond_factor,joint_id_mass]

theorem given_mixture (P:Law Ω) (d:Ω→D):
    mixLaw (push P d) (givenLaw P d)=P := by
  classical
  apply Law.ext_mass
  funext ω
  simp only [mixLaw,given_weighted_mass]
  rw [Finset.sum_eq_single (d ω)]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  · simp

/-- Sample an auxiliary value from its true law, then independently sample
two original rows conditional on that same auxiliary value. -/
def sharedSideTriple (P:Law Ω) (d:Ω→D):Law (D×(Ω×Ω)) :=
  attachLaw (push P d) (fun v=>independent (givenLaw P d v) (givenLaw P d v))

def sharedSidePair (P:Law Ω) (d:Ω→D):Law (Ω×Ω) :=
  mixLaw (push P d) (fun v=>independent (givenLaw P d v) (givenLaw P d v))

theorem sharedSideTriple_marg (P:Law Ω) (d:Ω→D):leftMarg (sharedSideTriple P d)=push P d :=
  attach_left _ _

theorem sharedSidePair_eq_push (P:Law Ω) (d:Ω→D):
    sharedSidePair P d=rightMarg (sharedSideTriple P d) := rfl

theorem sharedSidePair_CID (P:Law Ω) (d:Ω→D):
    CID (sharedSidePair P d) := by
  refine ⟨D,inferInstance,push P d,givenLaw P d,?_⟩
  intro a b
  unfold sharedSidePair mixLaw independent
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem sharedSidePair_left (P:Law Ω) (d:Ω→D):
    leftMarg (sharedSidePair P d)=P := by
  apply Law.ext_mass
  funext ω
  change (∑ ω',∑ v,(push P d).mass v*((givenLaw P d v).mass ω*(givenLaw P d v).mass ω'))=P.mass ω
  rw [Finset.sum_comm]
  calc
    (∑ v,∑ ω',(push P d).mass v*((givenLaw P d v).mass ω*(givenLaw P d v).mass ω'))=
       ∑ v,(push P d).mass v*(givenLaw P d v).mass ω := by
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [←mul_assoc]
      rw [←Finset.mul_sum,Law.total,mul_one]
    _=P.mass ω := by
      change (mixLaw (push P d) (givenLaw P d)).mass ω=_
      rw [given_mixture]

theorem sharedSidePair_right (P:Law Ω) (d:Ω→D):
    rightMarg (sharedSidePair P d)=P := by
  rw [CID_marginal_eq _ (sharedSidePair_CID P d),sharedSidePair_left]

theorem sharedSideTriple_support (P:Law Ω) (d:Ω→D) (v:D) (ω ω':Ω)
    (hp:0<(sharedSideTriple P d).mass (v,(ω,ω'))):
    d ω=v ∧ d ω'=v := by
  have aux (x:Ω) (h:d x≠v):
      (push P d).mass v*(givenLaw P d v).mass x=0 := by rw [given_weighted_mass]; simp [h]
  constructor
  · by_contra hn
    change 0<(push P d).mass v*((givenLaw P d v).mass ω*(givenLaw P d v).mass ω') at hp
    rw [←mul_assoc,aux ω hn,zero_mul] at hp
    exact lt_irrefl _ hp
  · by_contra hn
    change 0<(push P d).mass v*((givenLaw P d v).mass ω*(givenLaw P d v).mass ω') at hp
    rw [mul_comm ((givenLaw P d v).mass ω),←mul_assoc,aux ω' hn,zero_mul] at hp
    exact lt_irrefl _ hp

#print axioms sharedSidePair_left
#print axioms sharedSidePair_right
#print axioms sharedSideTriple_support
end FranklEntropy
