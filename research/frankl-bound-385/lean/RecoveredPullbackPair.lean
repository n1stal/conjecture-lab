import RecoveredAdaptiveDiag
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V A B:Type}[Fintype V][Fintype A][Fintype B]

/-- An exact finite-law pushforward identity need only hold on rows of
nonzero probability. -/
theorem push_congr_active (P:Law A)(f g:A→B)
    (h:∀a,P.mass a≠0→f a=g a):push P f=push P g:=by
  apply Law.ext_mass
  funext b
  unfold push pushMass
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:P.mass a=0
  · simp [ha]
  · rw [h a ha]

variable [Nonempty V]
def pickBack(g:V→A)(a:A):V:=if h:∃v,g v=a then Classical.choose h else Classical.choice inferInstance

theorem pickBack_of_range (g:V→A)(a:A)(h:a∈Set.range g):g (pickBack g a)=a:=by
  change ∃v,g v=a at h
  unfold pickBack
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem pickBack_left (g:V→A)(hg:Function.Injective g)(v:V):pickBack g (g v)=v:=
  hg (pickBack_of_range g (g v) ⟨v,rfl⟩)

def pullbackPair {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(D:Fin n→Perturbation):Law (V×V):=
  push (adaptivePair n D (push P g)) (fun z=>(pickBack g z.1,pickBack g z.2))

theorem pullback_left {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(hg:Function.Injective g)(D:Fin n→Perturbation):
    leftMarg (pullbackPair P g D)=P:=by
  rw [leftMarg_eq_push,pullbackPair,push_comp]
  have E:Prod.fst∘(fun z=>(pickBack g z.1,pickBack g z.2))=pickBack g∘Prod.fst:=rfl
  rw [E,←push_comp,←leftMarg_eq_push,adaptivePair_left,push_comp]
  have h:pickBack g∘g=id:=funext (pickBack_left g hg)
  rw [h,push_id]

theorem pullback_right {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(hg:Function.Injective g)(D:Fin n→Perturbation):
    rightMarg (pullbackPair P g D)=P:=by
  rw [rightMarg_eq_push,pullbackPair,push_comp]
  have E:Prod.snd∘(fun z=>(pickBack g z.1,pickBack g z.2))=pickBack g∘Prod.snd:=rfl
  rw [E,←push_comp,←rightMarg_eq_push,adaptivePair_right,push_comp]
  have h:pickBack g∘g=id:=funext (pickBack_left g hg)
  rw [h,push_id]

theorem pullback_pair_observation {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(D:Fin n→Perturbation):
    push (pullbackPair P g D) (fun z=>(g z.1,g z.2))=adaptivePair n D (push P g):=by
  let Q:=adaptivePair n D (push P g)
  unfold pullbackPair
  rw [push_comp]
  trans push Q id
  · apply push_congr_active Q
    intro ab hab
    have ha:ab.1∈Set.range g:=by
      by_contra h
      have hw:(push P g).mass ab.1=0:=by rw [push_mass];exact pushMass_outside P.mass (f:=g) h
      have L:=pair_entry_left Q ab.1 ab.2
      rw [show leftMarg Q=push P g from adaptivePair_left _ _ _,hw] at L
      exact hab (le_antisymm L (Q.nonneg _))
    have hb:ab.2∈Set.range g:=by
      by_contra h
      have hw:(push P g).mass ab.2=0:=by rw [push_mass];exact pushMass_outside P.mass (f:=g) h
      have L:=pair_entry_right Q ab.1 ab.2
      rw [show rightMarg Q=push P g from adaptivePair_right _ _ _,hw] at L
      exact hab (le_antisymm L (Q.nonneg _))
    exact Prod.ext (pickBack_of_range g _ ha) (pickBack_of_range g _ hb)
  · exact push_id Q

def adaptiveOut {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(join:V→V→V)(D:Fin n→Perturbation):Law V:=
  push (pullbackPair P g D) (fun z=>join z.1 z.2)

theorem adaptiveOut_observation {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(join:V→V→V)
    (hj:∀a b i,g (join a b) i=(g a i||g b i))(D:Fin n→Perturbation):
    push (adaptiveOut P g join D) g=push (adaptivePair n D (push P g)) (unionBits id):=by
  unfold adaptiveOut
  rw [push_comp,←pullback_pair_observation P g D,push_comp]
  congr 1
  funext ab i
  exact hj ab.1 ab.2 i

theorem adaptiveOut_entropy {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(hg:Function.Injective g)(join:V→V→V)
    (hj:∀a b i,g (join a b) i=(g a i||g b i))(D:Fin n→Perturbation):
    H (adaptiveOut P g join D)=H (push (adaptivePair n D (push P g)) (unionBits id)):=by
  rw [←adaptiveOut_observation P g join hj D,H_push_inj _ hg]

theorem adaptiveOut_diag {n:ℕ}(P:Law V)(g:V→Fin n→Bool)(join:V→V→V)
    (hj:∀a b i,g (join a b) i=(g a i||g b i))(D:Fin n→Perturbation)(i:Fin n):
    (push (adaptiveOut P g join D) (bit g i)).mass false≤diagMass (push P g) (D i) i:=by
  rw [show bit g i=(fun a:Fin n→Bool=>a i)∘g from rfl,←push_comp,
    adaptiveOut_observation P g join hj D,push_comp]
  exact all_cores_coupled_upper _ _ _ _

theorem adaptiveOut_trace {C:Type}[Fintype C] {n:ℕ}(P:Law V)(f:V→C)(join:V→V→V)
    (jt:∀u v,f u=f v→f (join u v)=f u)(g:V→Fin n→Bool)(hg:Function.Injective g)(D:C→Fin n→Perturbation)
    (c:C)(v:V)(h:f v≠c):(push P f).mass c*(adaptiveOut (givenLaw P f c) g join (D c)).mass v=0:=
  balanced_trace_support P f join jt c _ (pullback_left _ _ hg _) (pullback_right _ _ hg _) v h

#print axioms pullback_pair_observation
#print axioms adaptiveOut_entropy
#print axioms adaptiveOut_diag
#print axioms adaptiveOut_trace
end FranklEntropy.RecoveredMask
