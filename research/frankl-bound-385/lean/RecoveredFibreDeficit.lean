import RecoveredSelectedMask
import EntropySharedSideWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
namespace FranklEntropy.RecoveredMask
attribute [local instance] Classical.propDecidable
variable {V C:Type}[Fintype V][Fintype C]

theorem given_trace_support (P:Law V)(f:V→C)(c:C)(v:V)(h:f v≠c):
    (push P f).mass c*(givenLaw P f c).mass v=0:=by
  have H:=given_weighted_mass P f c v
  simpa [h] using H

/-- The native fibre probabilities are not replaced by arbitrary
posteriors. Disjoint trace supports give exact entropy disintegration
for any actual output kernel with the same trace. -/
theorem disjoint_attach_push (M:Law C)(K:C→Law V)(f:V→C)
    (hs:∀c v,f v≠c→M.mass c*(K c).mass v=0):
    attachLaw M K=push (mixLaw M K) (fun v=>(f v,v)):=by
  apply Law.ext_mass
  funext cv
  obtain ⟨c,v⟩:=cv
  change M.mass c*(K c).mass v=(push (mixLaw M K) (fun v=>(f v,v))).mass (c,v)
  rw [push_mass]
  unfold pushMass
  by_cases h:f v=c
  · have hsum:(∑a:C,M.mass a*(K a).mass v)=M.mass c*(K c).mass v:=by
      rw [Finset.sum_eq_single c]
      · intro a _ ha;exact hs a v (fun e=>ha (e.symm.trans h))
      · simp
    rw [←hsum]
    change (mixLaw M K).mass v=_
    rw [Finset.sum_eq_single v]
    · simp [h]
    · intro w _ hw;simp [hw]
    · simp
  · rw [hs c v h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro w _
    by_cases e:w=v
    · subst w;simp [h]
    · simp [e]

theorem disjoint_mix_observation (M:Law C)(K:C→Law V)(f:V→C)
    (hs:∀c v,f v≠c→M.mass c*(K c).mass v=0):push (mixLaw M K) f=M:=by
  have H:=congrArg leftMarg (disjoint_attach_push M K f hs)
  rw [attach_left,leftMarg_eq_push,push_comp] at H
  exact H.symm

theorem disjoint_mix_entropy (M:Law C)(K:C→Law V)(f:V→C)
    (hs:∀c v,f v≠c→M.mass c*(K c).mass v=0):
    H (mixLaw M K)=H M+∑c:C,M.mass c*H (K c):=by
  have hi:Function.Injective (fun v:V=>(f v,v)):=fun _ _ h=>congrArg Prod.snd h
  have H1:=H_attach M K
  rw [disjoint_attach_push M K f hs,H_push_inj _ hi] at H1
  exact H1

theorem trace_fibre_deficit (P:Law V)(f:V→C)(K:C→Law V)
    (hs:∀c v,f v≠c→(push P f).mass c*(K c).mass v=0):
    H P-H (mixLaw (push P f) K)=
      ∑c:C,(push P f).mass c*(H (givenLaw P f c)-H (K c)):=by
  have E:H P=H (push P f)+∑c:C,(push P f).mass c*H (givenLaw P f c):=by
    have H0:=joint_given_attach P f id
    simp_rw [push_id] at H0
    have hi:Function.Injective (fun v:V=>(f v,v)):=fun _ _ h=>congrArg Prod.snd h
    have H1:=H_attach (push P f) (givenLaw P f)
    rw [←H0] at H1
    unfold joint at H1
    change H (push P (fun v:V=>(f v,v)))=H (push P f)+∑c:C,(push P f).mass c*H (givenLaw P f c) at H1
    rw [H_push_inj _ hi] at H1
    exact H1
  rw [E,disjoint_mix_entropy _ _ f hs]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

theorem pair_entry_left (R:Law (V×V))(a b:V):R.mass (a,b)≤(leftMarg R).mass a:=by
  change R.mass (a,b)≤∑v:V,R.mass (a,v)
  exact Finset.single_le_sum (fun v _=>R.nonneg (a,v)) (Finset.mem_univ b)
theorem pair_entry_right (R:Law (V×V))(a b:V):R.mass (a,b)≤(rightMarg R).mass b:=by
  change R.mass (a,b)≤∑v:V,R.mass (v,b)
  exact Finset.single_le_sum (fun v _=>R.nonneg (v,b)) (Finset.mem_univ a)

/-- Any actual balanced pair of fibre rows remains in that same trace
after join. No global injectivity of the trace is required. -/
theorem balanced_trace_support (P:Law V)(f:V→C)(join:V→V→V)
    (jt:∀u v,f u=f v→f (join u v)=f u)(c:C)(R:Law (V×V))
    (l:leftMarg R=givenLaw P f c)(r:rightMarg R=givenLaw P f c)
    (v:V)(h:f v≠c):
    (push P f).mass c*(push R (fun z=>join z.1 z.2)).mass v=0:=by
  by_cases hc:(push P f).mass c=0
  · rw [hc,zero_mul]
  apply mul_eq_zero_of_right
  rw [push_mass]
  unfold pushMass
  apply Finset.sum_eq_zero
  intro z _
  by_cases e:join z.1 z.2=v
  · rw [ite_eq_left e]
    apply le_antisymm _ (R.nonneg z)
    by_cases a:f z.1=c
    · have no:f z.2≠c:=fun b=>h (e ▸ ((jt z.1 z.2 (a.trans b.symm)).trans a))
      exact (pair_entry_right R z.1 z.2).trans_eq
        ((congrArg (fun L:Law V=>L.mass z.2) r).trans
          ((mul_eq_zero.mp (given_trace_support P f c z.2 no)).resolve_left hc))
    · exact (pair_entry_left R z.1 z.2).trans_eq
        ((congrArg (fun L:Law V=>L.mass z.1) l).trans
          ((mul_eq_zero.mp (given_trace_support P f c z.1 a)).resolve_left hc))
  · rw [ite_eq_right e]

theorem independent_trace_deficit (P:Law V)(f:V→C)(join:V→V→V)
    (jt:∀u v,f u=f v→f (join u v)=f u):
    H P-H (mixLaw (push P f) (fun c=>push (independent (givenLaw P f c) (givenLaw P f c))
      (fun ab=>join ab.1 ab.2)))=
    ∑c:C,(push P f).mass c*(H (givenLaw P f c)-
      H (push (independent (givenLaw P f c) (givenLaw P f c)) (fun ab=>join ab.1 ab.2))):=by
  apply trace_fibre_deficit P f _ 
  intro c v h
  exact balanced_trace_support P f join jt c _ (independent_left_marg _ _)
    (independent_right_marg _ _) v h

#print axioms trace_fibre_deficit
#print axioms balanced_trace_support
#print axioms independent_trace_deficit
end FranklEntropy.RecoveredMask
