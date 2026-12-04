module
public import WalshMomentLinear
public import BinaryLabel
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Ring.GeomSum

/-! Integer Walsh moments are optimized by standard binary-order sorting. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

lemma pivot_order {n}(v:H n)(i:Fin n)(hi:v i=1)(hh:∀j:Fin n,i<j→v j=0)
    (x:H n)(hx:x i=0):label x<label (x+v):=by
  apply label_highest_lt x (x+v) i hx
  · simp[Pi.add_apply,hx,hi]
  · intro j hj; simp[Pi.add_apply,hh j hj]

/-- Each polarization really is a permutation of the same multiset. -/
lemma polarize_permutation {n}(v:H n)(i:Fin n)(hi:v i=1)(f:H n→ℝ):
    ∃p:Equiv.Perm (H n),polarize v i f=f∘p:=by
  classical
  let bad:H n→Prop:=fun x=>if x i=0 then f x<f (x+v) else f (x+v)<f x
  have flip (x:H n):bad (x+v)↔bad x:=by
    rcases bit_cases (x i) with hx|hx
    · simp [bad,Pi.add_apply,hx,hi,bit_self,h_add_flip]
    · simp [bad,Pi.add_apply,hx,hi,bit_self,h_add_flip]
  let q:H n→H n:=fun x=>if bad x then x+v else x
  have invol:Function.Involutive q:=by
    intro x
    by_cases h:bad x
    · simp[q,h,(flip x).2 h,h_add_flip]
    · simp[q,h]
  let p:Equiv.Perm (H n):=invol.toPerm q
  refine ⟨p,?_⟩
  funext x
  by_cases h:x i=0
  · by_cases hf:f x<f (x+v)
    · simp[polarize,h,p,q,bad,hf,max_eq_right hf.le]
    · simp[polarize,h,p,q,bad,hf,max_eq_left (le_of_not_gt hf)]
  · by_cases hf:f (x+v)<f x
    · simp[polarize,h,p,q,bad,hf,min_eq_right hf.le]
    · simp[polarize,h,p,q,bad,hf,min_eq_left (le_of_not_gt hf)]

lemma cost_strict {n}(f:H n→ℝ)(v:H n)(i:Fin n)(hi:v i=1)
    (hh:∀j:Fin n,i<j→v j=0)(x:H n)(hx:x i=0)(hinv:f x<f (x+v)):
    sortingCost (polarize v i f)<sortingCost f:=by
  classical
  let g:=polarize v i f
  let w:H n→ℝ:=fun y=>(label y:ℝ)
  have pair (y:H n):w y*g y+w (y+v)*g (y+v)≤w y*f y+w (y+v)*f (y+v):=by
    by_cases hy:y i=0
    · have hyl:(y+v) i≠0:=by simp[Pi.add_apply,hy,hi]
      have hw:w y<w (y+v):=by
        change (label y:ℝ)<(label (y+v):ℝ)
        exact_mod_cast pivot_order v i hi hh y hy
      dsimp[g,polarize]
      have hyl': y i+v i≠0 := hyl
      rw [ite_eq_left hy,ite_eq_right hyl',h_add_flip]
      rcases le_total (f y) (f (y+v)) with h|h
      · rw[max_eq_right h,min_eq_right h]
        nlinarith[mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
      · rw[max_eq_left h,min_eq_left h]
    · have hy1:y i=1:=(bit_cases (y i)).resolve_left hy
      have hy0:(y+v) i=0:=by simp[Pi.add_apply,hy1,hi,bit_self]
      have hw:w (y+v)<w y:=by
        have t:=pivot_order v i hi hh (y+v) hy0
        rw [h_add_flip] at t
        change (label (y+v):ℝ)<(label y:ℝ)
        exact_mod_cast t
      dsimp[g,polarize]
      have hy0': y i+v i=0 := hy0
      rw [ite_eq_right hy,ite_eq_left hy0',h_add_flip]
      rcases le_total (f y) (f (y+v)) with h|h
      · rw[min_eq_left h,max_eq_left h]
      · rw[min_eq_right h,max_eq_right h]
        nlinarith[mul_nonneg (sub_nonneg.mpr hw.le) (sub_nonneg.mpr h)]
  have hp:w x*g x+w (x+v)*g (x+v)<w x*f x+w (x+v)*f (x+v):=by
    have hx1:(x+v) i≠0:=by simp[Pi.add_apply,hx,hi]
    have hw:w x<w (x+v):=by
      change (label x:ℝ)<(label (x+v):ℝ)
      exact_mod_cast pivot_order v i hi hh x hx
    dsimp[g,polarize]
    have hx1': x i+v i≠0 := hx1
    rw [ite_eq_left hx,ite_eq_right hx1',h_add_flip,max_eq_right hinv.le,min_eq_right hinv.le]
    nlinarith[mul_pos (sub_pos.mpr hw) (sub_pos.mpr hinv)]
  have hs:=Finset.sum_lt_sum (fun y (_:y∈(Finset.univ:Finset (H n)))=>pair y)
    ⟨x,Finset.mem_univ x,hp⟩
  have heg : (∑ y:H n,w (y+v)*g (y+v))=∑ y:H n,w y*g y := by
    simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight v) (fun y=>w y*g y)
  have hef : (∑ y:H n,w (y+v)*f (y+v))=∑ y:H n,w y*f y := by
    simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight v) (fun y=>w y*f y)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,heg,hef] at hs
  unfold sortingCost
  dsimp[g,w] at hs
  linarith

lemma sorted_unique {n}(f g:H n→ℝ)(hf:sortedCB f)(hg:sortedCB g)
    (p:Equiv.Perm (H n))(hp:g=f∘p):f=g:=by
  classical
  have count (t:ℝ):(Finset.univ.filter (fun x=>t≤f x)).card=
      (Finset.univ.filter (fun x=>t≤g x)).card:=by
    rw[hp]
    apply Finset.card_bij' (fun x _=>p.symm x) (fun x _=>p x)
    · intro x hx; simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
      simpa using hx
    · intro x hx; simpa using hx
    · simp
    · simp
  funext x
  apply le_antisymm
  · by_contra h
    have hfg:g x<f x:=lt_of_not_ge h
    let A:=Finset.univ.filter (fun y=>f x≤g y)
    let B:=Finset.univ.filter (fun y=>f x≤f y)
    have hab:A⊆B:=by
      intro y hy
      have hy':f x≤g y:=(Finset.mem_filter.mp hy).2
      have hl:label y<label x:=by
        by_contra hh
        have hge:=hg x y (le_of_not_gt hh)
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf y x hl.le⟩
    have hnot:x∉A:=by simp[A,hfg.not_ge]
    have hin:x∈B:=by simp[B]
    have hl: A.card<B.card:=Finset.card_lt_card (lt_of_le_of_ne hab (fun he=>hnot (he.symm▸hin)))
    have he:=count (f x)
    change B.card=A.card at he
    omega
  · by_contra h
    have hfg:f x<g x:=lt_of_not_ge h
    let A:=Finset.univ.filter (fun y=>g x≤f y)
    let B:=Finset.univ.filter (fun y=>g x≤g y)
    have hab:A⊆B:=by
      intro y hy
      have hy':g x≤f y:=(Finset.mem_filter.mp hy).2
      have hl:label y<label x:=by
        by_contra hh
        have hge:=hf x y (le_of_not_gt hh)
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg y x hl.le⟩
    have hnot:x∉A:=by simp[A,hfg.not_ge]
    have hin:x∈B:=by simp[B]
    have hl:A.card<B.card:=Finset.card_lt_card (lt_of_le_of_ne hab (fun he=>hnot (he.symm▸hin)))
    have he:=count (g x)
    change A.card=B.card at he
    omega

/-- Sorted Schmidt labels maximize every positive integer Walsh moment. -/
theorem sortedCB_maximizes_moment {n}(f:H n→ℝ)(hf:∀x,0≤f x)(hs:sortedCB f)
    (r:ℕ)(hr:0<r)(p:Equiv.Perm (H n)):
    powerMoment (f∘p) r≤powerMoment f r:=by
  classical
  let M:Equiv.Perm (H n)→ℝ:=fun q=>powerMoment (f∘q) r
  obtain ⟨q0,_,hq0⟩:=Finset.exists_max_image Finset.univ M
    ⟨Equiv.refl _,Finset.mem_univ _⟩
  let S:Finset (Equiv.Perm (H n)):=Finset.univ.filter (fun q=>M q=M q0)
  have hS:S.Nonempty:=⟨q0,by simp[S]⟩
  obtain ⟨q,hq,hmin⟩:=Finset.exists_min_image S (fun q=>sortingCost (f∘q)) hS
  let g:=f∘q
  have hg:sortedCB g:=by
    intro x y hxy
    by_contra hn
    have hinv:g x<g y:=lt_of_not_ge hn
    have hne:x≠y:=fun he=>by subst y; exact (lt_irrefl _ hinv)
    obtain ⟨i,hi,hh⟩:=largest_diff x y hne
    have hxi:x i=0:=by
      rcases bit_cases (x i) with h|h
      · exact h
      · have hyi:y i=0:=(bit_cases (y i)).resolve_right (fun he=>hi (h.trans he.symm))
        exact False.elim ((not_lt_of_ge hxy) (label_highest_lt y x i hyi h (fun j hj=>(hh j hj).symm)))
    have hyi:y i=1:=(bit_cases (y i)).resolve_left (fun he=>hi (hxi.trans he.symm))
    let v:=x+y
    have hvi:v i=1:=by simp[v,Pi.add_apply,hxi,hyi]
    have hvh:∀j:Fin n,i<j→v j=0:=by intro j hj; simp[v,Pi.add_apply,hh j hj,bit_self]
    have hflip:x+v=y:=by dsimp[v]; rw[←add_assoc,h_self,zero_add]
    obtain ⟨σ,hσ⟩:=polarize_permutation v i hvi g
    let q':Equiv.Perm (H n):=σ.trans q
    have hq':f∘q'=polarize v i g:=hσ.symm
    have hpol:powerMoment g r≤powerMoment (polarize v i g) r:=by
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Ne.symm (Nat.ne_of_lt hr))
      exact powerMoment_polarize g (fun j=>hf (q j)) k v i hvi
    have hM:M q'≥M q:=by
      change powerMoment g r≤powerMoment (f∘q') r
      rw [hq']
      exact hpol
    have hMq:M q=M q0:=(Finset.mem_filter.mp hq).2
    have hq'S:q'∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (hq0 q' (Finset.mem_univ _)) (hMq ▸ hM)⟩
    have hcost:=cost_strict g v i hvi hvh x hxi (by rw[hflip];exact hinv)
    rw [←hq'] at hcost
    exact (not_lt_of_ge (hmin q' hq'S)) hcost
  have he:f=g:=sorted_unique f g hs hg q rfl
  have hmax:=hq0 p (Finset.mem_univ _)
  have hqM: M q=M q0:=(Finset.mem_filter.mp hq).2
  rw[←hqM] at hmax
  change powerMoment (f∘p) r≤powerMoment g r at hmax
  simpa only[←he] using hmax

#print axioms label_injective
#print axioms sortedCB_maximizes_moment
end E27
end
