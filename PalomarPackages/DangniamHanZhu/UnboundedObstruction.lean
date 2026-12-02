module
public import UnboundedExistence
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem gap_parameters_stronger (k:ℕ) : k*(gapL k+gapE k)<gapD k := by
  let t:=gapT k
  let e:=gapE k
  have hkt:2*k+4=t:=rfl
  have ht:4≤t:=by omega
  have he:1≤e:=(gap_parameters k).2.1
  have htke:t*t=2*k*t+4*t:=by nlinarith
  have hm:=congrArg (fun x:ℕ=>x*e) htke
  have hp:=Nat.mul_le_mul_right e (show k≤t by omega)
  have htE:1≤t*e:=Nat.mul_pos (by omega) (by omega)
  change k*(100*t*e+e)<100*t^2*e
  nlinarith only [hm,hp,htE]

def FamilyTwoBasis (m:Fin k→Setting (Site d)) : Prop :=
  ∀ v x y z,m x v=m y v ∨ m x v=m z v ∨ m y v=m z v

theorem exists_missing_near (m:Fin k→Setting (Site d)) (htwo:FamilyTwoBasis m) :
    ∃ p:Fin 3,∀ x:Fin k,d≤(changed (m x) p).card := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨x,hx⟩:=hn 0
  obtain ⟨y,hy⟩:=hn 1
  obtain ⟨z,hz⟩:=hn 2
  let S:=changed (m x) 0∪changed (m y) 1∪changed (m z) 2
  have hS:S.card≤(changed (m x) 0).card+(changed (m y) 1).card+(changed (m z) 2).card:=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hct:S.card<Fintype.card (Site d):=by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    omega
  have hneq:S≠univ:=by
    intro h
    rw [h,card_univ] at hct
    omega
  obtain ⟨v,hv⟩:∃v:Site d,v∉S:=by
    by_contra h
    push Not at h
    exact hneq (eq_univ_of_forall h)
  have hxv:m x v=0:=by
    by_contra h
    exact hv (mem_union_left _ (mem_union_left _ (by simpa using h)))
  have hyv:m y v=1:=by
    by_contra h
    exact hv (mem_union_left _ (mem_union_right _ (by simpa using h)))
  have hzv:m z v=2:=by
    by_contra h
    exact hv (mem_union_right _ (by simpa using h))
  have hh:=htwo v x y z
  rw [hxv,hyv,hzv] at hh
  omega

theorem blockMask_range (d:ℕ) (p:Fin 3) :
    LinearMap.range (blockMask d p)=blockSpace d p := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact blockMask_mem p w
  · intro hx
    exact ⟨x,blockMask_eq_self hx⟩

theorem map_test_rank_other (O:DotIso (Site d)) (m:Setting (Site d)) (i p:Fin 3)
    (hip:i≠p) : Module.finrank K ((test O m).map (blockMask d p))≤
      Module.finrank K (LinearMap.range (rem O m i)) := by
  let g:compSpace O i (changed m i) →ₗ[K] Vec (Site d) :=
    (blockMask d p).comp (O.val.symm.toLinearMap.comp (compSpace O i (changed m i)).subtype)
  have h:((test O m).map (blockMask d p))=(LinearMap.range (rem O m i)).map g := by
    rw [←LinearMap.range_comp]
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨⟨w,hw⟩,?_⟩
      change blockMask d p (O.val.symm (rem O m i ⟨w,hw⟩).val)=blockMask d p w
      rw [rem_val,remainder_apply,LinearEquiv.symm_apply_apply,mask_add_cross i p hip]
    · rintro ⟨w,rfl⟩
      refine ⟨w.val,w.property,?_⟩
      change blockMask d p w.val=blockMask d p (O.val.symm (rem O m i w).val)
      rw [rem_val,remainder_apply,LinearEquiv.symm_apply_apply,mask_add_cross i p hip]
  rw [h]
  exact Submodule.finrank_map_le _ _

theorem family_project_small (O:DotIso (Site d)) (e l:ℕ)
    (he:SlackGood O e) (hl:RadicalGood O e l) (m:Setting (Site d)) (p:Fin 3)
    (hfar:d≤(changed m p).card) :
    Module.finrank K ((test O m).map (blockMask d p))≤l+e := by
  obtain ⟨i,hi⟩:=dominant_type m
  by_cases h:i=p
  · subst i
    exact (Submodule.finrank_map_le _ _).trans (Nat.le_of_lt (test_far_dim O e l he hl m p hi hfar))
  · have hr:=test_remainder_small O e l he hl m i hi
    have hh:=map_test_rank_other O m i p h
    omega

theorem finrank_finset_sup_bound {ι:Type*} [DecidableEq ι] (f:ι→Submodule K (Vec (Site d)))
    (s:Finset ι) (q:ℕ) (h:∀i∈s,Module.finrank K (f i)≤q) :
    Module.finrank K (s.sup f : Submodule K (Vec (Site d)))≤s.card*q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.add_mul]
    have hs:=ih (fun j hj=>h j (mem_insert_of_mem hj))
    have hp:=h i (mem_insert_self _ _)
    have ht:=Submodule.finrank_add_le_finrank_add_finrank (f i) (s.sup f)
    omega

theorem no_two_family (O:DotIso (Site d)) (e l k:ℕ)
    (he:SlackGood O e) (hl:RadicalGood O e l) (hmargin:k*(l+e)<d)
    (m:Fin k→Setting (Site d)) (htwo:FamilyTwoBasis m) :
    (⨆i,test O (m i))≠⊤ := by
  classical
  obtain ⟨p,hp⟩:=exists_missing_near m htwo
  let f:Fin k→Submodule K (Vec (Site d)):=fun i=>(test O (m i)).map (blockMask d p)
  have hbound:=finrank_finset_sup_bound f univ (l+e) (fun i _=>family_project_small O e l he hl (m i) p (hp i))
  have hsup:(univ:Finset (Fin k)).sup f=(⨆i,f i):=by
    simp [Finset.sup_eq_iSup]
  rw [hsup,card_univ,Fintype.card_fin] at hbound
  intro hcov
  have hmap:(⨆ i,f i)=(⊤:Submodule K (Vec (Site d))).map (blockMask d p):=by
    rw [←hcov,Submodule.map_iSup]
  rw [hmap,Submodule.map_top,blockMask_range,block_finrank] at hbound
  omega

#print axioms gap_parameters_stronger
#print axioms no_two_family
end
end QuantumCover
