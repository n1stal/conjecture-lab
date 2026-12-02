module
public import UnboundedBasics

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {d:ℕ}

theorem slack_block_intersection (O:DotIso (Site d)) (e:ℕ) (he:SlackGood O e)
    (p:Fin 3) (T:Finset (Site d)) (ht:T.card≤2*d) :
    Module.finrank K (imageBlock O p⊓supportSpace T : Submodule K (Vec (Site d)))≤e := by
  have hc:d≤Tᶜ.card:=by
    rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  have h:=he p Tᶜ
  rw [min_eq_left hc] at h
  have hr:=rank_restrict_inf (imageBlock O p) Tᶜ
  rw [compl_compl,imageBlock_finrank] at hr
  change projRank O p Tᶜ+_ = d at hr
  omega

def invSpace (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :=
  (compSpace O i T).map O.val.symm.toLinearMap

theorem invSpace_mask_zero (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d))
    {x:Vec (Site d)} (hx:x∈invSpace O i T) : blockMask d i x=0 := by
  obtain ⟨u,hu,rfl⟩:=Submodule.mem_map.mp hx
  exact (orthogonal_image_iff O i u).mp hu.2

theorem invSpace_block_intersection (O:DotIso (Site d)) (e:ℕ) (he:SlackGood O e)
    (i p:Fin 3) (T:Finset (Site d)) (ht:T.card≤2*d) :
    Module.finrank K (invSpace O i T⊓blockSpace d p : Submodule K (Vec (Site d)))≤e := by
  let V:Submodule K (Vec (Site d)):=invSpace O i T⊓blockSpace d p
  have h:V.map O.val.toLinearMap≤ imageBlock O p⊓supportSpace T := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨Submodule.mem_map.mpr ⟨x,hx.2,rfl⟩,?_⟩
    obtain ⟨u,hu,hux⟩:=Submodule.mem_map.mp hx.1
    have h':O.val x=u:=by rw [←hux]; simp
    exact h' ▸ hu.1
  have hh:=Submodule.finrank_mono h
  rw [O.val.finrank_map_eq] at hh
  exact hh.trans (slack_block_intersection O e he p T ht)

def blockImage (D:Submodule K (Vec (Site d))) (j:Fin 3) := D.map (blockMask d j)

def splitSpace (D:Submodule K (Vec (Site d))) (j k:Fin 3) :=
  blockImage D j⊔blockImage D k

theorem blockImage_le (D:Submodule K (Vec (Site d))) (j:Fin 3) :
    blockImage D j≤blockSpace d j := by
  rintro _ ⟨x,hx,rfl⟩
  exact blockMask_mem j x

theorem blockSpaces_disjoint (j k:Fin 3) (hjk:j≠k) :
    Disjoint (blockSpace d j) (blockSpace d k) := by
  rw [Submodule.disjoint_def]
  intro x hj hk
  rw [←blockMask_eq_self hj,blockMask_eq_zero hjk.symm hk]

theorem blockImage_dim (O:DotIso (Site d)) (e:ℕ) (he:SlackGood O e)
    (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (T:Finset (Site d)) (ht:T.card≤2*d) (D:Submodule K (Vec (Site d)))
    (hD:D≤ invSpace O i T) :
    Module.finrank K D≤Module.finrank K (blockImage D j)+e := by
  let f: D →ₗ[K] Vec (Site d):=(blockMask d j).domRestrict D
  have hr:LinearMap.range f=blockImage D j:=by
    change LinearMap.range ((blockMask d j).comp D.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
    rfl
  have hk:(LinearMap.ker f).map D.subtype≤ invSpace O i T⊓blockSpace d k:=by
    rintro _ ⟨x,hx,rfl⟩
    have hi:=invSpace_mask_zero O i T (hD x.property)
    have hj:blockMask d j x.val=0:=LinearMap.mem_ker.mp hx
    refine ⟨hD x.property,?_⟩
    have hh:=erase_eq_pair j k i hjk hij.symm hik.symm x.val
    rw [hi,hj,add_zero,zero_add] at hh
    change x.val ∈ blockSpace d k
    rw [hh]
    exact blockMask_mem k x.val
  have hdim:=Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have hbound:=invSpace_block_intersection O e he i k T ht
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw [hr] at h
  omega

theorem splitSpace_dim (O:DotIso (Site d)) (e:ℕ) (he:SlackGood O e)
    (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (T:Finset (Site d)) (ht:T.card≤2*d) (D:Submodule K (Vec (Site d)))
    (hD:D≤ invSpace O i T) :
    2*Module.finrank K D≤Module.finrank K (splitSpace D j k)+2*e := by
  have hj:=blockImage_dim O e he i j k hij hik hjk T ht D hD
  have hk:=blockImage_dim O e he i k j hik hij hjk.symm T ht D hD
  have hdis:Disjoint (blockImage D j) (blockImage D k):=
    (blockSpaces_disjoint j k hjk).mono (blockImage_le D j) (blockImage_le D k)
  have h:=Submodule.finrank_sup_add_finrank_inf_eq (blockImage D j) (blockImage D k)
  rw [hdis.eq_bot,finrank_bot,add_zero] at h
  change Module.finrank K (splitSpace D j k)=_ at h
  omega

theorem invSpace_inf_split_le (O:DotIso (Site d)) (i j k:Fin 3)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) (T:Finset (Site d))
    (D:Submodule K (Vec (Site d))) (hD:D≤ invSpace O i T) :
    invSpace O i T⊓splitSpace D j k≤D⊔(invSpace O i T⊓blockSpace d j) := by
  intro w hw
  obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp hw.2
  obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hv
  have hyi:=invSpace_mask_zero O i T (hD hy)
  have hsplit:=erase_eq_pair j k i hjk hij.symm hik.symm y
  rw [hyi,add_zero] at hsplit
  have hz:w+y=blockMask d j (x+y):=by
    rw [←huv,map_add]
    calc
      _ = blockMask d j x + blockMask d k y + (blockMask d j y + blockMask d k y) := congrArg (fun z=>blockMask d j x + blockMask d k y + z) hsplit
      _ = blockMask d j x + blockMask d j y + (blockMask d k y + blockMask d k y) := by abel
      _ = _ := by rw [vec_add_self,add_zero]
  apply Submodule.mem_sup.mpr
  refine ⟨y,hy,w+y,⟨(invSpace O i T).add_mem hw.1 (hD hy),hz ▸ blockMask_mem j (x+y)⟩,?_⟩
  rw [add_comm y,add_assoc,vec_add_self,add_zero]

theorem prefix_rank_lower (O:DotIso (Site d)) (e:ℕ) (he:SlackGood O e)
    (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (T:Finset (Site d)) (ht:T.card≤2*d) (D P:Submodule K (Vec (Site d)))
    (hD:D≤ invSpace O i T) (hP:P≤ invSpace O i T) :
    Module.finrank K P+Module.finrank K D≤Module.finrank K (P⊔splitSpace D j k : Submodule K (Vec (Site d)))+3*e := by
  have hsplit:=splitSpace_dim O e he i j k hij hik hjk T ht D hD
  have hsub:P⊓splitSpace D j k≤D⊔(invSpace O i T⊓blockSpace d j):=
    (inf_le_inf_right _ hP).trans (invSpace_inf_split_le O i j k hij hik hjk T D hD)
  have hsubdim:=Submodule.finrank_mono hsub
  have hbound:=invSpace_block_intersection O e he i j T ht
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq D (invSpace O i T⊓blockSpace d j)
  have hsum':=Submodule.finrank_sup_add_finrank_inf_eq P (splitSpace D j k)
  omega
end
end QuantumCover
