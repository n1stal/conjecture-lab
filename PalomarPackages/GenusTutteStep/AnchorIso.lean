module
public import AnchorRank
public import Mathlib.Combinatorics.Matroid.Map
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {m:ℕ} {s:Fin m→ℕ}

def groundGroup (M:Matroid E)(a:AnchorData M m s):Fin m⊕Bool→Finset E
  | Sum.inl i => a.val i
  | Sum.inr false => loopGroup M
  | Sum.inr true => coloopGroup M

theorem groundGroup_disjoint (M:Matroid E)(a:AnchorData M m s)(i j:Fin m⊕Bool)(hij:i≠j):
    Disjoint (groundGroup M a i) (groundGroup M a j) := by
  rcases i with i|b <;> rcases j with j|c
  · exact anchor_class_disjoint M a i j (fun h=>hij (congrArg Sum.inl h))
  · cases c
    · exact anchor_loop_disjoint M a i
    · exact anchor_coloop_disjoint M a i
  · cases b
    · exact (anchor_loop_disjoint M a j).symm
    · exact (anchor_coloop_disjoint M a j).symm
  · cases b <;> cases c
    · exact False.elim (hij rfl)
    · exact loop_coloop_disjoint M
    · exact (loop_coloop_disjoint M).symm
    · exact False.elim (hij rfl)

theorem groundGroup_cover (M:Matroid E)(hM:M.E=Set.univ)(a:AnchorData M m s)(x:E):
    ∃i,x∈groundGroup M a i := by
  have h:x∈((univ:Finset (Fin m)).biUnion a.val)∪loopGroup M∪coloopGroup M:=by
    rw [anchor_cover M hM a];exact mem_univ _
  rw [mem_union,mem_union] at h
  rcases h with (h|h)|h
  · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
    exact ⟨Sum.inl i,hi⟩
  · exact ⟨Sum.inr false,h⟩
  · exact ⟨Sum.inr true,h⟩

def groupSigma (M:Matroid E)(hM:M.E=Set.univ)(a:AnchorData M m s):
    (Σi:Fin m⊕Bool,↥(groundGroup M a i))≃E :=
  Equiv.ofBijective (fun x=>x.2.val) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      change x.val=y.val at h
      have hij:i=j:=by
        by_contra hn
        exact Finset.disjoint_left.mp (groundGroup_disjoint M a i j hn) x.property (h.symm ▸ y.property)
      subst j
      have hxy:x=y:=Subtype.ext h
      subst y
      rfl
    · intro x
      obtain ⟨i,hi⟩:=groundGroup_cover M hM a x
      exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩)

theorem groupSigma_apply (M:Matroid E)(hM:M.E=Set.univ)(a:AnchorData M m s)
    (i:Fin m⊕Bool)(x:↥(groundGroup M a i)):
    groupSigma M hM a ⟨i,x⟩=x.val := rfl

theorem ground_group_card_eq (M:Matroid E)(M':Matroid E')
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card)
    (i:Fin m⊕Bool): (groundGroup M a i).card=(groundGroup M' a' i).card := by
  rcases i with i|b
  · exact (a.property.2.2 i).trans (a'.property.2.2 i).symm
  · cases b
    · exact hL
    · exact hC

def anchorLocalEquiv (M:Matroid E)(M':Matroid E')
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card)
    (i:Fin m⊕Bool): ↥(groundGroup M a i)≃↥(groundGroup M' a' i) :=
  Fintype.equivOfCardEq (by simpa using ground_group_card_eq M M' a a' hL hC i)

def anchorRelabel (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card):
    E≃E' :=
  (groupSigma M hM a).symm.trans ((Equiv.sigmaCongrRight (anchorLocalEquiv M M' a a' hL hC)).trans
    (groupSigma M' hM' a'))

theorem anchorRelabel_inGroup (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card)
    (i:Fin m⊕Bool)(x:E)(hx:x∈groundGroup M a i):
    anchorRelabel M M' hM hM' a a' hL hC x∈groundGroup M' a' i := by
  have he:groupSigma M hM a ⟨i,⟨x,hx⟩⟩=x:=rfl
  have hsym:(groupSigma M hM a).symm x=⟨i,⟨x,hx⟩⟩:=by
    apply (groupSigma M hM a).injective
    rw [Equiv.apply_symm_apply,he]
  unfold anchorRelabel
  rw [Equiv.trans_apply,hsym]
  change (anchorLocalEquiv M M' a a' hL hC i ⟨x,hx⟩).val∈groundGroup M' a' i
  exact Subtype.property _

theorem anchorRelabel_group_map (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card)
    (i:Fin m⊕Bool):
    (groundGroup M a i).map (anchorRelabel M M' hM hM' a a' hL hC).toEmbedding=groundGroup M' a' i := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    exact anchorRelabel_inGroup M M' hM hM' a a' hL hC i x hx
  · rw [card_map,ground_group_card_eq M M' a a' hL hC i]

theorem meetingClasses_map (e:E≃E')(A:Fin m→Finset E)(A':Fin m→Finset E')
    (hmap:∀i,(A i).map e.toEmbedding=A' i)(S:Finset E):
    meetingClasses A S=meetingClasses A' (S.map e.toEmbedding) := by
  ext i
  rw [mem_meetingClasses,mem_meetingClasses,←hmap,←Finset.map_inter]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨e x,mem_map.mpr ⟨x,hx,rfl⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩:=mem_map.mp hy
    exact ⟨x,hx⟩

theorem anchor_rank_iso (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (a:AnchorData M m s)(a':AnchorData M' m s)
    (hL:(loopGroup M).card=(loopGroup M').card)(hC:(coloopGroup M).card=(coloopGroup M').card)
    (hR:∀J:Finset (Fin m),rankN M (J.biUnion a.val)=rankN M' (J.biUnion a'.val)):
    ∃e:E≃E',M.mapEquiv e=M' := by
  let e:=anchorRelabel M M' hM hM' a a' hL hC
  have hmap (i:Fin m):(a.val i).map e.toEmbedding=a'.val i :=
    anchorRelabel_group_map M M' hM hM' a a' hL hC (Sum.inl i)
  have hcmap:(coloopGroup M).map e.toEmbedding=coloopGroup M' :=
    anchorRelabel_group_map M M' hM hM' a a' hL hC (Sum.inr true)
  have hr (S:Finset E):rankN M S=rankN M' (S.map e.toEmbedding) := by
    rw [rankN_anchor_formula M hM a S,rankN_anchor_formula M' hM' a' (S.map e.toEmbedding)]
    rw [←meetingClasses_map e a.val a'.val hmap S,hR]
    rw [←hcmap,←Finset.map_inter,card_map]
  refine ⟨e,Matroid.ext_indep ?_ ?_⟩
  · rw [mapEquiv_ground_eq,hM,hM',Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  · intro I _
    rw [mapEquiv_indep_iff]
    let T:=I.toFinite.toFinset
    let S:=T.map e.symm.toEmbedding
    have hT:(T:Set E')=I := Set.Finite.coe_toFinset _
    have hS:(S:Set E)=e.symm '' I:=by
      rw [←hT]
      change (↑(T.map e.symm.toEmbedding):Set E)=_
      rw [coe_map]
      rfl
    have hsmap:S.map e.toEmbedding=T:=by
      ext x
      simp [S]
    have heq:=hr S
    rw [hsmap] at heq
    rw [←hS,←hT,Matroid.indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet _),
      Matroid.indep_iff_eRk_eq_encard_of_finite (Finset.finite_toSet _),
      ← rankN_cast,← rankN_cast,Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard]
    rw [heq,show S.card=T.card from card_map _]

#print axioms anchor_rank_iso
end
end GenusTutteStep
