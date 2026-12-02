module
public import AnchorGeometry
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E] {m:ℕ}

theorem geometry_cover (M:Matroid E){s:Fin m→ℕ}{A:Fin m→Finset E}{L C U:Finset E}
    (h:AnchorGeometry M s A L C U)
    (hsize:(∑i,s i)+L.card+C.card=Fintype.card E):
    ((univ:Finset (Fin m)).biUnion A)∪L∪C=univ := by
  have hd₁:Disjoint ((univ:Finset (Fin m)).biUnion A) L:=by
    apply Finset.disjoint_left.mpr
    intro e he hL
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp he
    exact Finset.disjoint_left.mp (h.loop_disjoint i) hi hL
  have hd₂:Disjoint (((univ:Finset (Fin m)).biUnion A)∪L) C:=by
    rw [disjoint_union_left]
    refine ⟨?_,h.LC_disjoint⟩
    apply Finset.disjoint_left.mpr
    intro e he hc
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp he
    exact Finset.disjoint_left.mp (h.coloop_disjoint i) hi hc
  apply eq_univ_of_card
  rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁,card_biUnion]
  · simpa only [h.class_card] using hsize
  · intro i _ j _ hij
    exact h.class_disjoint i j hij

theorem geometry_loops (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    {A:Fin m→Finset E}{L C U:Finset E}(h:AnchorGeometry M s A L C U):L=loopGroup M := by
  have hr:M.eRk (L:Set E)=0:=by rw [← rankN_cast,h.loop_rank];rfl
  have hsub: (L:Set E)⊆M.loops:=
    (M.eRk_eq_zero_iff (by rw [hM]; exact Set.subset_univ _)).mp hr
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    exact mem_loopGroup.mpr (hsub he)
  · rw [h.loop_card]

theorem geometry_compl (M:Matroid E){s:Fin m→ℕ}{A:Fin m→Finset E}{L C U:Finset E}
    (h:AnchorGeometry M s A L C U):U=Cᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    exact mem_compl.mpr (fun hc=>Finset.disjoint_left.mp h.CU_disjoint hc he)
  · rw [h.compl_card, card_compl]

theorem coloop_card_le_rank (M:Matroid E)(hM:M.E=Set.univ):
    (coloopGroup M).card≤M.eRank.toNat := by
  have hr:rankN M (coloopGroup M)=(coloopGroup M).card:=by
    have he: M.Indep (coloopGroup M:Set E):=by rw [coe_coloopGroup];exact M.coloops_indep
    have heq:=he.eRk_eq_encard
    rw [← rankN_cast,Set.encard_coe_eq_coe_finsetCard] at heq
    exact_mod_cast heq
  have h:=rankN_mono M (subset_univ (coloopGroup M))
  rw [hr,whole_rank M hM] at h
  exact h

theorem geometry_coloops (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    {A:Fin m→Finset E}{L C U:Finset E}(h:AnchorGeometry M s A L C U):C=coloopGroup M := by
  have hu:=geometry_compl M h
  have hcr:(C.card:ℕ)≤M.eRank.toNat:=by rw [h.coloop_card]; exact coloop_card_le_rank M hM
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    apply mem_coloopGroup.mpr
    apply Matroid.isColoop_iff_sdiff_not_spanning.mpr
    intro hspan
    have hr:rankN M (univ.erase e)=M.eRank.toNat:=by
      have hq:=hspan.eRk_eq
      rw [hM,←coe_univ,←coe_erase,← rankN_cast] at hq
      have hh := congrArg ENat.toNat hq
      simpa using hh
    have hset:univ.erase e=U∪(C.erase e):=by
      rw [hu]
      ext x
      simp only [mem_erase,mem_univ,and_true,mem_union,mem_compl]
      constructor
      · intro hx
        by_cases hc:x∈C
        · exact Or.inr ⟨hx,hc⟩
        · exact Or.inl hc
      · rintro (hx|hx)
        · exact fun hn=>hx (hn ▸ he)
        · exact hx.1
    rw [hset] at hr
    have hb:=rankN_union_le M U (C.erase e)
    have hb':=rankN_card_le M (C.erase e)
    have hp:0<C.card:=card_pos.mpr ⟨e,he⟩
    rw [h.compl_rank,hr] at hb
    rw [card_erase_of_mem he] at hb'
    omega
  · rw [h.coloop_card]

theorem rank_one_class_subset (M:Matroid E)(hM:M.E=Set.univ)(S:Finset E)
    (hs:S⊆coreElements M)(hr:rankN M S=1):
    ∃e∈coreElements M,e∈S ∧ S⊆classOf M e := by
  have hr':M.eRk (S:Set E)=1:=by rw [← rankN_cast,hr];rfl
  obtain ⟨e,he,hn,hcl⟩:=
    (M.eRk_eq_one_iff (by rw [hM]; exact Set.subset_univ _)).mp hr'
  refine ⟨e,hs he,he,?_⟩
  intro f hf
  apply mem_classOf.mpr
  refine ⟨hs hf,?_⟩
  have hc₁ : M.closure {e}=M.closure (S:Set E):=by
    apply (M.isRkFinite_set {e}).closure_eq_closure_of_subset_of_eRk_ge_eRk
    · exact Set.singleton_subset_iff.mpr he
    · rw [hn.eRk_eq,hr']
  have hc₂ : M.closure {f}=M.closure (S:Set E):=by
    apply (M.isRkFinite_set {f}).closure_eq_closure_of_subset_of_eRk_ge_eRk
    · exact Set.singleton_subset_iff.mpr hf
    · rw [(mem_coreElements.mp (hs hf)).1.eRk_eq,hr']
  exact hc₂.trans hc₁.symm

theorem anchor_placement (M:Matroid E)(hM:M.E=Set.univ) {s:Fin m→ℕ}
    {A:Fin m→Finset E}{L C U:Finset E}(h:AnchorGeometry M s A L C U)
    (hsize:(∑i,s i)+L.card+C.card=Fintype.card E):
    L=loopGroup M ∧ C=coloopGroup M ∧ U=Cᶜ ∧ ∃a:AnchorData M m s,a.val=A := by
  have hL:=geometry_loops M hM h
  have hC:=geometry_coloops M hM h
  have hU:=geometry_compl M h
  have hcover:=geometry_cover M h hsize
  have hsub (i:Fin m):A i⊆coreElements M:=by
    intro e he
    apply mem_coreElements.mpr
    have hl:¬M.IsLoop e:=by
      intro hl
      exact Finset.disjoint_left.mp (h.loop_disjoint i) he (hL.symm ▸ mem_loopGroup.mpr hl)
    have hc:¬M.IsColoop e:=by
      intro hc
      exact Finset.disjoint_left.mp (h.coloop_disjoint i) he (hC.symm ▸ mem_coloopGroup.mpr hc)
    refine ⟨?_,hc⟩
    rw [Matroid.isNonloop_iff]
    exact ⟨hl,by rw [hM];trivial⟩
  choose e he heA hclass using (fun i=>rank_one_class_subset M hM (A i) (hsub i) (h.class_rank i))
  have hdistinct (i j:Fin m)(hij:i≠j):classOf M (e i)≠classOf M (e j):=by
    intro heq
    have hu : A i∪A j⊆classOf M (e i):=by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hclass i hx
      · exact heq.symm ▸ hclass j hx
    have hr:=rankN_mono M hu
    rw [h.class_pair_rank i j hij,classOf_rank hM (he i)] at hr
    omega
  have hcoreCover : ∀x∈coreElements M,∃i,x∈A i:=by
    intro x hx
    have hm:x∈((univ:Finset (Fin m)).biUnion A)∪L∪C:=by rw [hcover];exact mem_univ _
    rw [mem_union,mem_union] at hm
    rcases hm with (hm|hm)|hm
    · obtain ⟨i,_,hm⟩:=mem_biUnion.mp hm
      exact ⟨i,hm⟩
    · exact False.elim ((mem_coreElements.mp hx).1.not_isLoop (mem_loopGroup.mp (hL ▸ hm)))
    · exact False.elim ((mem_coreElements.mp hx).2 (mem_coloopGroup.mp (hC ▸ hm)))
  have heq (i:Fin m):A i=classOf M (e i):=by
    apply le_antisymm (hclass i)
    intro x hx
    obtain ⟨j,hj⟩:=hcoreCover x (classOf_subset_core M (e i) hx)
    have hj' := hclass j hj
    have hh : classOf M (e i)=classOf M (e j):=
      (classOf_eq_of_mem hx).symm.trans (classOf_eq_of_mem hj')
    have hij : i=j := by by_contra hn;exact hdistinct i j hn hh
    exact hij.symm ▸ hj
  have hinj:Function.Injective A:=by
    intro i j hij
    by_contra hn
    exact hdistinct i j hn ((heq i).symm.trans (hij.trans (heq j)))
  have hImg:univ.image A=coreClasses M:=by
    ext S
    constructor
    · intro hs
      obtain ⟨i,_,hi⟩:=mem_image.mp hs
      rw [←hi,heq]
      exact mem_image_of_mem _ (he i)
    · intro hs
      obtain ⟨x,hx,hxe⟩:=mem_image.mp hs
      obtain ⟨i,hi⟩:=hcoreCover x hx
      have hclassx:=classOf_eq_of_mem (hclass i hi)
      exact mem_image.mpr ⟨i,mem_univ _,(heq i).trans (hclassx.symm.trans hxe)⟩
  exact ⟨hL,hC,hU,⟨⟨A,hinj,hImg,h.class_card⟩,rfl⟩⟩

#print axioms anchor_placement
end
end GenusTutteStep
