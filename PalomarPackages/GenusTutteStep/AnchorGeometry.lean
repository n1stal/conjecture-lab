module
public import AnchorFacts
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E] {m:ℕ}

abbrev AnchorData (M:Matroid E) (m:ℕ) (s:Fin m→ℕ) :=
  {A:Fin m→Finset E // Function.Injective A ∧ univ.image A=coreClasses M ∧ ∀i,(A i).card=s i}

structure AnchorGeometry (M:Matroid E) (s:Fin m→ℕ) (A:Fin m→Finset E) (L C U:Finset E) : Prop where
  class_card : ∀i,(A i).card=s i
  class_rank : ∀i,rankN M (A i)=1
  class_disjoint : ∀i j,i≠j→Disjoint (A i) (A j)
  class_pair_rank : ∀i j,i≠j→ rankN M (A i∪A j)=2
  loop_disjoint : ∀i,Disjoint (A i) L
  coloop_disjoint : ∀i,Disjoint (A i) C
  LC_disjoint : Disjoint L C
  CU_disjoint : Disjoint C U
  loop_card : L.card=(loopGroup M).card
  loop_rank : rankN M L=0
  coloop_card : C.card=(coloopGroup M).card
  compl_card : U.card=Fintype.card E-C.card
  compl_rank : rankN M U=M.eRank.toNat-C.card

theorem anchor_union_core (M:Matroid E) {s:Fin m→ℕ} (a:AnchorData M m s):
    (univ:Finset (Fin m)).biUnion a.val=coreElements M := by
  ext e
  constructor
  · intro he
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp he
    have hm:a.val i∈coreClasses M := by
      have ht:a.val i∈univ.image a.val := mem_image_of_mem _ (mem_univ _)
      exact Eq.mp (congrArg (fun z => a.val i∈z) a.property.2.1) ht
    obtain ⟨f,hf,heq⟩:=mem_image.mp hm
    rw [←heq] at hi
    exact classOf_subset_core M f hi
  · intro he
    have hm:classOf M e∈coreClasses M:=mem_image_of_mem _ he
    rw [←a.property.2.1] at hm
    obtain ⟨i,hi,heq⟩:=mem_image.mp hm
    exact mem_biUnion.mpr ⟨i,hi,heq.symm ▸ classOf_mem he⟩

theorem anchor_cover (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}(a:AnchorData M m s):
    ((univ:Finset (Fin m)).biUnion a.val)∪loopGroup M∪coloopGroup M=univ := by
  rw [anchor_union_core M a,core_partition M hM]

theorem anchor_class (M:Matroid E) {s:Fin m→ℕ} (a:AnchorData M m s) (i:Fin m):
    ∃e∈coreElements M,a.val i=classOf M e := by
  have hm:a.val i∈coreClasses M := by
    have ht:a.val i∈univ.image a.val := mem_image_of_mem _ (mem_univ _)
    exact Eq.mp (congrArg (fun z => a.val i∈z) a.property.2.1) ht
  obtain ⟨e,he,heq⟩:=mem_image.mp hm
  exact ⟨e,he,heq.symm⟩

theorem anchor_class_disjoint (M:Matroid E){s:Fin m→ℕ}(a:AnchorData M m s)(i j:Fin m)(hij:i≠j):
    Disjoint (a.val i) (a.val j) := by
  obtain ⟨e,_,he⟩:=anchor_class M a i
  obtain ⟨f,_,hf⟩:=anchor_class M a j
  rw [he,hf]
  apply classOf_disjoint
  intro h
  exact hij (a.property.1 (he.trans (h.trans hf.symm)))

theorem anchor_core_subset (M:Matroid E){s:Fin m→ℕ}(a:AnchorData M m s)(i:Fin m):
    a.val i⊆coreElements M := by
  obtain ⟨e,_,he⟩:=anchor_class M a i
  rw [he]
  exact classOf_subset_core M e

theorem anchor_loop_disjoint (M:Matroid E){s:Fin m→ℕ}(a:AnchorData M m s)(i:Fin m):
    Disjoint (a.val i) (loopGroup M) :=
  (core_loop_disjoint M).mono_left (anchor_core_subset M a i)

theorem anchor_coloop_disjoint (M:Matroid E){s:Fin m→ℕ}(a:AnchorData M m s)(i:Fin m):
    Disjoint (a.val i) (coloopGroup M) :=
  (core_coloop_disjoint M).mono_left (anchor_core_subset M a i)

theorem anchor_geometry (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}(a:AnchorData M m s):
    AnchorGeometry M s a.val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ := by
  refine ⟨a.property.2.2,?_,anchor_class_disjoint M a,?_,anchor_loop_disjoint M a,
    anchor_coloop_disjoint M a,loop_coloop_disjoint M, (Finset.disjoint_left.mpr (fun _ he hc=>(mem_compl.mp hc) he)),rfl,?_,rfl,card_compl _,?_⟩
  · intro i
    obtain ⟨e,he,heq⟩:=anchor_class M a i
    rw [heq]
    exact classOf_rank hM he
  · intro i j hij
    obtain ⟨e,he,heq⟩:=anchor_class M a i
    obtain ⟨f,hf,hfq⟩:=anchor_class M a j
    rw [heq,hfq]
    apply classOf_pair_rank hM he hf
    intro h
    exact hij (a.property.1 (heq.trans (h.trans hfq.symm)))
  · have h : M.eRk (loopGroup M:Set E)=0 := by
      rw [coe_loopGroup]
      exact (M.eRk_eq_zero_iff M.loops_subset_ground).mpr (fun _ h=>h)
    rw [← rankN_cast] at h
    exact_mod_cast h
  · have h:=rankN_union_coloops M (coloopGroup M)ᶜ (coloopGroup M) (by intro x hx;exact hx) (Finset.disjoint_left.mpr (fun _ he hc=>(mem_compl.mp he) hc))
    rw [union_comm,Finset.union_compl,whole_rank M hM] at h
    omega

theorem anchor_sizes (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}(a:AnchorData M m s):
    (∑i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E := by
  have hd₁:Disjoint ((univ:Finset (Fin m)).biUnion a.val) (loopGroup M) := by
    rw [anchor_union_core M a]; exact core_loop_disjoint M
  have hd₂:Disjoint (((univ:Finset (Fin m)).biUnion a.val)∪loopGroup M) (coloopGroup M) := by
    rw [anchor_union_core M a,disjoint_union_left]
    exact ⟨core_coloop_disjoint M,loop_coloop_disjoint M⟩
  have h:=congrArg card (anchor_cover M hM a)
  rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁,card_univ] at h
  rw [card_biUnion] at h
  · simpa only [a.property.2.2] using h
  · intro i _ j _ hij
    exact anchor_class_disjoint M a i j hij

end
end GenusTutteStep
