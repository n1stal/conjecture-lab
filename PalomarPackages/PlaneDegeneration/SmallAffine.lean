module
public import CandidateExist
@[expose] public section
namespace PlaneDeg.Plane
variable {P L:Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G:Plane P L) (l:L) (hq:G.q=2)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

include hq in
private lemma visible_four : (G.visible (some l)).card=4 := by simp [G.visible_card,hq]
include hq in
private lemma no_three_collinear {x y z:P} (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) :
    ¬G.collinear (some l) x y z := by
  rintro ⟨m,hm,hxm,hym,hzm⟩
  have hs : ({x,y,z}:Finset P) ⊆ G.slice (some l) m := by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl <;> assumption
  have hc := Finset.card_le_card hs
  simp [hxy,hxz,hyz,G.slice_card hm,width,hq] at hc

include hq in
theorem affine_two_orig (I:Finset P) : G.origIndep (some l) I ↔
    I⊆G.visible (some l) ∧ I.card≤3 := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rcases h.2 with h|h <;> omega
  · intro h
    refine ⟨h.1,?_⟩
    by_cases h2:I.card≤2
    · exact Or.inl h2
    · right
      refine ⟨by omega,?_⟩
      intro m hm hsub
      have hc := Finset.card_le_card hsub
      rw [G.slice_card hm] at hc
      simp [width,hq] at hc
      omega

include hq in
theorem affine_two_coloop {x:P} (hx:x∈G.visible (some l)) (I:Finset P) :
    G.tagIndep (some l) (.coloop x) I ↔
      I⊆G.visible (some l) ∧ I.card≤3 ∧ I≠(G.visible (some l)).erase x := by
  have hcard : ((G.visible (some l)).erase x).card=3 := by
    rw [Finset.card_erase_of_mem hx,G.visible_four l hq]
  constructor
  · intro h
    have hp := Finset.pred_card_le_card_erase (s:=I) (a:=x)
    have hh : (I.erase x).card≤2 := h.2.1
    refine ⟨h.1,by omega,?_⟩
    intro he
    rw [he,Finset.erase_idem,hcard] at hh
    omega
  · rintro ⟨hs,hc,hne⟩
    refine ⟨hs,?_⟩
    change (I.erase x).card≤2 ∧ _
    constructor
    · by_cases h:x∈I
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]
        by_contra hbad
        have he : I⊆(G.visible (some l)).erase x :=
          fun a ha => Finset.mem_erase.mpr ⟨fun h' => h (h' ▸ ha),hs ha⟩
        exact hne (Finset.eq_of_subset_of_card_le he (by omega))
    · intro y hy z hz hyz
      exact G.no_three_collinear l hq (Ne.symm (Finset.mem_erase.mp hy).1)
        (Ne.symm (Finset.mem_erase.mp hz).1) hyz

private lemma weak_iff_finsets (M N:Matroid P) :
    weakLE M N ↔ ∀ I:Finset P,M.Indep (I:Set P)→N.Indep (I:Set P) := by
  classical
  constructor
  · intro h I hI; exact h _ hI
  · intro h X hX
    have he : ((Set.toFinite X).toFinset:Set P)=X := by simp
    rw [←he] at hX ⊢
    exact h _ hX

private lemma weak_antisymm {M N:Matroid P} (hE:M.E=N.E) (hMN:weakLE M N) (hNM:weakLE N M) :
    M=N := Matroid.ext_indep hE (fun _ _ => ⟨hMN _,hNM _⟩)

include hq in
private lemma strict_missing_triple {M N:Matroid P} (hM:G.orig (some l) M)
    (hE:N.E=M.E) (hNM:weakLE N M) (hne:N≠M) :
    ∃ x∈G.visible (some l), ¬N.Indep (((G.visible (some l)).erase x):Set P) := by
  classical
  have h : ¬weakLE M N := fun hh => hne (weak_antisymm hE hNM hh)
  rw [weak_iff_finsets] at h
  push Not at h
  obtain ⟨I,hi,hni⟩ := h
  have hi' := (G.affine_two_orig l hq I).mp ((hM.2 I).mp hi)
  obtain ⟨T,hit,htv,htc⟩ := Finset.exists_subsuperset_card_eq hi'.1 hi'.2
    (by rw [G.visible_four l hq]; decide : 3≤(G.visible (some l)).card)
  have hTv : T.card<(G.visible (some l)).card := by rw [htc,G.visible_four l hq]; decide
  obtain ⟨x,hx,hxt⟩ := Finset.exists_mem_notMem_of_card_lt_card hTv
  have he : T=(G.visible (some l)).erase x := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun y hy => Finset.mem_erase.mpr ⟨fun h' => hxt (h' ▸ hy),htv hy⟩
    · rw [Finset.card_erase_of_mem hx,G.visible_four l hq,htc]
  refine ⟨x,hx,?_⟩
  rw [←he]
  exact fun ht => hni (ht.subset (Finset.coe_subset.mpr hit))

include hq in
private lemma dominated_by_coloop {M N K:Matroid P} {x:P}
    (hM:G.orig (some l) M) (hNM:weakLE N M)
    (hx:x∈G.visible (some l)) (hmiss:¬N.Indep (((G.visible (some l)).erase x):Set P))
    (hK:G.isTag (some l) (.coloop x) K) : weakLE N K := by
  rw [weak_iff_finsets]
  intro I hi
  apply (hK.2 I).mpr
  apply (G.affine_two_coloop l hq hx I).mpr
  have hh := (G.affine_two_orig l hq I).mp ((hM.2 I).mp (hNM _ hi))
  exact ⟨hh.1,hh.2,fun he => hmiss (by simpa [←he] using hi)⟩

include hq in
private lemma coloop_proper {M N:Matroid P} {x:P} (hM:G.orig (some l) M)
    (hx:x∈G.visible (some l)) (hN:G.isTag (some l) (.coloop x) N) :
    weakLE N M ∧ N≠M := by
  constructor
  · rw [weak_iff_finsets]
    intro I hi
    have hh := (G.affine_two_coloop l hq hx I).mp ((hN.2 I).mp hi)
    exact (hM.2 I).mpr ((G.affine_two_orig l hq I).mpr ⟨hh.1,hh.2.1⟩)
  · intro he
    let I := (G.visible (some l)).erase x
    have hh : G.origIndep (some l) I :=
      (G.affine_two_orig l hq I).mpr ⟨Finset.erase_subset _ _,by simp [I,Finset.card_erase_of_mem hx,G.visible_four l hq]⟩
    have hi := (hM.2 I).mpr hh
    rw [←he] at hi
    exact ((G.affine_two_coloop l hq hx I).mp ((hN.2 I).mp hi)).2.2 rfl

include hq in
/-- The degenerate order-two affine plane has exactly four maximal proper weak degenerations,
    each making a different point a coloop and the remaining triple dependent. -/
theorem affine_two_classification {M N:Matroid P} (hM:G.orig (some l) M) :
    maxBelow M N ↔ ∃ x∈G.visible (some l),G.isTag (some l) (.coloop x) N := by
  constructor
  · rintro ⟨hE,hNM,hne,hmax⟩
    obtain ⟨x,hx,hm⟩ := G.strict_missing_triple l hq hM hE hNM hne
    obtain ⟨K,hK⟩ := G.tag_exists_all (some l) (.coloop x) hx
    have hp := G.coloop_proper l hq hM hx hK
    have he := hmax K (hK.1.trans hM.1.symm) (G.dominated_by_coloop l hq hM hNM hx hm hK) hp.1 hp.2
    exact ⟨x,hx,he ▸ hK⟩
  · rintro ⟨x,hx,hN⟩
    have hp := G.coloop_proper l hq hM hx hN
    refine ⟨hN.1.trans hM.1.symm,hp.1,hp.2,?_⟩
    intro K hE hNK hKM hne
    obtain ⟨y,hy,hm⟩ := G.strict_missing_triple l hq hM hE hKM hne
    have hxy : x=y := by
      by_contra hxy
      let T := (G.visible (some l)).erase y
      have hT : T≠(G.visible (some l)).erase x := by
        intro he
        have hxT : x∈T := Finset.mem_erase.mpr ⟨hxy,hx⟩
        exact (Finset.mem_erase.mp (he ▸ hxT)).1 rfl
      have hi : N.Indep (T:Set P) := (hN.2 T).mpr ((G.affine_two_coloop l hq hx T).mpr
        ⟨Finset.erase_subset _ _,by simp [T,Finset.card_erase_of_mem hy,G.visible_four l hq],hT⟩)
      exact hm (hNK _ hi)
    subst y
    exact weak_antisymm (hE.trans (hN.1.trans hM.1.symm).symm)
      (G.dominated_by_coloop l hq hM hKM hx hm hN) hNK

#print axioms affine_two_classification
end PlaneDeg.Plane
