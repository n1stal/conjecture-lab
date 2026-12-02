module
public import Parallel
public import Dominators
public import SimpleDegeneration
public import AffineColorShape
public import CandidateExist
public import CandidateOrder
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf : Option L} {M N K : Matroid P}

theorem dominated_tag_pred (hv:G.valid inf) (hM:G.orig inf M)
    (hNM:weakLE N M) (hN:N.E=(G.visible inf:Set P)) (hne:N≠M) :
    ∃ t:Tag P L, G.tagValid inf t ∧ ∀ I:Finset P, N.Indep (I:Set P) → G.tagIndep inf t I := by
  classical
  by_cases hl : G.loopless inf N
  · by_cases h3 : hasThree N
    · by_cases hs : ∀ x y:P, x∈G.visible inf → y∈G.visible inf → x≠y → N.Indep ({x,y}:Set P)
      · exact False.elim (hne (G.simple_rank3_eq hv hM hNM hN hl h3 hs))
      · push Not at hs
        obtain ⟨p,x,hp,hx,hpx,hnot⟩ := hs
        have hxP : x∈point N p := by
          by_contra hn
          exact hnot ((G.pair_iff_not_mem_point hN hl hp hx hpx).mpr hn)
        have hpp := G.mem_point_of_visible hN hp
        have hbig : 1<(point N p).card := Finset.one_lt_card_iff.mpr ⟨p,x,hpp,hxP,hpx⟩
        rcases G.parallel_config hv (G.color_theorem inf) hM hNM hN hl h3 hp hbig with
          ⟨b,hb,hpar⟩|⟨u,v,e,huv,he,hcl⟩
        · exact ⟨.line b,hb,G.dom_parallel_outside hM hNM hN b hb (fun u v hu hv' hne => hpar u hu v hv' hne)⟩
        · exact ⟨.coloop e,he,G.dom_coloop hM hNM hN huv e hcl⟩
    · exact ⟨.uniform,trivial,G.dom_uniform hM hNM h3⟩
  · unfold loopless at hl
    push Not at hl
    obtain ⟨p,hp,hnot⟩ := hl
    exact ⟨.loop p,hp,G.dom_loop hM hNM p hnot⟩

omit [DecidableEq P] in
lemma weakLE_from_finset {M N : Matroid P} (h:∀ I:Finset P, M.Indep (I:Set P)→N.Indep (I:Set P)) :
    weakLE M N := by
  classical
  intro I hI
  let T := (Set.toFinite I).toFinset
  have he : (T:Set P)=I := Set.Finite.coe_toFinset _
  rw [← he] at hI ⊢
  exact h T hI

omit [Fintype P] [DecidableEq P] in
lemma actual_eq_of_weakLE (hE:N.E=K.E) (hNK:weakLE N K) (hKN:weakLE K N) : N=K := by
  apply Matroid.ext_indep hE
  exact fun {_} _ => ⟨hNK _,hKN _⟩

lemma tag_below (hM:G.orig inf M) {t:Tag P L} (ht:G.tagValid inf t) (hT:G.isTag inf t N) :
    weakLE N M := by
  apply weakLE_from_finset
  intro I hI
  exact (hM.2 I).mpr (G.tag_weak_pred t ht ((hT.2 I).mp hI))
lemma tag_strict (hv:G.valid inf) (hM:G.orig inf M) {t:Tag P L} (ht:G.tagValid inf t)
    (hT:G.isTag inf t N) : N≠M := by
  intro he
  subst N
  obtain ⟨I,hi,hnot⟩ := G.tag_proper_pred hv t ht
  exact hnot ((hT.2 I).mp ((hM.2 I).mpr hi))
lemma tag_comparable (hv:G.valid inf) {t u:Tag P L} (ht:G.tagValid inf t) (hu:G.tagValid inf u)
    (hT:G.isTag inf t N) (hU:G.isTag inf u K) (hNK:weakLE N K) : N=K := by
  have he : t=u := by
    by_contra hne
    obtain ⟨I,hI,hnot⟩ := G.tag_not_weaker hv t u ht hu hne
    exact hnot ((hU.2 I).mp (hNK _ ((hT.2 I).mpr hI)))
  subst u
  apply actual_eq_of_weakLE (hT.1.trans hU.1.symm) hNK
  apply weakLE_from_finset
  intro I hI
  exact (hT.2 I).mpr ((hU.2 I).mp hI)

theorem dominated_actual (hv:G.valid inf) (hM:G.orig inf M)
    (hNM:weakLE N M) (hN:N.E=(G.visible inf:Set P)) (hne:N≠M) :
    ∃ K:Matroid P, G.candidate inf K ∧ weakLE N K ∧ weakLE K M ∧ K≠M := by
  obtain ⟨t,ht,hpred⟩ := G.dominated_tag_pred hv hM hNM hN hne
  obtain ⟨K,hK⟩ := G.tag_exists inf hv t ht
  refine ⟨K,⟨t,ht,hK⟩,?_,G.tag_below hM ht hK,G.tag_strict hv hM ht hK⟩
  apply weakLE_from_finset
  exact fun I hI => (hK.2 I).mpr (hpred I hI)

theorem maximal_iff_candidate (hv:G.valid inf) (hM:G.orig inf M) : maxBelow M N ↔ G.candidate inf N := by
  constructor
  · rintro ⟨hE,hNM,hne,hmax⟩
    obtain ⟨K,hcand,hNK,hKM,hKne⟩ := G.dominated_actual hv hM hNM (hE.trans hM.1) hne
    obtain ⟨t,ht,hKT⟩ := hcand
    have he := hmax K (hKT.1.trans hM.1.symm) hNK hKM hKne
    exact ⟨t,ht,he ▸ hKT⟩
  · rintro ⟨t,ht,hNT⟩
    refine ⟨hNT.1.trans hM.1.symm,G.tag_below hM ht hNT,G.tag_strict hv hM ht hNT,?_⟩
    intro K hKE hNK hKM hKne
    obtain ⟨T,hcand,hKT,hTM,hTne⟩ := G.dominated_actual hv hM hKM (hKE.trans hM.1) hKne
    obtain ⟨u,hu,hTT⟩ := hcand
    have hNT' : weakLE N T := fun I hI => hKT I (hNK I hI)
    have he := G.tag_comparable hv ht hu hNT hTT hNT'
    apply actual_eq_of_weakLE (hKE.trans hM.1 |>.trans hNT.1.symm) _ hNK
    rw [he]
    exact hKT
end PlaneDeg.Plane
