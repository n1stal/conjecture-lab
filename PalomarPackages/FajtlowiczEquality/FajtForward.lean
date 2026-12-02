module
public import FajtBlocks
public import FajtClassifyModel
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

omit [Nonempty V] in
theorem block_partition (hT:Tight G) (hU:MaxInd G U) : GraphPartition G (blockFamily G U) := by
  refine ⟨block_cover hT hU,block_disjoint hT hU,?_,?_⟩
  · intro S hS
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨u,block_anchor hU hu⟩
  · intro A hA B hB hne a ha b hb
    exact block_family_noedge hT hU hA hB hne ha hb

omit [Nonempty V] in
theorem single_block_degree (hT:Tight G) (hU:MaxInd G U) {u:V} (hu:u∈U)
    (hn:∀v∈U,u≠v→sharedClass G U u v=∅) : maxDegree G+1=omega G := by
  have he := block_eq_private hU hn
  have hua := block_anchor hU hu
  have hi := block_degree_identity G hua (fun b hb=>block_noedge hT hU hu hua hb)
  have hnon : pairNon G (anchorBlock G U u) u=∅ := by
    rw [he]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hbp,hbu,hnb⟩ := Finset.mem_filter.mp hb
    exact hnb (private_clique hU hu u (private_anchor hU.1 hu) b hbp hbu.symm)
  rw [hnon,Finset.card_empty,he,(tight_anchor_facts hT hU).private_size u hu,
    tight_regular hT hU u] at hi
  omega

omit [Nonempty V] in
theorem positive_block_degree (hT:Tight G) (hU:MaxInd G U) {u v:V} (hu:u∈U) (hv:v∈U)
    (huv:u≠v) (hp:(sharedClass G U u v).Nonempty) :
    (anchorBlock G U u).card=maxDegree G+omega G+1 ∧
    omega G<maxDegree G+1 := by
  have he := block_eq_pair hT hU hu hv huv hp
  have hua := block_anchor hU hu
  have hi := block_degree_identity G hua (fun b hb=>block_noedge hT hU hu hua hb)
  have hnon : (pairNon G (anchorBlock G U u) u).card=omega G := by
    rw [he]
    exact pair_non_card hT hU hu hv huv (he ▸ hua)
  rw [hnon,tight_regular hT hU u] at hi
  have hc := pair_card (tight_anchor_facts hT hU) hu hv huv
  rw [←he] at hc
  have hs := Finset.card_pos.mpr hp
  omega

theorem tight_classified (hT:Tight G) : Classified G := by
  classical
  obtain ⟨U',hU,heU⟩ := maxInd_exists G
  let P:=blockFamily G U'
  let w:=omega G
  have hw : 0<w := by
    obtain ⟨a⟩ := ‹Nonempty V›
    have hc : Clique G {a} := by
      intro x hx y hy hne
      rw [Finset.mem_singleton] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
    have h := clique_card_le G hc
    simp at h
    change 0<omega G
    omega
  have H := tight_anchor_facts hT hU
  have hpart : GraphPartition G P := block_partition hT hU
  by_cases hed:maxDegree G+1=w
  · left
    refine ⟨P,w,hw,hpart,?_⟩
    intro S hS
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hS
    have hn : ∀v∈U',u≠v→sharedClass G U' u v=∅ := by
      intro v hv huv
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hp
      have hh := (positive_block_degree hT hU hu hv huv hp).2
      change w<maxDegree G+1 at hh
      omega
    rw [block_eq_private hU hn]
    exact ⟨H.private_size u hu,private_clique hU hu⟩
  · right
    let N:=maxDegree G+w+1
    have hpartner : ∀u∈U',∃v∈U',u≠v∧(sharedClass G U' u v).Nonempty := by
      intro u hu
      by_contra hn
      have hh : ∀v∈U',u≠v→sharedClass G U' u v=∅ := by
        intro v hv huv
        apply Finset.not_nonempty_iff_eq_empty.mp
        exact fun hp=>hn ⟨v,hv,huv,hp⟩
      exact hed (single_block_degree hT hU hu hh)
    have hN:2*w<N := by
      obtain ⟨a⟩ := ‹Nonempty V›
      obtain ⟨u,hu⟩ := maxInd_support_nonempty hU a
      obtain ⟨v,hv,huv,hp⟩ := hpartner u (support_mem.mp hu).1
      have h := (positive_block_degree hT hU (support_mem.mp hu).1 hv huv hp).2
      dsimp [N,w] at *
      omega
    refine ⟨P,N,w,hw,hN,hpart,?_⟩
    intro S hS
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨v,hv,huv,hp⟩ := hpartner u hu
    have he := block_eq_pair hT hU hu hv huv hp
    refine ⟨(positive_block_degree hT hU hu hv huv hp).1,?_,?_,?_,?_,?_⟩
    · rw [he]
      exact fun a ha=>pair_non_card hT hU hu hv huv ha
    · rw [he]
      exact fun I hI hi=>pair_indep_le hU hu hv I hI hi
    · rw [he]
      refine ⟨{u,v},?_,independent_pair (hU.1 u hu v hv),by simp [huv]⟩
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (private_anchor hU.1 hu))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (private_anchor hU.1 hv))
    · exact fun C _ hc=>clique_card_le G hc
    · rw [he]
      refine ⟨privateClass G U' u,?_,private_clique hU hu,H.private_size u hu⟩
      exact fun a ha=>Finset.mem_union_left _ (Finset.mem_union_left _ ha)

#print axioms tight_classified
end Fajtlowicz
