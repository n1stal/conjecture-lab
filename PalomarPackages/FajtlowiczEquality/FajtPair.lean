module
public import FajtCounting
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
universe fajtU
variable {V:Type fajtU} [hF : Fintype V] [hD : DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

def pairBlock (G:SimpleGraph V) [hG : DecidableRel G.Adj] (U:Finset V) (u v:V) : Finset V :=
  privateClass G U u ∪ privateClass G U v ∪ sharedClass G U u v

def pairNon (G:SimpleGraph V) [hG : DecidableRel G.Adj] (P:Finset V) (a:V) : Finset V :=
  P.filter fun b=>b≠a∧¬G.Adj a b

omit [Fintype V] in
theorem support_subset_pair {a u v:V} (h:MaxInd G U)
    (hs:anchorSupport G U a⊆{u,v}) :
    anchorSupport G U a={u}∨anchorSupport G U a={v}∨anchorSupport G U a={u,v} := by
  obtain ⟨b,hb⟩ := maxInd_support_nonempty h a
  have hbu : b=u∨b=v := by simpa using hs hb
  by_cases huv:u=v
  · subst v
    have hbu' : b=u := hbu.elim id id
    subst b
    left
    exact Finset.Subset.antisymm (by simpa using hs)
      (by intro x hx; rw [Finset.mem_singleton] at hx; simpa [hx] using hb)
  by_cases hu:u∈anchorSupport G U a <;> by_cases hv:v∈anchorSupport G U a
  · right; right
    apply Finset.Subset.antisymm hs
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hu
    · exact hv
  · left
    apply Finset.Subset.antisymm
    · intro x hx
      have hxu:x=u∨x=v := by simpa using hs hx
      rcases hxu with rfl|rfl
      · simp
      · exact False.elim (hv hx)
    · simpa
  · right; left
    apply Finset.Subset.antisymm
    · intro x hx
      have hxu:x=u∨x=v := by simpa using hs hx
      rcases hxu with rfl|rfl
      · exact False.elim (hu hx)
      · simp
    · simpa
  · rcases hbu with rfl|rfl
    · exact False.elim (hu hb)
    · exact False.elim (hv hb)

theorem mem_pairBlock (hU:MaxInd G U) {u v a:V} :
    a∈pairBlock G U u v ↔ anchorSupport G U a⊆{u,v} := by
  constructor
  · intro ha
    simp only [pairBlock,Finset.mem_union,mem_private,mem_shared] at ha
    rcases ha with ((he|he)|he) <;> rw [he] <;> simp
  · intro hs
    have h := support_subset_pair hU hs
    simpa only [pairBlock,Finset.mem_union,mem_private,mem_shared,or_assoc] using h

theorem private_disjoint {u v:V} (huv:u≠v) :
    Disjoint (privateClass G U u) (privateClass G U v) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have h := (mem_private.mp ha).symm.trans (mem_private.mp hb)
  exact huv (by simpa using h)

theorem private_shared_disjoint (u v l:V) (hvl:v≠l) :
    Disjoint (privateClass G U u) (sharedClass G U v l) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have h := congrArg Finset.card ((mem_private.mp ha).symm.trans (mem_shared.mp hb))
  simp [hvl] at h

theorem pair_card (H:AnchorFacts G U) {u v:V} (hu:u∈U) (hv:v∈U) (huv:u≠v) :
    (pairBlock G U u v).card=2*omega G+(sharedClass G U u v).card := by
  unfold pairBlock
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨private_shared_disjoint u u v huv,private_shared_disjoint v u v huv⟩),
    Finset.card_union_of_disjoint (private_disjoint huv),H.private_size u hu,H.private_size v hv]
  omega

theorem pair_indep_le (hU:MaxInd G U) {u v:V} (hu:u∈U) (hv:v∈U)
    (S:Finset V) (hS:S⊆pairBlock G U u v) (hi:Independent G S) : S.card≤2 := by
  have h := replace_no_larger hU {u,v} S (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha; rcases ha with rfl|rfl; exact hu; exact hv)
    hi (fun a ha=>(mem_pairBlock hU).mp (hS ha))
  exact h.trans (Finset.card_insert_le _ _ |>.trans (by simp))

omit [Fintype V] [DecidableRel G.Adj] in
theorem independent_triple {a b c:V} (hab:¬G.Adj a b) (hac:¬G.Adj a c)
    (hbc:¬G.Adj b c) : Independent G {a,b,c} := by
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first | exact G.irrefl | exact hab | exact hac | exact hbc |
    exact fun h=>hab (G.adj_symm h) | exact fun h=>hac (G.adj_symm h) |
    exact fun h=>hbc (G.adj_symm h)

theorem pair_triple_adj (hU:MaxInd G U) {u v a b c:V} (hu:u∈U) (hv:v∈U)
    (ha:a∈pairBlock G U u v) (hb:b∈pairBlock G U u v) (hc:c∈pairBlock G U u v)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (hn1:¬G.Adj a b) (hn2:¬G.Adj a c) :
    G.Adj b c := by
  by_contra hn
  have h := pair_indep_le hU hu hv {a,b,c} (by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption) (independent_triple hn1 hn2 hn)
  simp [hab,hac,hbc] at h

theorem private_nonadj_exists (H:AnchorFacts G U) {u a:V} (hu:u∈U)
    (han:a∉privateClass G U u) : ∃ x∈privateClass G U u,¬G.Adj a x := by
  by_contra! h
  have hc : Clique G (insert a (privateClass G U u)) := by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with hxa|hxa
    · subst x
      rcases Finset.mem_insert.mp hy with hya|hya
      · exact False.elim (hne hya.symm)
      · exact h y hya
    · rcases Finset.mem_insert.mp hy with hya|hya
      · subst y; exact G.adj_symm (h x hxa)
      · exact private_clique H.maxInd hu x hxa y hya hne
  have hh := clique_card_le G hc
  rw [Finset.card_insert_of_notMem han,H.private_size u hu] at hh
  omega

theorem pair_nonempty_nonadj (H:AnchorFacts G U) {u v a:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (ha:a∈pairBlock G U u v) :
    ∃ b∈pairBlock G U u v,b≠a∧¬G.Adj a b := by
  by_cases h:a∈privateClass G U u
  · refine ⟨v,?_,?_,?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (private_anchor H.maxInd.1 hv))
    · intro he
      subst a
      have hh := (mem_private.mp h).symm.trans (support_anchor H.maxInd.1 hv)
      exact huv (by simpa using hh)
    · intro hab
      have hs : v∈anchorSupport G U a := support_mem.mpr ⟨hv,Or.inr hab⟩
      rw [mem_private.mp h] at hs
      exact huv (Finset.mem_singleton.mp hs).symm
  · obtain ⟨b,hb,hn⟩ := private_nonadj_exists H hu h
    exact ⟨b,Finset.mem_union_left _ (Finset.mem_union_left _ hb),
      fun he=>h (he ▸ hb),hn⟩

theorem pair_swap (hU:MaxInd G U) {u v a b:V} (hu:u∈U) (hv:v∈U)
    (huv:u≠v) (ha:a∈pairBlock G U u v) (hb:b∈pairBlock G U u v)
    (hab:a≠b) (hn:¬G.Adj a b) : MaxInd G ((U\{u,v})∪{a,b}) := by
  apply replace_max hU _ _ (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl; exact hu; exact hv) (independent_pair hn)
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (mem_pairBlock hU).mp ha
    · exact (mem_pairBlock hU).mp hb
  · simp [huv,hab]

theorem pair_non_card (hT:Tight G) (hU:MaxInd G U) {u v a:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (ha:a∈pairBlock G U u v) :
    (pairNon G (pairBlock G U u v) a).card=omega G := by
  obtain ⟨b,hb,hba,hn⟩ := pair_nonempty_nonadj (tight_anchor_facts hT hU) hu hv huv ha
  let U' := (U\{u,v})∪{a,b}
  have hU' : MaxInd G U' := pair_swap hU hu hv huv ha hb hba.symm hn
  have hb' : b∈U' := by simp [U']
  have hEq : pairNon G (pairBlock G U u v) a=privateClass G U' b := by
    ext x
    simp only [pairNon,Finset.mem_filter,mem_private]
    constructor
    · rintro ⟨hx,hxa,hnax⟩
      have hxs := (mem_pairBlock hU).mp hx
      have hbx : x=b∨G.Adj x b := by
        by_cases hxb:x=b
        · exact Or.inl hxb
        · exact Or.inr (G.adj_symm (pair_triple_adj hU hu hv ha hb hx hba.symm hxa.symm (Ne.symm hxb) hn hnax))
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨hyU,hyx⟩ := support_mem.mp hy
        have hycases : y∈U\{u,v}∨y=a∨y=b := by
          rcases Finset.mem_union.mp hyU with h|h
          · exact Or.inl h
          · exact Or.inr (by simpa using h)
        rcases hycases with hyold|rfl|rfl
        · obtain ⟨hyUold,hynR⟩ := Finset.mem_sdiff.mp hyold
          exact False.elim (hynR (hxs (support_mem.mpr ⟨hyUold,hyx⟩)))
        · exact False.elim (hyx.elim hxa (fun h=>hnax (G.adj_symm h)))
        · simp
      · intro y hy
        have hyb:y=b := Finset.mem_singleton.mp hy
        subst y
        exact support_mem.mpr ⟨hb',hbx⟩
    · intro hx
      have hxa : x≠a := by
        intro h
        subst x
        have ht : a∈anchorSupport G U' a := support_mem.mpr ⟨by simp [U'],Or.inl rfl⟩
        rw [hx] at ht
        exact hba (Finset.mem_singleton.mp ht).symm
      have hnax : ¬G.Adj a x := by
        intro hh
        have ht : a∈anchorSupport G U' x := support_mem.mpr ⟨by simp [U'],Or.inr (G.adj_symm hh)⟩
        rw [hx] at ht
        exact hba (Finset.mem_singleton.mp ht).symm
      refine ⟨(mem_pairBlock hU).mpr ?_,hxa,hnax⟩
      intro y hy
      by_contra hyR
      obtain ⟨hyU,hyAdj⟩ := support_mem.mp hy
      have hynew : y∈U' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyU,hyR⟩)
      have hys : y∈anchorSupport G U' x := support_mem.mpr ⟨hynew,hyAdj⟩
      rw [hx] at hys
      have hyb:y=b := Finset.mem_singleton.mp hys
      subst y
      have hbb : b∈anchorSupport G U b := support_mem.mpr ⟨hyU,Or.inl rfl⟩
      exact hyR ((mem_pairBlock hU).mp hb hbb)
  rw [hEq,(tight_anchor_facts hT hU').private_size b hb']

#print axioms pair_non_card
end Fajtlowicz
