module
public import FajtNoTriple
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem support_cases (H:AnchorFacts G U) (a:V) :
    (∃ u∈U,a∈privateClass G U u) ∨
    (∃ u∈U,∃ v∈U,u≠v∧a∈sharedClass G U u v) := by
  have hp := Finset.card_pos.mpr (maxInd_support_nonempty H.maxInd a)
  have hl := H.support_le a
  have hh : (anchorSupport G U a).card=1∨(anchorSupport G U a).card=2 := by omega
  rcases hh with h1|h2
  · obtain ⟨u,he⟩ := Finset.card_eq_one.mp h1
    have hum : u∈anchorSupport G U a := by simp [he]
    exact Or.inl ⟨u,(support_mem.mp hum).1,mem_private.mpr he⟩
  · obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp h2
    have hum : u∈anchorSupport G U a := by simp [he]
    have hvm : v∈anchorSupport G U a := by simp [he]
    exact Or.inr ⟨u,(support_mem.mp hum).1,v,(support_mem.mp hvm).1,huv,mem_shared.mpr he⟩

theorem tight_regular (hT:Tight G) (hU:MaxInd G U) (a:V) :
    degree G a=maxDegree G := by
  rcases support_cases (tight_anchor_facts hT hU) a with h|h
  · obtain ⟨u,hu,ha⟩ := h
    exact (tight_anchor_facts hT (private_swap hU hu ha)).anchor_degree a (by simp)
  · obtain ⟨u,hu,v,hv,huv,ha⟩ := h
    obtain ⟨x,hx⟩ := type_nonempty (tight_anchor_facts hT hU) hu huv ha
    have hU' := shared_swap hU hu hv huv ha (mem_type.mp hx).1
      (fun h=>(mem_type.mp hx).2 (G.adj_symm h))
    exact (tight_anchor_facts hT hU').anchor_degree a (by simp)

theorem zero_pair_noedge (hT:Tight G) (hU:MaxInd G U) {u v a b:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (hz:sharedClass G U u v=∅)
    (ha:a∈privateClass G U u) (hb:b∈privateClass G U v) : ¬G.Adj a b := by
  have haP : a∈pairBlock G U u v := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hn := pair_non_card hT hU hu hv huv haP
  have hsub : pairNon G (pairBlock G U u v) a⊆privateClass G U v := by
    intro c hc
    obtain ⟨hcP,hca,hnac⟩ := Finset.mem_filter.mp hc
    have h : c∈privateClass G U u∨c∈privateClass G U v := by simpa [pairBlock,hz] using hcP
    rcases h with h|h
    · exact False.elim (hnac (private_clique hU hu a ha c h hca.symm))
    · exact h
  have he : pairNon G (pairBlock G U u v) a=privateClass G U v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hn,(tight_anchor_facts hT hU).private_size v hv]
  have hbb : b∈pairNon G (pairBlock G U u v) a := by rw [he]; exact hb
  exact (Finset.mem_filter.mp hbb).2.2

def anchorRel (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) (u v:V) : Prop :=
  u=v∨(sharedClass G U u v).Nonempty

theorem anchorRel_symm {u v:V} (h:anchorRel G U u v) : anchorRel G U v u := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (shared_symm (G:=G) (U:=U) u v ▸ h)

theorem anchorRel_trans (hT:Tight G) (hU:MaxInd G U) {u v w:V}
    (hu:u∈U) (hv:v∈U) (hw:w∈U)
    (h1:anchorRel G U u v) (h2:anchorRel G U v w) : anchorRel G U u w := by
  by_cases he:u=w
  · exact Or.inl he
  rcases h1 with rfl|h1
  · exact h2
  rcases h2 with rfl|h2
  · exact Or.inr h1
  by_cases huv:u=v
  · subst v; exact Or.inr h2
  by_cases hvw:v=w
  · subst w; exact Or.inr h1
  exact False.elim (no_two_positive_incident hT hU hv hu hw (Ne.symm huv) hvw he
    (shared_symm (G:=G) (U:=U) u v ▸ h1) h2)

theorem support_related (H:AnchorFacts G U) {a u v:V}
    (hu:u∈anchorSupport G U a) (hv:v∈anchorSupport G U a) :
    anchorRel G U u v := by
  by_cases h:u=v
  · exact Or.inl h
  have he : anchorSupport G U a={u,v} := by
    apply Finset.Subset.antisymm _ (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl; exact hu; exact hv)
    intro x hx
    by_contra hnot
    have hsub : ({u,v,x}:Finset V)⊆anchorSupport G U a := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> assumption
    have hxu:x≠u := fun he=>hnot (by simp [he])
    have hxv:x≠v := fun he=>hnot (by simp [he])
    have hc := Finset.card_le_card hsub
    simp [h,hxu.symm,hxv.symm] at hc
    have := H.support_le a
    omega
  exact Or.inr ⟨a,mem_shared.mpr he⟩

end Fajtlowicz
