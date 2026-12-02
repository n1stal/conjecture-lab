module
public import TDTools

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

def ClosedPart (S:Finset V)(E:Finset (V×V))(H:Finset V):Prop :=
  H⊆S ∧ ∀u∈H,∀v,Adj E u v→v∈H

theorem complement_closed {S H:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:ClosedPart S E H):
    ClosedPart S E (S\H):=by
  refine ⟨sdiff_subset,?_⟩
  intro u hu v hv
  refine mem_sdiff.mpr ⟨(adj_mem h hv).2.1,?_⟩
  intro hv'
  exact (mem_sdiff.mp hu).2 (hc.2 v hv' u (adj_symm hv))

theorem closed_deg {S H:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:ClosedPart S E H)
    {u:V}(hu:u∈H):
    deg H (restrictEdges E H) u = deg S E u :=by
  unfold deg
  congr 1
  ext v
  rw[nbr_mem (restrict_valid h) _ _,nbr_mem h _ _,restrict_adj]
  exact ⟨fun h=>h.2.2,fun hh=>⟨hu,hc.2 u hu v hh,hh⟩⟩

theorem closed_good {S H:Finset V}{E:Finset (V×V)}(h:Good S E)(hc:ClosedPart S E H):
    Good H (restrictEdges E H) :=by
  refine ⟨restrict_valid h.1,?_,?_⟩
  · intro u hu
    rw[closed_deg h.1 hc hu]
    exact h.2.1 _ (hc.1 hu)
  · intro u v huv
    obtain ⟨hu,hv,ha⟩:=restrict_adj.mp huv
    rw[closed_deg h.1 hc hu,closed_deg h.1 hc hv]
    exact h.2.2 _ _ ha

theorem closed_edge_union {S H:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:ClosedPart S E H):
    restrictEdges E H ∪ restrictEdges E (S\H)=E :=by
  ext e
  simp only[mem_union,restrictEdges,mem_filter,mem_sdiff]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro he
    have hE:=h _ he
    by_cases h1:e.1∈H
    · exact Or.inl ⟨he,h1,hc.2 _ h1 _ (Or.inl he)⟩
    · exact Or.inr ⟨he,⟨hE.1,h1⟩,⟨hE.2.1,fun h2=>h1 (hc.2 _ h2 _ (Or.inr he))⟩⟩

theorem closed_edge_disjoint (S H:Finset V)(E:Finset (V×V)):
    Disjoint (restrictEdges E H) (restrictEdges E (S\H)) :=
  disjoint_left.mpr (fun _ h1 h2=>(mem_sdiff.mp (mem_filter.mp h2).2.1).2 (mem_filter.mp h1).2.1)

theorem closed_excess {S H:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:ClosedPart S E H)(d:ℕ):
    excess H (restrictEdges E H) d + excess (S\H) (restrictEdges E (S\H)) d=excess S E d :=by
  unfold excess
  have hC:=complement_closed h hc
  have h1:∑ x∈H,max 0 ((deg H (restrictEdges E H) x:ℤ)-d)=∑x∈H,max 0 ((deg S E x:ℤ)-d):=by
    apply sum_congr rfl
    intro x hx
    rw[closed_deg h hc hx]
  have h2:∑ x∈S\H,max 0 ((deg (S\H) (restrictEdges E (S\H)) x:ℤ)-d)=∑x∈S\H,max 0 ((deg S E x:ℤ)-d):=by
    apply sum_congr rfl
    intro x hx
    rw[closed_deg h hC hx]
  have hU:H∪(S\H)=S:=by
    ext x
    simp only[mem_union,mem_sdiff]
    have h:=fun hx:x∈H=>hc.1 hx
    tauto
  rw[h1,h2,←sum_union disjoint_sdiff,hU]

theorem closed_combine {S H:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:ClosedPart S E H)(d:ℕ)
    {D1 D2:Finset V}
    (h1:TD H (restrictEdges E H) D1)(h2:TD (S\H) (restrictEdges E (S\H)) D2)
    (hB1:(restrictEdges E H).card-excess H (restrictEdges E H) d ≤ (d:ℤ)*(H.card-D1.card))
    (hB2:(restrictEdges E (S\H)).card-excess (S\H) (restrictEdges E (S\H)) d ≤ (d:ℤ)*((S\H).card-D2.card)):
    TD S E (D1∪D2) ∧ (E.card:ℤ)-excess S E d ≤ (d:ℤ)*(S.card-(D1∪D2).card) :=by
  have hU:H∪(S\H)=S:=by
    ext x
    simp only[mem_union,mem_sdiff]
    have h:=fun hx:x∈H=>hc.1 hx
    tauto
  have htd:=td_union h1 h2
  rw[hU,closed_edge_union h hc] at htd
  refine ⟨htd,?_⟩
  have he:=card_union_of_disjoint (closed_edge_disjoint S H E)
  rw[closed_edge_union h hc] at he
  have hexc:=closed_excess h hc d
  have hS:=card_union_of_disjoint (disjoint_sdiff : Disjoint H (S\H))
  rw[hU] at hS
  have hD:=card_union_of_disjoint (disjoint_of_subset_left h1.1 (disjoint_of_subset_right h2.1 (disjoint_sdiff : Disjoint H (S\H))))
  push_cast [he,hS,hD,←hexc]
  linarith

end TotalAnnihilation
