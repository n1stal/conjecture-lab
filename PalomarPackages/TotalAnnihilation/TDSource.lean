module
public import TDFinal
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [hF:Fintype V] [hL:LinearOrder V]

noncomputable def simpleTD (G:SimpleGraph V):ℕ:=
  sInf {n|∃D:Finset V,(∀v,∃u∈D,G.Adj v u)∧D.card=n}

noncomputable def simpleAnn (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:ℕ:=by
  classical
  exact ((univ : Finset V).powerset.filter
    (fun A=>∑v∈A,G.degree v≤G.edgeFinset.card)).sup Finset.card

noncomputable def orderedEdgeSet (G:SimpleGraph V)[hAdj:DecidableRel G.Adj] : Finset (V×V):=
  univ.filter (fun e=>e.1<e.2∧G.Adj e.1 e.2)

theorem ordered_graphValid (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:
    GraphValid (univ:Finset V) (orderedEdgeSet G):=by
  intro e he
  exact ⟨mem_univ _,mem_univ _,(mem_filter.mp he).2.1⟩

theorem ordered_adj (G:SimpleGraph V)[hAdj:DecidableRel G.Adj] (u v:V):
    Adj (orderedEdgeSet G) u v↔G.Adj u v:=by
  unfold Adj orderedEdgeSet
  simp only[mem_filter,mem_univ,true_and]
  constructor
  · rintro (h|h)
    · exact h.2
    · exact h.2.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hlt|hlt
    · exact Or.inl ⟨hlt,h⟩
    · exact Or.inr ⟨hlt,h.symm⟩

theorem ordered_degree (G:SimpleGraph V)[hAdj:DecidableRel G.Adj] (u:V):
    deg univ (orderedEdgeSet G) u=G.degree u:=by
  have he:nbr univ (orderedEdgeSet G) u=G.neighborFinset u:=by
    ext v
    rw[nbr_mem (ordered_graphValid G) _ _,ordered_adj,SimpleGraph.mem_neighborFinset]
  unfold deg
  rw[he,SimpleGraph.card_neighborFinset_eq_degree]

theorem ordered_card (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:
    (orderedEdgeSet G).card=G.edgeFinset.card:=by
  have h:=degree_sum (ordered_graphValid G)
  simp_rw[ordered_degree] at h
  have he:=G.sum_degrees_eq_twice_card_edges
  omega

theorem ordered_connected (G:SimpleGraph V)[hAdj:DecidableRel G.Adj](h:G.Connected):
    Connected (univ:Finset V) (orderedEdgeSet G):=by
  intro u hu v hv
  have hp:Relation.ReflTransGen G.Adj u v:=(SimpleGraph.reachable_iff_reflTransGen (G:=G) _ _).1 (h u v)
  clear hv hu
  induction hp with
  | refl => exact .refl
  | tail hp ha ih=>exact .tail ih ((ordered_adj G _ _).2 ha)

theorem simple_td_eq (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:
    totalDominationNumber (univ:Finset V) (orderedEdgeSet G)=simpleTD G :=by
  unfold totalDominationNumber simpleTD
  congr 1
  ext n
  simp only[Set.mem_ofPred_eq,TD,subset_univ,true_and,mem_univ,forall_true_left,ordered_adj]

theorem simple_ann_eq (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:
    annihilationNumber (univ:Finset V) (orderedEdgeSet G)=simpleAnn G :=by
  classical
  unfold annihilationNumber simpleAnn
  congr 1
  ext A
  simp only[mem_filter,Annihilates,subset_univ,true_and,ordered_degree,ordered_card]

theorem simple_from_vizing (hvz:BoundedVizing V)(G:SimpleGraph V)[hAdj:DecidableRel G.Adj]
    (hc:G.Connected)(hn:2≤Fintype.card V):
    simpleTD G≤simpleAnn G+1:=by
  rw[←simple_td_eq G,←simple_ann_eq G]
  apply total_domination_annihilation_from_vizing hvz _ _ (ordered_graphValid G) (ordered_connected G hc)
  simpa using hn

#print axioms simple_from_vizing
end TotalAnnihilation
