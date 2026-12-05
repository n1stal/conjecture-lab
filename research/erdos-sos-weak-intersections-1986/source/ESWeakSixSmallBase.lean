module
public import ESWeakFourWheel
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Two small auditable certificate constructors. Each leaf in the six-vertex
case split supplies either a verified proper coloring, a 4-clique, or ten edges.
The universal family is arbitrary; no numerical optimizer is trusted. -/
theorem six_cert_color {G:Finset (Finset (Fin 6))} (c:Fin 6→Fin 3) (P:Finset (Finset (Fin 6)))
    (h:∀u v:Fin 6,u≠v→c u=c v→{u,v}∈P) (hP:∀ E∈P,E∉G) : GraphColorable 3 G :=
  ⟨c,fun u v hne he hh=>hP _ (h u v hne hh) he⟩

theorem six_cert_k4 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G)
    (K:Finset (Fin 6)) (P:Finset (Finset (Fin 6))) (hs:K.card=4)
    (h:∀u∈K,∀v∈K,u≠v→{u,v}∈P) (hP:P⊆G) : GraphColorable 3 G := by
  obtain ⟨u,hu,v,hv,hne,hm⟩:=hk K hs
  exact False.elim (hm (hP (h u hu v hv hne)))

theorem six_cert_ten {G:Finset (Finset (Fin 6))} (he:G.card≤9)
    (P:Finset (Finset (Fin 6))) (h:P.card=10) (hP:P⊆G) : GraphColorable 3 G := by
  have hh:=card_le_card hP
  omega
abbrev smEdge0 : Finset (Fin 6) := {0,1}
abbrev smEdge1 : Finset (Fin 6) := {0,2}
abbrev smEdge2 : Finset (Fin 6) := {0,3}
abbrev smEdge3 : Finset (Fin 6) := {0,4}
abbrev smEdge4 : Finset (Fin 6) := {0,5}
abbrev smEdge5 : Finset (Fin 6) := {1,2}
abbrev smEdge6 : Finset (Fin 6) := {1,3}
abbrev smEdge7 : Finset (Fin 6) := {1,4}
abbrev smEdge8 : Finset (Fin 6) := {1,5}
abbrev smEdge9 : Finset (Fin 6) := {2,3}
abbrev smEdge10 : Finset (Fin 6) := {2,4}
abbrev smEdge11 : Finset (Fin 6) := {2,5}
abbrev smEdge12 : Finset (Fin 6) := {3,4}
abbrev smEdge13 : Finset (Fin 6) := {3,5}
abbrev smEdge14 : Finset (Fin 6) := {4,5}

end ErdosSos1986
