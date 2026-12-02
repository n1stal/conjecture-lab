module
public import BaseArithmetic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
namespace FractionalForest
abbrev BaseVertex := Fin 12
def baseAdj (a b:BaseVertex):Prop := a≠b ∧ ((a,b)∈baseEdges ∨ (b,a)∈baseEdges)
instance (a b:BaseVertex): Decidable (baseAdj a b) :=
  inferInstanceAs (Decidable (a≠b ∧ ((a,b)∈baseEdges ∨ (b,a)∈baseEdges)))
def baseGraph : SimpleGraph BaseVertex where
  Adj := baseAdj
  symm:=⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance : DecidableRel baseGraph.Adj := inferInstanceAs (DecidableRel baseAdj)
def baseColor (v:BaseVertex):Bool := (![false,true,false,true,true,false,true,true,false,false,true,true]:BaseVertex→Bool) v
theorem base_edge_color : baseEdges.all (fun e=>baseColor e.1 != baseColor e.2)=true := by decide +kernel
theorem base_adj_color : ∀a b:BaseVertex, baseGraph.Adj a b→baseColor a≠baseColor b := by
  intro a b h
  change baseAdj a b at h
  rcases h.2 with hm|hm
  · simpa using List.all_eq_true.mp base_edge_color (a,b) hm
  · exact Ne.symm (by simpa using List.all_eq_true.mp base_edge_color (b,a) hm)
theorem base_graph_triangle_free : ∀a b c:BaseVertex,baseGraph.Adj a b→baseGraph.Adj b c→¬baseGraph.Adj c a := by
  intro a b c ha hb hc
  have h1:=base_adj_color a b ha
  have h2:=base_adj_color b c hb
  have h3:=base_adj_color c a hc
  cases haC:baseColor a <;> cases hbC:baseColor b <;> cases hcC:baseColor c <;> simp_all
end FractionalForest
